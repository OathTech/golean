import GoLean.GoCore.WideValueFacts

/-! The wide operators' plans as they were on main (d103936c), under other names, equal the plans
as they are since the single-source redefinition of 2026-11-28 (lane core/wide-single-source-1128).
Not part of the build; README.md beside this file has the command and the conclusion.

`oldCore` / `oldPlan` are `applyStmtOpCore.plan` / `applyStmtOp.plan` of `GoLean/GoCore/Machine.lean`
at d103936c, and `oldVCore` / `oldVPlan` are `applyStmtOpValueCore.plan` / `applyStmtOpValue.plan`
of `GoLean/GoCore/WideValue.lean` at d103936c, copied with only the names changed. -/

namespace GoLean.GoCore.Machine
open GoLean
variable (ctx : ProgramCtx)

def oldCore (s : Store) (op : StmtOp)
    (vs : List GoValue) : Except Stop (Commit (Store × AccessTrace)) := do
  match op with
  | .allocNew typ =>
      match vs with
      | [tv, value] => do
          let loc ← valueAsLoc tv
          return fun s => do
            let (nloc, s₁) ← Store.alloc ctx s value typ
            Mem.store ctx s₁ loc (.addr nloc)
      | _ => stuck "malformed allocNew operands"
  | .makeSlice elem hasCap => do
      let (tv, lenV, capV?) ←
        match vs, hasCap with
        | [tv, lenV], false => pure (tv, lenV, none)
        | [tv, lenV, capV], true => pure (tv, lenV, some capV)
        | _, _ => stuck "malformed makeSlice operands"
      let lenValue ← valueAsInt lenV
      let capValue ←
        match capV? with
        | none => pure lenValue
        | some capV => valueAsInt capV
      -- gc's `makeslice` check, verbatim in structure (runtime/slice.go:
      -- 102–115; R16 pin, t5-maxalloc 2026-09-02): the CAP request is
      -- bad when negative, when its byte size exceeds `maxAllocBytes`,
      -- or when len > cap; a bad cap request reports `len out of range`
      -- when the LEN alone is already bad (negative or over the byte
      -- limit — golang.org/issue/4085: `make([]T, huge)` blames len)
      -- and `cap out of range` otherwise. The byte size is `elemSize ×
      -- n` under the gc-amd64 layout (`tySizeBytes`); the check
      -- precedes materialization, so an over-limit request never
      -- builds its backing (probe matrix: docs/evidence/
      -- 2026-09-02_t5-maxalloc-probes/). Exactly-at-limit requests
      -- pass (gc then fails to ALLOCATE — the true-OOM class, register
      -- #7 rider / D-001, not modeled).
      let elemSize ← tySizeBytes ctx.types elem
      if capValue < 0 || capValue * elemSize > maxAllocBytes
          || lenValue < 0 || lenValue > capValue then
        if lenValue < 0 || lenValue * elemSize > maxAllocBytes then
          panic "runtime error: makeslice: len out of range"
        else
          panic "runtime error: makeslice: cap out of range"
      let len := lenValue.toNat
      let cap := capValue.toNat
      -- The materialization budget (`sliceCapBudget`, its docstring the
      -- derivation): AFTER gc's own `makeslice` panics (a request gc
      -- itself rejects keeps gc's panic text), BEFORE any backing is
      -- built. A refusal that names the request, the budget, and the
      -- path the budget bounds.
      if cap > sliceCapBudget then
        unsupported s!"make([]T, len {len}, cap {cap}): a slice backing of {cap} elements exceeds the interpreter's materialization budget ({sliceCapBudget} elements, sliceCapBudget — the element-wise whole-backing read `Mem.loadElems` overflows the native stack past it; BUG-090 cost boundary, refused by name)"
      -- The FOOTPRINT budget (`arrayFootprintBudget`, its docstring the
      -- derivation and the kill it replaces; row 31(d)): the element's
      -- scalar leaves times the backing's count, AFTER the count bound
      -- (a count past `sliceCapBudget` keeps that refusal) and BEFORE any
      -- backing is built. The decoder's `checkMakeFootprint` refuses the
      -- CONSTANT-count form at the wire; a run-time count reaches here.
      -- `tyLeafCount` refuses only where `tySizeBytes` above already did.
      let elemLeaves ← tyLeafCount ctx.types elem
      if cap * elemLeaves > arrayFootprintBudget then
        unsupported s!"make([]T, len {len}, cap {cap}): a slice backing of {cap} elements of {elemLeaves} scalar elements each materializes {cap * elemLeaves} scalar elements, past the interpreter's footprint budget for a run-time-length make ({arrayFootprintBudget} elements, arrayFootprintBudget — the constant-length form refuses at decode, checkMakeFootprint; BUG-131 cost boundary, refused by name)"
      let backing ← buildDefaultArrayValue ctx cap elem
      -- S3: the target's nil check precedes the allocation (a pure reorder —
      -- before S3 the allocation came first and the panic rolled it back).
      let loc ← valueAsLoc tv
      return fun s => do
        let (base, s₁) ← Store.alloc ctx s backing (.array cap elem)
        Mem.store ctx s₁ loc (.slice { base := some base, offset := 0, len, cap })
  | .makeMap hasSpace => do
      let (tv, spaceV?) ←
        match vs, hasSpace with
        | [tv], false => pure (tv, none)
        | [tv, spaceV], true => pure (tv, some spaceV)
        | _, _ => stuck "malformed makeMap operands"
      match spaceV? with
      | none => pure ()
      | some spaceV => do
          -- The hint is EVALUATED (operand order, type) and otherwise
          -- ignored: spec §Making slices, maps and channels makes the
          -- hint's effect "implementation-dependent", and gc (go1.26.5,
          -- runtime/map.go:60–67) silently CLAMPS a negative or over-
          -- `maxAlloc` hint to 0 — it never panics (probes map-hint-neg
          -- / map-hint-over, t5-maxalloc 2026-09-02). Until that slice
          -- this arm panicked `makemap: size out of range` on a
          -- negative hint — an older gc string the pinned oracle never
          -- produces — but the arm was DEAD CODE end-to-end: the native
          -- frontend did not lower the hint (the `make-map` wire node
          -- had no hint field; NativeToIR passed `none`), which also
          -- dropped the hint expression's EVALUATION. That was BUG-082
          -- (FIXED 2026-09-02, bug082-maphint: the frontend emits the
          -- optional `hint` field, NativeToIR decodes it into
          -- `initialSpace`, and it lands here — its calls already
          -- hoisted by the frontend in operand order, the residual
          -- expression evaluated as this op's operand; corpus
          -- builtins/make-map-hint-eval/*). This arm's realized
          -- behavior is gc's.
          let _ ← valueAsInt spaceV
      -- S3 (the S0 audit's reachable W arm): the hint-less form arrives
      -- without the target nil check, so the check moved BEFORE the payload
      -- allocation — a pure reorder (the allocation was rolled back on it).
      let loc ← valueAsLoc tv
      return fun s => do
        let (base, s₁) := s.allocCell (.mapPayload #[] 0)
        Mem.store ctx s₁ loc (.map { base := some base })
  | .makeChan elem hasCap => do
      let (tv, capV?) ←
        match vs, hasCap with
        | [tv], false => pure (tv, none)
        | [tv, capV], true => pure (tv, some capV)
        | _, _ => stuck "malformed makeChan operands"
      let capacity ←
        match capV? with
        | none => pure 0
        | some capV => do
            let size ← valueAsInt capV
            -- Negative ⇒ run-time panic; the message is gc's realized
            -- string (probe p21) — spec pins only THAT a panic occurs
            -- (runtime error values are unspecified), matching the
            -- repo's existing makeslice narrowing. The same panic when
            -- the BUFFER's byte size exceeds `maxAllocBytes -
            -- chanHeaderBytes` (gc makechan, runtime/chan.go:86–89; R16
            -- pin, t5-maxalloc 2026-09-02): the threshold sits 112
            -- bytes below the slice one, and a zero-size element
            -- (`chan struct{}`) never trips it at any n — gc realizes
            -- `make(chan struct{}, 1<<62)` (probe chan-struct0-huge),
            -- and so does this arm (the buffer is a capacity NUMBER
            -- here, never materialized).
            let elemSize ← tySizeBytes ctx.types elem
            if size < 0 || size * elemSize > maxAllocBytes - chanHeaderBytes then
              panic "makechan: size out of range"
            pure size.toNat
      -- S3 (the S0 audit's reachable W arm): as `makeMap` — the cap-less
      -- form's nil check moved before the payload allocation.
      let loc ← valueAsLoc tv
      return fun s => do
        let (base, s₁) := s.allocCell (.chanPayload #[] capacity false)
        Mem.store ctx s₁ loc (.chan { base := some base })
  | .mapAssign keyTy valueTy =>
      match vs with
      | [baseV, keyV, valueV] => mapAssignValue.plan ctx s keyTy valueTy baseV keyV valueV
      | _ => stuck "malformed mapAssign operands"
  | .mapDelete keyTy =>
      match vs with
      | [baseV, keyV] => do
          let map ← valueAsMap baseV
          let key ← normalizeValueForTy ctx keyTy keyV
          match ← mapEntries s map with
          -- Nil map: no-op (the key evaluated) — but Go still HASHES the
          -- key, so an unhashable one panics here too (probed 2026-07-31).
          | none => do
              checkKeyHashable ctx key (isInsert := false) (nonEmpty := false)
              return fun s => return (s, [])
          | some (baseLoc, entries, nextId) =>
              match ← mapEntryIndex? ctx keyTy entries key with
              | some i =>
                  -- A delete is a heap write and nothing else (B1): the
                  -- entry leaves the cell, its id is never reissued
                  -- (`nextId` unchanged), and every in-flight range
                  -- sees the absence at its next pick.
                  return fun s => Mem.mapWrite s baseLoc (entries.eraseIdx! i) nextId
              | none =>
                  -- ABSENT key: the payload is unchanged, but the delete
                  -- IS a map write (gc instruments `mapdelete` as a write
                  -- unconditionally — the footprint table always said so):
                  -- the unchanged payload is rewritten so the write is
                  -- emitted (C1 S2a).
                  return fun s => Mem.mapWrite s baseLoc entries nextId
      | _ => stuck "malformed mapDelete operands"
  | .clearMap =>
      match vs with
      | [baseV] => do
          let map ← valueAsMap baseV
          match ← mapEntries s map with
          | none => return fun s => return (s, []) -- nil map: no-op
          | some (baseLoc, _, nextId) =>
              -- `clear` empties the cell; the id counter stays (B1).
              return fun s => Mem.mapWrite s baseLoc #[] nextId
      | _ => stuck "malformed clearMap operands"
  | .clearSlice elem =>
      -- Multi-cell in one apply step, like copySlice: a granularity-ledger
      -- entry to re-audit before any concurrency claim mentions it (R4).
      match vs with
      | [baseV] => do
          let slice ← valueAsSlice baseV
          validateSlice slice
          let zero ← defaultValue ctx elem
          -- One emitting write per visible element (`Mem.storeRun`; a nil
          -- base passes `validateSlice` only at length 0).
          return fun s => Mem.storeRun ctx s slice 0 (List.replicate slice.len zero)
      | _ => stuck "malformed clearSlice operands"
  | .sortSlice _ =>
      -- SINGLE-cell read+write loop in one apply step (granularity-ledger
      -- entry, like clearSlice — a slice's elements all live in ONE
      -- backing cell, so "multi-cell" was the wrong word; corrected
      -- 2026-07-31, pre-merge audit finding 3): load the visible
      -- elements, sort by INTEGER value with the structural `sortLe`
      -- (insertion sort — de-WF 2026-08-03; normalized ints compare
      -- exactly as Go's unsigned/signed order; equal ints are
      -- indistinguishable, so sort stability is unobservable), store
      -- back. Non-int elements fail closed. History: unreferenced from
      -- 2026-09-04 (memo §3 row M retired the frontend's intercept and
      -- the decoder refused the node by name) to 2026-10-25, when the
      -- [USER] ruling of backlog row 50 (option 1, relayed) re-admitted
      -- the intercept at INTEGER element kinds — `slices.Sort(s)` in
      -- expression-statement position lowers to this op again and the
      -- decoder accepts `sort-slice`; the op's specification is the
      -- kept equation family `applyStmtOp_sortSlice*` /
      -- `retV_stmtOpK_sortSlice*` (Equations.lean). Every window element
      -- is recorded READ then WRITTEN (one `.data` access each at
      -- `.index base (offset + i)`): a conservative access set — gc's
      -- pdqsort leaves an already-placed element unwritten, so a
      -- concurrent read of a window the op sorts is refused `race` where
      -- gc's detector is green (BUG-131, the recorded over-refusal
      -- class; the write set is NOT narrowed, because pdqsort may also
      -- write an element it leaves in place). The code below is as it
      -- was at row M (review fix round F4: comment-only correction).
      match vs with
      | [baseV] => do
          let slice ← valueAsSlice baseV
          let (values, trR) ← Mem.loadSlice ctx s slice
          -- The integer operand check is the structural `intElems` (C1 S2b:
          -- the former `for` accumulator, same refusal at the first non-int
          -- element; `intElems_length` is what the trace theorem needs).
          let loaded ← intElems values.toList
          -- `sortLe`, not `List.mergeSort`: the latter is WF-compiled and
          -- kernel-irreducible (de-WF, 2026-08-03; output provably agrees).
          let sorted := (sortLe (fun a b => a.1 ≤ b.1) loaded).map
            fun (v, kind) => GoValue.int v kind
          return fun s => do
            let (s', trW) ← Mem.storeRun ctx s slice 0 sorted
            return (s', trR ++ trW)
      | _ => stuck "malformed sortSlice operands"
  | .copySlice =>
      match vs with
      | [tv, dstV, srcV] => do
          let dstSlice ← valueAsSlice dstV
          let srcSlice ← valueAsSlice srcV
          validateSlice dstSlice
          validateSlice srcSlice
          let count := Nat.min dstSlice.len srcSlice.len
          -- `count` element reads from the source run, `count` element
          -- writes into the destination run, then the count into the
          -- target — each an emitting operation (a nil base is admitted
          -- only at length 0, where `count = 0`).
          let (values, trR) ← Mem.loadRun ctx s srcSlice count
          -- S3: the count target's nil check precedes the element writes (a
          -- pure reorder — before S3 it followed them and rolled them back).
          let tloc ← valueAsLoc tv
          return fun s => do
            let (current, trW) ← Mem.storeRun ctx s dstSlice 0 values
            let (s', trT) ← Mem.store ctx current tloc (.int (Int.ofNat count))
            return (s', trR ++ trW ++ trT)
      | _ => stuck "malformed copySlice operands"
  | .print newline =>
      -- VALIDATE only (refusals name the kind). The bytes are the step
      -- label's `out` (`stmtOpOut`, the same `renderPrint`), which the pool
      -- event carries since the step-label reshape; the state is untouched
      -- (gc: fd 2 only). [AGENT packet B worker] 2026-09-28, audit F3.
      let _ ← renderPrint newline vs
      return fun s => return (s, [])
  | .appendSlice _ =>
      throw (.internal "applyStmtOpCore: appendSlice dispatches through applyStmtOp")
  | .randIntn =>
      throw (.internal "applyStmtOpCore: randIntn dispatches through applyStmtOp")


def oldPlan (s : Store) (choices : Choices) (op : StmtOp) (_nt : Nat)
    (vs : List GoValue) : Except Stop (Commit (Store × Choices × List PickRecord × AccessTrace)) := do
  match op with
  | .appendSlice elem =>
      match vs with
      | [tv, sliceV, elemsV] => do
          let slice ← valueAsSlice sliceV
          let elems ← valueAsSlice elemsV
          validateSlice slice
          validateSlice elems
          let (elemValues, trE) ← Mem.loadSlice ctx s elems
          let newLen := slice.len + elemValues.size
          let tloc ← valueAsLoc tv
          if newLen <= slice.cap then
            -- In place: the appended elements are written into the backing's
            -- cells [len, newLen) (one emitting write each), then the header.
            -- (`Mem.storeRun`: a nil base admits only the empty run — the
            -- former «cannot append … into nil slice in place» refusal was
            -- unreachable under `validateSlice`, C1 S2a record.)
            return Commit.withStream choices [] fun s => do
              let (current, trW) ← Mem.storeRun ctx s slice slice.len elemValues.toList
              let (s', trT) ← Mem.store ctx current tloc (.slice { slice with len := newLen })
              return (s', trE ++ trW ++ trT)
          else
            -- gc's `growslice` refusals (runtime/slice.go:191–252; R16
            -- pin, t5-maxalloc 2026-09-02): the new length overflowing
            -- `int`, or the grown backing's byte size exceeding
            -- `maxAllocBytes`, is the recoverable panic `growslice: len
            -- out of range`. Decided on the NEW LENGTH's byte size, NOT
            -- on the chosen capacity (the retired MachineSound lemma
            -- `applyStmtOp_appendSlice_congr` stated the PANIC class of a
            -- spill stream-independent; the footprint REFUSAL after the
            -- consult below is on the realized capacity by design, G21).
            -- Consequence, recorded on R16: gc panics on a
            -- SUPERSET — gc panics iff capmem > maxAlloc with capmem =
            -- roundupsize(nextslicecap(newLen, oldCap)·esize) ≥
            -- newLen·esize, this arm iff newLen ≥ 2^63 ∨ newLen·esize >
            -- 2^48 — so wherever newLen's bytes fit but the grown cap's
            -- (≈1.25×) do not, gc raises a recoverable `runtime.Error`
            -- where this arm allocates. That band is a DETERMINISTIC-
            -- PANIC RESIDUAL of fidelity decision 5(b) (observed ∉
            -- modeled; gc never reaches the allocator there, so it is
            -- NOT an allocation failure and NOT under the register #7
            -- rider), unreachable by the corpus (it needs an existing
            -- >2^47-byte slice or `unsafe.Slice`; gc probe append-
            -- growth-over-unsafe is the witness); the in-place path is
            -- never checked (gc calls no growslice there).
            let elemSize ← tySizeBytes ctx.types elem
            if newLen ≥ intExclusiveUpperBound || newLen * elemSize > maxAllocBytes then
              panic "runtime error: growslice: len out of range"
            -- gc's `noscan` bit of the new backing (G18, 2026-10-23): it
            -- decides the malloc header inside the realized capacity;
            -- `tyHasPointers` refuses only where the element size already
            -- did (Ops.lean), so no new refusal precedes the consult.
            let pointerful ← tyHasPointers ctx.types elem
            let (oldValues, trO) ← Mem.loadSlice ctx s slice
            -- The capacity ENVELOPE is [newLen, appendSpillUpper] (the
            -- statement and containment argument live on
            -- `appendSpillUpper`, Ops.lean — arc-final audit F2 /
            -- BUG-021, replacing growth+[0,8), which go1.26.5 escapes
            -- in both directions). The slot map `appendSpillCapAt`
            -- (Ops.lean) is offset so the EMPTY stream (extra = 0)
            -- realizes gc's capacity — `gcGrowsliceCap`, the size-class
            -- rounded `growslice` result (G18, [USER] ruling 2026-10-23,
            -- backlog row 49; before it the growth-formula point) — while
            -- extra ranges bijectively over the whole envelope, which is
            -- unchanged (`appendSpillCapAt_zero`, `_ge`, `_le_upper`).
            let width := appendSpillWidth slice.cap newLen
            let (extra, choices, ps) := Choices.consumeAtE .appendSpill width choices
            let newCap := appendSpillCapAt elemSize pointerful slice.cap newLen extra
            -- The FOOTPRINT budget on the REALIZED capacity (raft-proofs' G21,
            -- 2026-10-27; the check's docstring): AFTER gc's `growslice` panic
            -- and AFTER the consult — `newCap` is what is BUILT — and BEFORE
            -- the backing is built; the pre-consult mirror `appendSpill?` is
            -- untouched.
            appendSpillFootprintCheck ctx elem newLen newCap
            let backing ← buildAppendBackingValue ctx elem oldValues elemValues newCap
            return Commit.withStream choices ps fun s => do
              let (base, current) ← Store.alloc ctx s backing (.array newCap elem)
              -- Spill: the old elements were read out above; the new backing
              -- is FRESH (no access — the malloc convention); the header write.
              let (s', trT) ← Mem.store ctx current tloc
                (.slice { base := some base, offset := 0, len := newLen, cap := newCap })
              return (s', trE ++ trO ++ trT)
      | _ => stuck "malformed appendSlice operands"
  -- THE `[0, n)` DRAW (`Stmt.randIntn`, window unit 5b, 2026-09-30 — the
  -- envelope statement is that constructor's docstring): ONE `intn` consult
  -- at bound `n` EXACTLY, the pick stored into the target as an `int` (or
  -- discarded, `nt = 0`); `n = 1` is a bound-1 consult and pops nothing
  -- (`Choices.consumeAtE_le_one`). A bound `≤ 0` is `stuck` BY NAME: for a
  -- decoded program the lowering's guard (`if n <= 0 { panic("invalid
  -- argument to Intn") }`, the callee's own text) has already raised the
  -- language-level `panic(string)` — reaching here means the guard was
  -- bypassed (a forged wire), and a `.panic` from this arm would be
  -- delivered as a `runtime.Error` box, the WRONG payload class. The consult
  -- happens in the VALIDATE phase (before the seam, like the spill's); the
  -- commit is the one header store and consumes nothing.
  | .randIntn =>
      match vs with
      | [tv, .int n .int] => do
          let tloc ← valueAsLoc tv
          if n < 1 then
            stuck s!"rand-intn: bound {n} ≤ 0 reached the draw (the lowering's guard was bypassed — forged wire)"
          else
            let (pick, choices, ps) := Choices.consumeAtE .intn n.toNat choices
            return Commit.withStream choices ps fun s => do
              let (s', trT) ← Mem.store ctx s tloc (.int pick .int)
              return (s', trT)
      | [.int n .int] =>
          if n < 1 then
            stuck s!"rand-intn: bound {n} ≤ 0 reached the draw (the lowering's guard was bypassed — forged wire)"
          else
            let (_, choices, ps) := Choices.consumeAtE .intn n.toNat choices
            return Commit.withStream choices ps fun s => return (s, [])
      | _ => stuck "malformed rand-intn operands (expected [target address,] an int bound)"
  | op => do
      let c ← oldCore ctx s op vs
      return Commit.withStream choices [] c


variable {ctx}

private theorem error_bind' {α β : Type} (e : Stop) (k : α → Except Stop β) :
    ((Except.error e : Except Stop α) >>= k) = Except.error e := rfl
private theorem ok_bind' {α β : Type} (a : α) (k : α → Except Stop β) :
    ((Except.ok a : Except Stop α) >>= k) = k a := rfl
private theorem error_map' {α β : Type} (e : Stop) (f : α → β) :
    f <$> (Except.error e : Except Stop α) = Except.error e := rfl

local macro "o_norm" : tactic => `(tactic| (
  simp only [bind_assoc, pure_bind, map_bind, map_pure, bind_pure_comp, stuck_def,
    panic_def, unsupported_def, error_bind', ok_bind', error_map', applyStmtOpCore.targeted,
    applyStmtOp.targeted, targetCheck, List.nil_append, List.append_assoc, Functor.map_map,
    bind_map_left]))

local macro "o_commit" : tactic => `(tactic| (
  repeat' first
    | rfl
    | (funext s0
       simp [Commit.withStream, Commit.valueWithStream, storeValueInto, storeValue,
         storeValueCoreInto, storeValueCore, dropValue]
       done)
    | o_norm
    | (simp only [storeValueCoreInto, storeValueCore, storeValueInto, storeValue,
         Commit.valueWithStream, Commit.withStream, pure_bind, ok_bind', List.nil_append]
       first
         | rfl
         | (cases Mem.store ctx _ _ _ <;> rfl)
         | (rename_i x; cases Mem.store ctx _ _ _ <;> rfl))
    | (refine bind_congr fun _ => ?_)
    | (refine congrArg (f := Pure.pure) ?_)
    | (refine congrArg (f := Except.ok) ?_)
    | split
    | (congr 1; funext _)
    | (rw [storeValueInto_valueWithStream]
       refine congrFun (congrArg _ (funext fun s1 => ?_)) _
       simp only [storeValueCoreInto, storeValueCore, bind_map_left, map_bind, List.append_assoc,
         bind_assoc, pure_bind, bind_pure_comp, Functor.map_map]
       first
         | rfl
         | (refine bind_congr fun _ => ?_; rfl)
         | (refine bind_congr fun _ => ?_; simp only [List.append_assoc]; done))
    | (simp only [Commit.withStream, Commit.valueWithStream, storeValueInto, storeValue,
         storeValueCoreInto, storeValueCore, dropValue, Bind.bind, Except.bind, Functor.map,
         Except.map, Pure.pure, Except.pure]
       repeat' split
       all_goals simp_all
       done)))

theorem oldCore_eq_allocNew {s : Store} {vs : List GoValue} {typ : Ty} :
    oldCore ctx s (.allocNew typ) vs = applyStmtOpCore.plan ctx s (.allocNew typ) vs := by
  simp only [oldCore, applyStmtOpCore.plan, applyStmtOpValueCore.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, rest⟩⟩ <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit

theorem oldCore_eq_makeMap {s : Store} {vs : List GoValue} {hasSpace : Bool} :
    oldCore ctx s (.makeMap hasSpace) vs = applyStmtOpCore.plan ctx s (.makeMap hasSpace) vs := by
  simp only [oldCore, applyStmtOpCore.plan, applyStmtOpValueCore.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, rest⟩⟩ <;> cases hasSpace <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit

theorem oldCore_eq_makeChan {s : Store} {vs : List GoValue} {elem : Ty} {hasCap : Bool} :
    oldCore ctx s (.makeChan elem hasCap) vs = applyStmtOpCore.plan ctx s (.makeChan elem hasCap) vs := by
  simp only [oldCore, applyStmtOpCore.plan, applyStmtOpValueCore.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, rest⟩⟩ <;> cases hasCap <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit

theorem oldCore_eq_makeSlice {s : Store} {vs : List GoValue} {elem : Ty} {hasCap : Bool} :
    oldCore ctx s (.makeSlice elem hasCap) vs = applyStmtOpCore.plan ctx s (.makeSlice elem hasCap) vs := by
  simp only [oldCore, applyStmtOpCore.plan, applyStmtOpValueCore.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩ <;> cases hasCap <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit

theorem oldCore_eq_copySlice {s : Store} {vs : List GoValue}  :
    oldCore ctx s (.copySlice) vs = applyStmtOpCore.plan ctx s (.copySlice) vs := by
  simp only [oldCore, applyStmtOpCore.plan, applyStmtOpValueCore.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩ <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit

theorem oldCore_eq {s : Store} {op : StmtOp} {vs : List GoValue} :
    oldCore ctx s op vs = applyStmtOpCore.plan ctx s op vs := by
  cases op with
  | allocNew => exact oldCore_eq_allocNew
  | makeMap => exact oldCore_eq_makeMap
  | makeChan => exact oldCore_eq_makeChan
  | makeSlice => exact oldCore_eq_makeSlice
  | copySlice => exact oldCore_eq_copySlice
  | _ => simp only [oldCore, applyStmtOpCore.plan] <;> first | rfl | (split <;> rfl)

theorem oldPlan_eq_appendSlice {s : Store} {ch : Choices} {nt : Nat} {vs : List GoValue} {elem : Ty} :
    oldPlan ctx s ch (.appendSlice elem) nt vs = applyStmtOp.plan ctx s ch (.appendSlice elem) nt vs := by
  simp only [oldPlan, applyStmtOp.plan, applyStmtOpValue.planWith]
  rcases vs with _ | ⟨tv, rest⟩
  · rfl
  · cases htv : valueAsLoc tv <;> rcases rest with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩ <;>
      (try o_norm) <;> (try simp only [htv]) <;> o_commit
    all_goals
      rw [storeValueInto_valueWithStream]
      refine congrFun (congrArg _ (funext fun s1 => ?_)) _
      simp only [storeValueCoreInto, storeValueCore, bind_map_left, List.append_assoc]

theorem oldPlan_eq_randIntn {s : Store} {ch : Choices} {nt : Nat} {vs : List GoValue} :
    oldPlan ctx s ch .randIntn nt vs = applyStmtOp.plan ctx s ch .randIntn nt vs := by
  rcases vs with _ | ⟨tv, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · rfl
  · cases tv with
    | int n k => cases k <;> simp only [oldPlan, applyStmtOp.plan, applyStmtOpValue.plan, applyStmtOpValue.planWith] <;> o_commit
    | _ => simp only [oldPlan, applyStmtOp.plan, applyStmtOpValue.planWith] <;> o_commit
  · rw [applyStmtOp_plan_randIntn_targeted]
    simp only [oldPlan, applyStmtOpValue.planWith]
    cases htv : valueAsLoc tv <;> cases v2 with
    | int n k => cases k <;> (try o_norm) <;> (try simp only [htv]) <;> o_commit
    | _ => (try o_norm) <;> (try simp only [htv]) <;> o_commit
  · rw [applyStmtOp_plan_randIntn_targeted]
    simp only [oldPlan, applyStmtOpValue.planWith]
    cases htv : valueAsLoc tv <;> cases v2 with
    | int n k => cases k <;> (try o_norm) <;> (try simp only [htv]) <;> o_commit
    | _ => (try o_norm) <;> (try simp only [htv]) <;> o_commit

/-- The wide operators' plan as it was on main equals the plan as it is now, for every operator,
store, stream and operand list. -/
theorem oldPlan_eq {s : Store} {ch : Choices} {op : StmtOp} {nt : Nat} {vs : List GoValue} :
    oldPlan ctx s ch op nt vs = applyStmtOp.plan ctx s ch op nt vs := by
  cases op with
  | appendSlice => exact oldPlan_eq_appendSlice
  | randIntn => exact oldPlan_eq_randIntn
  | _ => simp only [oldPlan, applyStmtOp.plan, oldCore_eq]

#print axioms oldPlan_eq

variable (ctx)
def oldVCore (s : Store) (op : StmtOp)
    (vs : List GoValue) : Except Stop (Commit (GoValue × Store × AccessTrace)) := do
  match op with
  | .allocNew typ =>
      match vs with
      | [value] => do
          return fun s => do
            let (nloc, s₁) ← Store.alloc ctx s value typ
            return (.addr nloc, s₁, [])
      | _ => stuck "malformed allocNew operands"
  | .makeSlice elem hasCap => do
      let (lenV, capV?) ←
        match vs, hasCap with
        | [lenV], false => pure (lenV, none)
        | [lenV, capV], true => pure (lenV, some capV)
        | _, _ => stuck "malformed makeSlice operands"
      let lenValue ← valueAsInt lenV
      let capValue ←
        match capV? with
        | none => pure lenValue
        | some capV => valueAsInt capV
      let elemSize ← tySizeBytes ctx.types elem
      if capValue < 0 || capValue * elemSize > maxAllocBytes
          || lenValue < 0 || lenValue > capValue then
        if lenValue < 0 || lenValue * elemSize > maxAllocBytes then
          panic "runtime error: makeslice: len out of range"
        else
          panic "runtime error: makeslice: cap out of range"
      let len := lenValue.toNat
      let cap := capValue.toNat
      if cap > sliceCapBudget then
        unsupported s!"make([]T, len {len}, cap {cap}): a slice backing of {cap} elements exceeds the interpreter's materialization budget ({sliceCapBudget} elements, sliceCapBudget — the element-wise whole-backing read `Mem.loadElems` overflows the native stack past it; BUG-090 cost boundary, refused by name)"
      let elemLeaves ← tyLeafCount ctx.types elem
      if cap * elemLeaves > arrayFootprintBudget then
        unsupported s!"make([]T, len {len}, cap {cap}): a slice backing of {cap} elements of {elemLeaves} scalar elements each materializes {cap * elemLeaves} scalar elements, past the interpreter's footprint budget for a run-time-length make ({arrayFootprintBudget} elements, arrayFootprintBudget — the constant-length form refuses at decode, checkMakeFootprint; BUG-131 cost boundary, refused by name)"
      let backing ← buildDefaultArrayValue ctx cap elem
      return fun s => do
        let (base, s₁) ← Store.alloc ctx s backing (.array cap elem)
        return (.slice { base := some base, offset := 0, len, cap }, s₁, [])
  | .makeMap hasSpace => do
      let spaceV? ←
        match vs, hasSpace with
        | [], false => pure none
        | [spaceV], true => pure (some spaceV)
        | _, _ => stuck "malformed makeMap operands"
      match spaceV? with
      | none => pure ()
      | some spaceV => do
          let _ ← valueAsInt spaceV
      return fun s => do
        let (base, s₁) := s.allocCell (.mapPayload #[] 0)
        return (.map { base := some base }, s₁, [])
  | .makeChan elem hasCap => do
      let capV? ←
        match vs, hasCap with
        | [], false => pure none
        | [capV], true => pure (some capV)
        | _, _ => stuck "malformed makeChan operands"
      let capacity ←
        match capV? with
        | none => pure 0
        | some capV => do
            let size ← valueAsInt capV
            let elemSize ← tySizeBytes ctx.types elem
            if size < 0 || size * elemSize > maxAllocBytes - chanHeaderBytes then
              panic "makechan: size out of range"
            pure size.toNat
      return fun s => do
        let (base, s₁) := s.allocCell (.chanPayload #[] capacity false)
        return (.chan { base := some base }, s₁, [])
  | .copySlice =>
      match vs with
      | [dstV, srcV] => do
          let dstSlice ← valueAsSlice dstV
          let srcSlice ← valueAsSlice srcV
          validateSlice dstSlice
          validateSlice srcSlice
          let count := Nat.min dstSlice.len srcSlice.len
          let (values, trR) ← Mem.loadRun ctx s srcSlice count
          return fun s => do
            let (current, trW) ← Mem.storeRun ctx s dstSlice 0 values
            return (.int (Int.ofNat count), current, trR ++ trW)
      | _ => stuck "malformed copySlice operands"
  -- The two stream-consulting heads live in `applyStmtOpValue.plan`, as the machine's live in
  -- `applyStmtOp.plan`: the same refusal the machine's core gives, by the same class.
  | .appendSlice _ =>
      throw (.internal "applyStmtOpValueCore: appendSlice dispatches through applyStmtOpValue")
  | .randIntn =>
      throw (.internal "applyStmtOpValueCore: randIntn dispatches through applyStmtOpValue")
  | .mapAssign _ _ | .mapDelete _ | .clearMap | .clearSlice _ | .sortSlice _ | .print _ =>
      stuck s!"the wide operator {repr op} stores into no target: it has no value form"


def oldVPlan (s : Store) (choices : Choices) (op : StmtOp) (_nt : Nat)
    (vs : List GoValue) :
    Except Stop (Commit (GoValue × Store × Choices × List PickRecord × AccessTrace)) := do
  match op with
  | .appendSlice elem =>
      match vs with
      | [sliceV, elemsV] => do
          let slice ← valueAsSlice sliceV
          let elems ← valueAsSlice elemsV
          validateSlice slice
          validateSlice elems
          let (elemValues, trE) ← Mem.loadSlice ctx s elems
          let newLen := slice.len + elemValues.size
          if newLen <= slice.cap then
            return fun s => do
              let (current, trW) ← Mem.storeRun ctx s slice slice.len elemValues.toList
              return (.slice { slice with len := newLen }, current, choices, [], trE ++ trW)
          else
            let elemSize ← tySizeBytes ctx.types elem
            if newLen ≥ intExclusiveUpperBound || newLen * elemSize > maxAllocBytes then
              panic "runtime error: growslice: len out of range"
            let pointerful ← tyHasPointers ctx.types elem
            let (oldValues, trO) ← Mem.loadSlice ctx s slice
            let width := appendSpillWidth slice.cap newLen
            let (extra, choices, ps) := Choices.consumeAtE .appendSpill width choices
            let newCap := appendSpillCapAt elemSize pointerful slice.cap newLen extra
            appendSpillFootprintCheck ctx elem newLen newCap
            let backing ← buildAppendBackingValue ctx elem oldValues elemValues newCap
            return fun s => do
              let (base, current) ← Store.alloc ctx s backing (.array newCap elem)
              return (.slice { base := some base, offset := 0, len := newLen, cap := newCap },
                current, choices, ps, trE ++ trO)
      | _ => stuck "malformed appendSlice operands"
  | .randIntn =>
      match vs with
      | [.int n .int] =>
          if n < 1 then
            stuck s!"rand-intn: bound {n} ≤ 0 reached the draw (the lowering's guard was bypassed — forged wire)"
          else
            let (pick, choices, ps) := Choices.consumeAtE .intn n.toNat choices
            return fun s => return (.int pick .int, s, choices, ps, [])
      | _ => stuck "malformed rand-intn operands (expected [target address,] an int bound)"
  | op => do
      let c ← oldVCore ctx s op vs
      return fun s => do
        let (v, s₁, tr) ← c s
        return (v, s₁, choices, [], tr)


variable {ctx}

theorem oldVCore_eq {s : Store} {op : StmtOp} {vs : List GoValue} :
    oldVCore ctx s op vs = applyStmtOpValueCore.plan ctx s op vs := by
  cases op <;>
    simp only [oldVCore, applyStmtOpValueCore.plan, applyStmtOpValueCore.planWith, pure_bind] <;>
    first | rfl | (split <;> rfl) | o_commit

private theorem map_eq_map_bind {α β γ : Type} {x : Except Stop α} {f1 : α → γ} {f2 : α → β}
    {g : β → Except Stop γ} (h : ∀ a, pure (f1 a) = g (f2 a)) : f1 <$> x = (f2 <$> x) >>= g := by
  cases x with
  | error e => rfl
  | ok a => exact h a

theorem oldVPlan_eq_appendSlice {s : Store} {ch : Choices} {nt : Nat} {vs : List GoValue} {elem : Ty} :
    oldVPlan ctx s ch (.appendSlice elem) nt vs = applyStmtOpValue.plan ctx s ch (.appendSlice elem) nt vs := by
  simp only [oldVPlan, applyStmtOpValue.plan, applyStmtOpValue.planWith, pure_bind]
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · rfl
  · rfl
  · o_norm
    repeat' first
      | with_reducible rfl
      | (refine bind_congr fun _ => ?_)
      | split
      | ((first
           | refine congrArg (f := Pure.pure) (funext fun s1 => ?_)
           | refine congrArg (fun f => f <$> _) (funext fun a => funext fun s1 => ?_))
         simp only [Commit.valueWithStream]
         exact map_eq_map_bind fun a => rfl)
  · rfl

theorem oldVPlan_eq_randIntn {s : Store} {ch : Choices} {nt : Nat} {vs : List GoValue} :
    oldVPlan ctx s ch .randIntn nt vs = applyStmtOpValue.plan ctx s ch .randIntn nt vs := by
  simp only [oldVPlan, applyStmtOpValue.plan, applyStmtOpValue.planWith, pure_bind]
  rcases vs with _ | ⟨v, _ | ⟨v2, rest⟩⟩
  · rfl
  · cases v with
    | int n k => cases k <;> first | rfl | (simp only []; split <;> rfl)
    | _ => rfl
  · cases v with
    | int n k => cases k <;> rfl
    | _ => rfl

/-- The value forms' plan as it was on main equals the plan as it is now. -/
theorem oldVPlan_eq {s : Store} {ch : Choices} {op : StmtOp} {nt : Nat} {vs : List GoValue} :
    oldVPlan ctx s ch op nt vs = applyStmtOpValue.plan ctx s ch op nt vs := by
  cases op with
  | appendSlice => exact oldVPlan_eq_appendSlice
  | randIntn => exact oldVPlan_eq_randIntn
  | _ =>
    simp only [oldVPlan, applyStmtOpValue.plan, applyStmtOpValue.planWith, oldVCore_eq,
      applyStmtOpValueCore.plan]
    rfl

#print axioms oldVPlan_eq

end GoLean.GoCore.Machine
