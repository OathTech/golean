import GoLean.GoCore.DeadCell

/-!
# The heap never shrinks

[AGENT lane core/symbolic-customer-1201], 2026-12-01, on the [USER]'s agreement of the same day
(the raft-proofs session's request: its start-state theorem needs the globals' cells to be
allocated after start-up). `Store.SizeGe N₀ s` — the heap has at least `n` cells — is preserved
by every machine operation, by the step (`stepFn_sizeGe`), its runs (`Prefix.sizeGe`, the fuel
drivers), the package initialiser and the goroutine pool; at `n := s.heap.size` that is
`stepFn_heap_size_le`: the heap after a step is at least as large as before. `seedGlobals` on
the empty store gives exactly one cell per global (`seedGlobals_size`).

The proofs are `DeadCell.lean`'s `NoDead` sweep, word for word, at another store predicate: the
text below `## The sweep` is GENERATED from that module by substitution (the generator is in the
lane's commit message), so the two walk the same operations in the same order.
-/

namespace GoLean.GoCore

open GoLean

/-- The heap has at least `n` cells. -/
def Store.SizeGe (n : Nat) (s : Store) : Prop := n ≤ s.heap.size

variable {N₀ : Nat}

theorem Store.SizeGe.zero : Store.SizeGe 0 {} := Nat.zero_le _

theorem Store.SizeGe.allocCell {s : Store} {c : HeapCell} (h : s.SizeGe N₀) (_hc : c ≠ .dead) :
    (s.allocCell c).2.SizeGe N₀ := by
  simp only [Store.SizeGe, Store.allocCell, Array.size_push] at h ⊢
  omega

theorem Store.SizeGe.updateCell {s : Store} {a : Addr} {f : HeapCell → Except Stop HeapCell}
    (h : s.SizeGe N₀) (_hf : ∀ c, Post (f c) (· ≠ .dead)) :
    Post (s.updateCell a f) (Store.SizeGe N₀) := by
  intro s' hs'
  unfold Store.updateCell at hs'
  split at hs'
  · cases hfc : f s.heap[a.id] with
    | error e => rw [hfc] at hs'; cases hs'
    | ok cell =>
      rw [hfc] at hs'
      cases hs'
      simpa only [Store.SizeGe, Array.size_set] using h
  · cases hs'

/-- A commit keeps `SizeGe n`: `proj` reads the store out of its result. -/
def Commit.SizeGe (N₀ : Nat) {α : Type} (c : Machine.Commit α) (proj : α → Store) : Prop :=
  ∀ s : Store, s.SizeGe N₀ → Post (c s) fun r => (proj r).SizeGe N₀

theorem Commit.withStream_sizeGe {ch : Choices} {ps : List PickRecord}
    {c : Machine.Commit (Store × AccessTrace)} (hc : Commit.SizeGe N₀ c fun r => r.1) :
    Commit.SizeGe N₀ (Machine.Commit.withStream ch ps c) fun r => r.1 := by
  intro s h
  unfold Machine.Commit.withStream
  refine Post.bind (hc s h) fun a ha => ?_
  exact Post.pure ha

/-! ## The sweep tactic

`sg` walks an `Except Stop` program: a `pure` of a store known to be `SizeGe n` closes; an error
closes; a bind whose head is a store-returning operation with a registered lemma (`sg_db`) takes
that lemma's postcondition into the context; any other bind is stepped over; a `match`/`if` is
split. It is a proof-search convenience and nothing rests on it: every theorem it closes is
checked by the kernel as usual. -/

/-- The registered `SizeGe n` lemmas, one `macro_rules` alternative per lemma. -/
syntax "sg_db" : tactic

/-- `SizeGe n` of the store at hand: a hypothesis, or a fresh live cell pushed onto one. -/
macro "sg_h" : tactic => `(tactic| first
  | assumption
  | exact Store.SizeGe.allocCell ‹_› (by intro hc; cases hc))

/-- The delivery helpers' steps (`deliverS`/`deliverV`), registered once those lemmas exist. -/
syntax "sg_deliver" : tactic

/-- One step of the sweep. -/
syntax "sg_step" : tactic
/-- The sweep: `sg_step` to exhaustion on every goal. -/
syntax "sg" : tactic
macro_rules
  | `(tactic| sg_step) => `(tactic| first
      | assumption
      | exact Post.pure (by sg_h)
      | exact Post.ok (by sg_h)
      | exact Post.error
      | exact Post.throw
      | exact Post.stuck
      | exact Post.panic
      | exact Post.unsupported
      | (refine Post.pure (Commit.withStream_sizeGe ?_); intro (_ : Store) (_ : (Store.SizeGe _) _))
      | (refine Post.pure ?_; intro (_ : Store) (_ : (Store.SizeGe _) _))
      | sg_db
      | (apply Post.bind; (case hx => sg_db); intro _ _)
      | (apply Post.bind; (case hx => (refine Post.toResult' (Q := ?Q') ?h'; (case h' => sg_db))); intro _ _)
      | (apply Post.bind; (case hx => exact Post.toResult_any); intro _ _)
      | sg_deliver
      | simp only [pure_bind]
      | (refine Post.bind_any ?_; intro _)
      | dsimp only
      | refine Post.map ?_
      | refine Post.exceptMap ?_
      | (apply Post.toResult; (case hpanic => intro _))
      | ((first | refine Post.ok ?_ | refine Post.pure ?_); intro _ hr; cases hr)
      | split)
macro_rules
  | `(tactic| sg) => `(tactic| repeat' sg_step)


macro_rules | `(tactic| sg_db) => `(tactic| exact (‹Commit.SizeGe _ _ _›) _ (by sg_h))

variable {ctx : ProgramCtx}

theorem Store.alloc_sizeGe {s : Store} {v : GoValue} {ty : Ty} (h : s.SizeGe N₀) :
    Post (Store.alloc ctx s v ty) fun r => r.2.SizeGe N₀ := by
  unfold Store.alloc
  refine Post.bind_any fun v' => Post.pure ?_
  exact h.allocCell (by intro hc; cases hc)
macro_rules | `(tactic| sg_db) => `(tactic| exact Store.alloc_sizeGe (by sg_h))

theorem storeLoc_sizeGe {s : Store} {l : Loc} {v : GoValue} (h : s.SizeGe N₀) :
    Post (storeLoc ctx s l v) (Store.SizeGe N₀) := by
  unfold storeLoc
  refine h.updateCell fun c => ?_
  cases c with
  | value ty root => exact Post.map fun a _ => by simp
  | _ => dsimp only; split <;> exact Post.stuck
macro_rules | `(tactic| sg_db) => `(tactic| exact storeLoc_sizeGe (by sg_h))

theorem storeMapPayload_sizeGe {s : Store} {l : Loc} {es : Array (Nat × GoValue × GoValue)}
    {n : Nat} (h : s.SizeGe N₀) : Post (storeMapPayload s l es n) (Store.SizeGe N₀) := by
  unfold storeMapPayload
  split
  · refine h.updateCell fun c => ?_
    cases c <;> first | exact Post.stuck | exact Post.pure (by simp)
  · exact Post.stuck
macro_rules | `(tactic| sg_db) => `(tactic| exact storeMapPayload_sizeGe (by sg_h))

theorem storeChanPayload_sizeGe {s : Store} {l : Loc} {buf : Array GoValue} {cap : Nat}
    {closed : Bool} (h : s.SizeGe N₀) : Post (storeChanPayload s l buf cap closed) (Store.SizeGe N₀) := by
  unfold storeChanPayload
  split
  · refine h.updateCell fun c => ?_
    cases c <;> first | exact Post.stuck | exact Post.pure (by simp)
  · exact Post.stuck
macro_rules | `(tactic| sg_db) => `(tactic| exact storeChanPayload_sizeGe (by sg_h))

theorem Mem.store_sizeGe {s : Store} {l : Loc} {v : GoValue} (h : s.SizeGe N₀) :
    Post (Mem.store ctx s l v) fun r => r.1.SizeGe N₀ := by
  unfold Mem.store; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact Mem.store_sizeGe (by sg_h))

theorem Mem.storeThrough_sizeGe {s : Store} {l : Loc} {v : GoValue} (h : s.SizeGe N₀) :
    Post (Mem.storeThrough ctx s l v) fun r => r.1.SizeGe N₀ := by
  unfold Mem.storeThrough
  split
  · rename_i r heq; exact Post.ok (Mem.store_sizeGe h _ heq)
  · sg
macro_rules | `(tactic| sg_db) => `(tactic| exact Mem.storeThrough_sizeGe (by sg_h))

theorem Mem.mapWrite_sizeGe {s : Store} {l : Loc} {es : Array (Nat × GoValue × GoValue)}
    {n : Nat} (h : s.SizeGe N₀) : Post (Mem.mapWrite s l es n) fun r => r.1.SizeGe N₀ := by
  unfold Mem.mapWrite; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact Mem.mapWrite_sizeGe (by sg_h))

theorem Mem.storeElems_sizeGe {base : Loc} : ∀ {vs : List GoValue} {s : Store} {start : Nat},
    s.SizeGe N₀ → Post (Mem.storeElems ctx s base start vs) fun r => r.1.SizeGe N₀
  | [], s, start, h => by unfold Mem.storeElems; sg
  | v :: vs, s, start, h => by
    unfold Mem.storeElems
    refine Post.bind (Mem.store_sizeGe h) fun a ha => ?_
    refine Post.bind (Mem.storeElems_sizeGe (vs := vs) ha) fun b hb => ?_
    exact Post.pure hb
macro_rules | `(tactic| sg_db) => `(tactic| exact Mem.storeElems_sizeGe (by sg_h))

theorem Mem.storeRun_sizeGe {s : Store} {sl : SliceValue} {start : Nat} {vs : List GoValue}
    (h : s.SizeGe N₀) : Post (Mem.storeRun ctx s sl start vs) fun r => r.1.SizeGe N₀ := by
  unfold Mem.storeRun; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact Mem.storeRun_sizeGe (by sg_h))

namespace Machine

/-! ## `SizeGe n` through the machine's operations -/

theorem runCommit_sizeGe {α : Type} {c : Commit α} {proj : α → Store} {s : Store}
    (hc : Commit.SizeGe N₀ c proj) (h : s.SizeGe N₀) :
    Post (runCommit c s) fun r => (proj r).SizeGe N₀ := by
  unfold runCommit
  split
  · exact Post.throw
  · exact hc s h
macro_rules | `(tactic| sg_db) => `(tactic| exact runCommit_sizeGe ‹_› (by sg_h))

theorem mapAssignValue.plan_sizeGe {s : Store} {keyTy valueTy : Ty} {b k v : GoValue} :
    Post (mapAssignValue.plan ctx s keyTy valueTy b k v) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold mapAssignValue.plan; sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact mapAssignValue.plan_sizeGe (N₀ := N₀))

theorem mapAssignValue_sizeGe {s : Store} {keyTy valueTy : Ty} {b k v : GoValue} (h : s.SizeGe N₀) :
    Post (mapAssignValue ctx s keyTy valueTy b k v) fun r => r.1.SizeGe N₀ := by
  unfold mapAssignValue
  refine Post.bind mapAssignValue.plan_sizeGe fun c hc => hc s h
macro_rules | `(tactic| sg_db) => `(tactic| exact mapAssignValue_sizeGe (by sg_h))

theorem allocDecls_sizeGe : ∀ {ps : List Param} {env : LocalEnv} {s : Store},
    s.SizeGe N₀ → Post (allocDecls ctx env s ps) fun r => r.2.SizeGe N₀
  | [], env, s, h => by unfold allocDecls; sg
  | p :: ps, env, s, h => by
    unfold allocDecls
    refine Post.bind_any fun v => ?_
    refine Post.bind (Store.alloc_sizeGe h) fun a ha => ?_
    exact allocDecls_sizeGe ha
macro_rules | `(tactic| sg_db) => `(tactic| exact allocDecls_sizeGe (by sg_h))

theorem bindParams_sizeGe : ∀ {ps : List Param} {vs : List GoValue} {env : LocalEnv} {s : Store},
    s.SizeGe N₀ → Post (bindParams ctx env s ps vs) fun r => r.2.SizeGe N₀
  | [], [], env, s, h => by unfold bindParams; sg
  | p :: ps, v :: vs, env, s, h => by
    unfold bindParams
    refine Post.bind_any fun v => ?_
    refine Post.bind (Store.alloc_sizeGe h) fun a ha => ?_
    exact bindParams_sizeGe ha
  | [], _ :: _, env, s, h => by unfold bindParams; sg
  | _ :: _, [], env, s, h => by unfold bindParams; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact bindParams_sizeGe (by sg_h))

theorem applySlice_sizeGe {s : Store} {b : GoValue} {lo hi : Int} {mx : Option Int}
    (h : s.SizeGe N₀) : Post (applySlice ctx s b lo hi mx) fun r => r.2.SizeGe N₀ := by
  unfold applySlice; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applySlice_sizeGe (by sg_h))

theorem applyStrictOp_sizeGe {s : Store} {leafOf : Loc → Loc} {op : StrictOp} {vs : List GoValue}
    (h : s.SizeGe N₀) : Post (applyStrictOp ctx s leafOf op vs) fun r => r.2.1.SizeGe N₀ := by
  unfold applyStrictOp; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStrictOp_sizeGe (by sg_h))

theorem convCapApplyAt_sizeGe {s : Store} {kind : ConvKind} {literal : Bool} {value : GoString}
    {pick : Nat} (h : s.SizeGe N₀) :
    Post (convCapApplyAt ctx s kind literal value pick) fun r => r.2.1.SizeGe N₀ := by
  unfold convCapApplyAt; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact convCapApplyAt_sizeGe (by sg_h))

theorem convCapApply_sizeGe {s : Store} {kind : ConvKind} {literal : Bool} {vs : List GoValue}
    {ch : Choices} (h : s.SizeGe N₀) :
    Post (convCapApply ctx s kind literal vs ch) fun r => r.1.2.1.SizeGe N₀ := by
  unfold convCapApply
  split
  · sg
  · obtain ⟨m, hm⟩ := convRefuse_eq_error kind vs
    rw [hm]; exact Post.error
macro_rules | `(tactic| sg_db) => `(tactic| exact convCapApply_sizeGe (by sg_h))

theorem applyStrictOpPick_sizeGe {s : Store} {leafOf : Loc → Loc} {op : StrictOp}
    {vs : List GoValue} {ch : Choices} (h : s.SizeGe N₀) :
    Post (applyStrictOpPick ctx s leafOf op vs ch) fun r => r.1.2.1.SizeGe N₀ := by
  unfold applyStrictOpPick; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStrictOpPick_sizeGe (by sg_h))

theorem enterFrame.plan_sizeGe {s : Store} {fid : FuncId} {args : List GoValue} :
    Post (enterFrame.plan ctx s fid args) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold enterFrame.plan; sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact enterFrame.plan_sizeGe (N₀ := N₀))

theorem enterFrame_sizeGe {s : Store} {fid : FuncId} {args : List GoValue} (h : s.SizeGe N₀) :
    Post (enterFrame ctx s fid args) fun r => r.2.1.SizeGe N₀ := by
  unfold enterFrame; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact enterFrame_sizeGe (by sg_h))

theorem enterFramePick_sizeGe {s : Store} {fid : FuncId} {args : List GoValue} {ch : Choices}
    (h : s.SizeGe N₀) :
    Post (enterFramePick ctx s fid args ch) fun r =>
      ∀ a, r.1 = .ok a → a.2.1.SizeGe N₀ := by
  unfold enterFramePick
  split
  · rename_i r heq
    refine Post.ok ?_
    intro a ha; cases ha
    exact enterFrame_sizeGe h _ (toResult_ok_inv heq)
  · exact Post.ok (by intro a ha; cases ha)
  · exact Post.error
macro_rules | `(tactic| sg_db) => `(tactic| exact enterFramePick_sizeGe (by sg_h))

theorem enterFramePickV_sizeGe {s : Store} {fid : FuncId} {args : List GoValue} {ch : Choices} :
    Post (enterFramePickV ctx s fid args ch) fun r =>
      ∀ c, r.1 = .ok c → Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold enterFramePickV
  split
  · rename_i c heq
    refine Post.ok ?_
    intro a ha; cases ha
    exact enterFrame.plan_sizeGe _ (toResult_ok_inv heq)
  · exact Post.ok (by intro a ha; cases ha)
  · exact Post.error
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact enterFramePickV_sizeGe (N₀ := N₀))

/-! The one text of the targeted wide operators (`applyStmtOpValueCore.planWith`, at any target
check), one operator at a time (each sweep within the default budget); then the store into the
target (`applyStmtOpCore.targeted`). -/

theorem applyStmtOpValueCore.planWith_sizeGe_allocNew {check : Except Stop Unit} {s : Store} {vs : List GoValue} {typ : _} :
    Post (applyStmtOpValueCore.planWith ctx check s (.allocNew typ) vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValueCore.planWith; sg

theorem applyStmtOpValueCore.planWith_sizeGe_makeSlice {check : Except Stop Unit} {s : Store} {vs : List GoValue} {elem : _} {hasCap : _} :
    Post (applyStmtOpValueCore.planWith ctx check s (.makeSlice elem hasCap) vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValueCore.planWith; sg

theorem applyStmtOpValueCore.planWith_sizeGe_makeMap {check : Except Stop Unit} {s : Store} {vs : List GoValue} {hasSpace : _} :
    Post (applyStmtOpValueCore.planWith ctx check s (.makeMap hasSpace) vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValueCore.planWith; sg

theorem applyStmtOpValueCore.planWith_sizeGe_makeChan {check : Except Stop Unit} {s : Store} {vs : List GoValue} {elem : _} {hasCap : _} :
    Post (applyStmtOpValueCore.planWith ctx check s (.makeChan elem hasCap) vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValueCore.planWith; sg

theorem applyStmtOpValueCore.planWith_sizeGe_copySlice {check : Except Stop Unit} {s : Store} {vs : List GoValue}  :
    Post (applyStmtOpValueCore.planWith ctx check s (.copySlice) vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValueCore.planWith; sg

theorem applyStmtOpValueCore.planWith_sizeGe {check : Except Stop Unit} {s : Store} {op : StmtOp}
    {vs : List GoValue} :
    Post (applyStmtOpValueCore.planWith ctx check s op vs) fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  cases op with
  | allocNew => exact applyStmtOpValueCore.planWith_sizeGe_allocNew
  | makeSlice => exact applyStmtOpValueCore.planWith_sizeGe_makeSlice
  | makeMap => exact applyStmtOpValueCore.planWith_sizeGe_makeMap
  | makeChan => exact applyStmtOpValueCore.planWith_sizeGe_makeChan
  | copySlice => exact applyStmtOpValueCore.planWith_sizeGe_copySlice
  | _ => unfold applyStmtOpValueCore.planWith; sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStmtOpValueCore.planWith_sizeGe (N₀ := N₀))

theorem Commit.valueWithStream_sizeGe {ch : Choices} {ps : List PickRecord}
    {c : Machine.Commit (GoValue × Store × AccessTrace)} (hc : Commit.SizeGe N₀ c fun r => r.2.1) :
    Commit.SizeGe N₀ (Machine.Commit.valueWithStream ch ps c) fun r => r.2.1 := by
  intro s h
  unfold Machine.Commit.valueWithStream
  refine Post.bind (hc s h) fun a ha => ?_
  exact Post.pure ha
macro_rules
  | `(tactic| sg_step) => `(tactic|
      (refine Post.pure (Commit.valueWithStream_sizeGe ?_); intro (_ : Store) (_ : (Store.SizeGe N₀) _)))

theorem Commit.storeValueCoreInto_sizeGe {loc : Loc}
    {c : Machine.Commit (GoValue × Store × AccessTrace)} (hc : Commit.SizeGe N₀ c fun r => r.2.1) :
    Commit.SizeGe N₀ (storeValueCoreInto ctx loc c) fun r => r.1 := by
  intro s h
  unfold storeValueCoreInto storeValueCore
  refine Post.bind (hc s h) fun a ha => ?_
  sg

theorem applyStmtOpCore.targeted_sizeGe {tv : GoValue}
    {p : Except Stop (Machine.Commit (GoValue × Store × AccessTrace))}
    (hp : Post p fun c => Commit.SizeGe N₀ c fun r => r.2.1) :
    Post (applyStmtOpCore.targeted ctx tv p) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.targeted
  exact Post.bind hp fun c hc => Post.bind_any fun loc =>
    Post.pure (Commit.storeValueCoreInto_sizeGe hc)
macro_rules | `(tactic| sg_db) => `(tactic|
  exact applyStmtOpCore.targeted_sizeGe applyStmtOpValueCore.planWith_sizeGe)

/-! `applyStmtOpCore.plan`, one operator at a time (each sweep within the default budget). -/

theorem applyStmtOpCore.plan_sizeGe_allocNew {s : Store} {vs : List GoValue} {typ : _} :
    Post (applyStmtOpCore.plan ctx s (.allocNew typ) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_makeSlice {s : Store} {vs : List GoValue} {elem : _} {hasCap : _} :
    Post (applyStmtOpCore.plan ctx s (.makeSlice elem hasCap) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_makeMap {s : Store} {vs : List GoValue} {hasSpace : _} :
    Post (applyStmtOpCore.plan ctx s (.makeMap hasSpace) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_makeChan {s : Store} {vs : List GoValue} {elem : _} {hasCap : _} :
    Post (applyStmtOpCore.plan ctx s (.makeChan elem hasCap) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_mapAssign {s : Store} {vs : List GoValue} {keyTy : _} {valueTy : _} :
    Post (applyStmtOpCore.plan ctx s (.mapAssign keyTy valueTy) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_appendSlice {s : Store} {vs : List GoValue} {elem : _} :
    Post (applyStmtOpCore.plan ctx s (.appendSlice elem) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_randIntn {s : Store} {vs : List GoValue}  :
    Post (applyStmtOpCore.plan ctx s .randIntn vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_copySlice {s : Store} {vs : List GoValue}  :
    Post (applyStmtOpCore.plan ctx s (.copySlice) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_mapDelete {s : Store} {vs : List GoValue} {keyTy : _} :
    Post (applyStmtOpCore.plan ctx s (.mapDelete keyTy) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_clearMap {s : Store} {vs : List GoValue}  :
    Post (applyStmtOpCore.plan ctx s .clearMap vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_clearSlice {s : Store} {vs : List GoValue} {elem : _} :
    Post (applyStmtOpCore.plan ctx s (.clearSlice elem) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_sortSlice {s : Store} {vs : List GoValue} {elem : _} :
    Post (applyStmtOpCore.plan ctx s (.sortSlice elem) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe_print {s : Store} {vs : List GoValue} {newline : _} :
    Post (applyStmtOpCore.plan ctx s (.print newline) vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOpCore.plan; sg

theorem applyStmtOpCore.plan_sizeGe {s : Store} {op : StmtOp} {vs : List GoValue} :
    Post (applyStmtOpCore.plan ctx s op vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  cases op with
  | allocNew => exact applyStmtOpCore.plan_sizeGe_allocNew
  | makeSlice => exact applyStmtOpCore.plan_sizeGe_makeSlice
  | makeMap => exact applyStmtOpCore.plan_sizeGe_makeMap
  | makeChan => exact applyStmtOpCore.plan_sizeGe_makeChan
  | mapAssign => exact applyStmtOpCore.plan_sizeGe_mapAssign
  | appendSlice => exact applyStmtOpCore.plan_sizeGe_appendSlice
  | randIntn => exact applyStmtOpCore.plan_sizeGe_randIntn
  | copySlice => exact applyStmtOpCore.plan_sizeGe_copySlice
  | mapDelete => exact applyStmtOpCore.plan_sizeGe_mapDelete
  | clearMap => exact applyStmtOpCore.plan_sizeGe_clearMap
  | clearSlice => exact applyStmtOpCore.plan_sizeGe_clearSlice
  | sortSlice => exact applyStmtOpCore.plan_sizeGe_sortSlice
  | print => exact applyStmtOpCore.plan_sizeGe_print
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStmtOpCore.plan_sizeGe (N₀ := N₀))

/-! The stream-consulting heads of the one text, and the machine's plan over them. -/

theorem applyStmtOpValue.planWith_sizeGe_appendSlice {check : Except Stop Unit} {s : Store}
    {ch : Choices} {nt : Nat} {vs : List GoValue} {elem : _} :
    Post (applyStmtOpValue.planWith ctx check s ch (.appendSlice elem) nt vs)
      fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  unfold applyStmtOpValue.planWith; sg

theorem applyStmtOpValue.planWith_sizeGe {check : Except Stop Unit} {s : Store} {ch : Choices}
    {op : StmtOp} {nt : Nat} {vs : List GoValue} :
    Post (applyStmtOpValue.planWith ctx check s ch op nt vs)
      fun c => Commit.SizeGe N₀ c fun r => r.2.1 := by
  cases op with
  | appendSlice => exact applyStmtOpValue.planWith_sizeGe_appendSlice
  | _ => unfold applyStmtOpValue.planWith; sg

theorem Commit.storeValueInto_sizeGe {loc : Loc}
    {c : Machine.Commit (GoValue × Store × Choices × List PickRecord × AccessTrace)}
    (hc : Commit.SizeGe N₀ c fun r => r.2.1) :
    Commit.SizeGe N₀ (storeValueInto ctx loc c) fun r => r.1 := by
  intro s h
  unfold storeValueInto storeValue
  refine Post.bind (hc s h) fun a ha => ?_
  sg

theorem Commit.dropValue_sizeGe
    {c : Machine.Commit (GoValue × Store × Choices × List PickRecord × AccessTrace)}
    (hc : Commit.SizeGe N₀ c fun r => r.2.1) : Commit.SizeGe N₀ (dropValue c) fun r => r.1 := by
  intro s h
  unfold dropValue
  exact Post.map (hc s h)

theorem applyStmtOp.targeted_sizeGe {tv : GoValue}
    {p : Except Stop (Machine.Commit (GoValue × Store × Choices × List PickRecord × AccessTrace))}
    (hp : Post p fun c => Commit.SizeGe N₀ c fun r => r.2.1) :
    Post (applyStmtOp.targeted ctx tv p) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOp.targeted
  exact Post.bind hp fun c hc => Post.bind_any fun loc =>
    Post.pure (Commit.storeValueInto_sizeGe hc)

theorem applyStmtOp.plan_sizeGe {s : Store} {ch : Choices} {op : StmtOp} {nt : Nat}
    {vs : List GoValue} :
    Post (applyStmtOp.plan ctx s ch op nt vs) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold applyStmtOp.plan
  split
  · split
    · exact applyStmtOp.targeted_sizeGe applyStmtOpValue.planWith_sizeGe
    · exact Post.stuck
  · split
    · unfold applyStmtOpValue.plan
      exact Post.map (Post.mono applyStmtOpValue.planWith_sizeGe fun c hc =>
        Commit.dropValue_sizeGe hc)
    · exact applyStmtOp.targeted_sizeGe applyStmtOpValue.planWith_sizeGe
    · exact Post.stuck
  · sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStmtOp.plan_sizeGe (N₀ := N₀))

theorem bindIterVars_sizeGe {env : LocalEnv} {s : Store} {kv vv : Option VarId} {kt vt : Ty}
    {k v : GoValue} (h : s.SizeGe N₀) :
    Post (bindIterVars ctx env s kv vv kt vt k v) fun r => r.2.SizeGe N₀ := by
  unfold bindIterVars; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact bindIterVars_sizeGe (by sg_h))

theorem storeTarget.plan_sizeGe {s : Store} {r : TargetRef} {v : GoValue} :
    Post (storeTarget.plan ctx s r v) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold storeTarget.plan; sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact storeTarget.plan_sizeGe (N₀ := N₀))

theorem unseqLoad.plan_sizeGe {s : Store} {env : LocalEnv} {tg : List (VarId × TargetRef)}
    {bind tgt : VarId} :
    Post (unseqLoad.plan ctx s env tg bind tgt) fun c => Commit.SizeGe N₀ c fun r => r.1 := by
  unfold unseqLoad.plan; sg
set_option hygiene false in
macro_rules | `(tactic| sg_db) => `(tactic| exact unseqLoad.plan_sizeGe (N₀ := N₀))

theorem unseqGuard_sizeGe {s : Store} {g : UnseqGraph} {env : LocalEnv} {st : List UnseqStatus}
    {i : Nat} {test : VarId} {w : Bool} {out : VarId} (h : s.SizeGe N₀) :
    Post (unseqGuard ctx s g env st i test w out) fun r => r.2.1.SizeGe N₀ := by
  unfold unseqGuard; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact unseqGuard_sizeGe (by sg_h))

theorem enterRecvTargets_sizeGe {s : Store} {targets : List Assignee} {vals : List GoValue}
    {body : Stmt} {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (enterRecvTargets s targets vals body env k) fun r => r.2.SizeGe N₀ := by
  unfold enterRecvTargets; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact enterRecvTargets_sizeGe (by sg_h))

theorem applyChanOp_sizeGe {s : Store} {op : ChanStOp} {vs : List GoValue} {env : LocalEnv}
    {k : Cont} (h : s.SizeGe N₀) : Post (applyChanOp ctx s op vs env k) fun r => r.2.1.SizeGe N₀ := by
  unfold applyChanOp; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyChanOp_sizeGe (by sg_h))

theorem applySyncOpCore_sizeGe {s : Store} {op : SyncOp} {vs : List GoValue} {env : LocalEnv}
    {k : Cont} (h : s.SizeGe N₀) :
    Post (applySyncOpCore ctx s op vs env k) fun r => r.2.1.SizeGe N₀ := by
  unfold applySyncOpCore; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applySyncOpCore_sizeGe (by sg_h))

theorem tryDeliver_sizeGe {b : Bool} {s : Store} {targets : List Assignee} {env : LocalEnv}
    {k : Cont} (h : s.SizeGe N₀) : Post (tryDeliver b s targets env k) fun r => r.2.SizeGe N₀ := by
  unfold tryDeliver; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact tryDeliver_sizeGe (by sg_h))

theorem applyTryLock_sizeGe {s : Store} {op : SyncOp} {loc : Loc} {pre : SyncPrim}
    {spurious : Bool} {targets : List Assignee} {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (applyTryLock ctx s op loc pre spurious targets env k) fun r => r.2.1.SizeGe N₀ := by
  unfold applyTryLock; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyTryLock_sizeGe (by sg_h))

theorem applySyncOp_sizeGe {s : Store} {ch : Choices} {op : SyncOp} {vs : List GoValue}
    {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (applySyncOp ctx s ch op vs env k) fun r => r.2.1.SizeGe N₀ := by
  unfold applySyncOp; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applySyncOp_sizeGe (by sg_h))

theorem atomicStore_sizeGe {s : Store} {loc : Loc} {kind : IntKind} {v : Option Int}
    (h : s.SizeGe N₀) : Post (atomicStore ctx s loc kind v) (Store.SizeGe N₀) := by
  unfold atomicStore; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact atomicStore_sizeGe (by sg_h))

theorem applyAtomicOp_sizeGe {s : Store} {op : AtomicOp} {vs : List GoValue} {env : LocalEnv}
    {k : Cont} (h : s.SizeGe N₀) : Post (applyAtomicOp ctx s op vs env k) fun r => r.2.1.SizeGe N₀ := by
  unfold applyAtomicOp; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyAtomicOp_sizeGe (by sg_h))

theorem commitClause_sizeGe {s : Store} {env : LocalEnv} {k : Cont} {c : EvClause}
    (h : s.SizeGe N₀) : Post (commitClause ctx s env k c) fun r => r.2.1.SizeGe N₀ := by
  unfold commitClause; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact commitClause_sizeGe (by sg_h))

/-- What a select's readiness step returns keeps `SizeGe n`: the committed store of a `.done`, and
the store of every pre-committed ready clause of a `.picks`. -/
def SelectOutcome.SizeGe (N₀ : Nat) : SelectOutcome → Prop
  | .done _ σ _ _ => σ.SizeGe N₀
  | .picks _ commits => ∀ (i : Nat) (p : EvClause × Sum (Config × Store × AccessTrace) String),
      commits[i]? = some p → ∀ r, p.2 = .inl r → r.2.1.SizeGe N₀

theorem applySelectCore_sizeGe {s : Store} {clauses : List (SelectClauseHead × Stmt)}
    {d : Option Stmt} {vs : List GoValue} {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (applySelectCore ctx s clauses d vs env k) (SelectOutcome.SizeGe N₀) := by
  unfold applySelectCore
  refine Post.bind_any fun evs => ?_
  dsimp only
  refine Post.bind_any fun ready => ?_
  split
  · split <;> exact Post.pure h
  · refine Post.bind (commitClause_sizeGe h) fun a ha => ?_
    exact Post.pure ha
  · refine Post.bind (Q := fun commits => SelectOutcome.SizeGe N₀ (.picks (selectPoll evs) commits))
      ?_ fun cs hcs => Post.pure hcs
    intro cs hcs i p hp r hpr
    obtain ⟨cl, _, hf⟩ := mapM_getElem?_mem hcs hp
    split at hf
    · rename_i r' heq
      cases hf; cases hpr
      exact commitClause_sizeGe h _ heq
    · cases hf; cases hpr
    · cases hf

theorem applySelect_sizeGe {s : Store} {clauses : List (SelectClauseHead × Stmt)}
    {d : Option Stmt} {vs : List GoValue} {env : LocalEnv} {k : Cont} {ch : Choices}
    (h : s.SizeGe N₀) : Post (applySelect ctx s clauses d vs env k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold applySelect
  refine Post.bind (applySelectCore_sizeGe h) fun o ho => ?_
  split
  · exact Post.pure ho
  · dsimp only
    split
    · rename_i heq
      exact Post.pure (ho _ _ heq _ rfl)
    · exact Post.pure h
    · exact Post.throw
macro_rules | `(tactic| sg_db) => `(tactic| exact applySelect_sizeGe (by sg_h))

theorem storeTarget_sizeGe {s : Store} {r : TargetRef} {v : GoValue} (h : s.SizeGe N₀) :
    Post (storeTarget ctx s r v) fun r => r.1.SizeGe N₀ := by
  unfold storeTarget; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact storeTarget_sizeGe (by sg_h))

theorem unseqLoad_sizeGe {s : Store} {env : LocalEnv} {tg : List (VarId × TargetRef)}
    {bind tgt : VarId} (h : s.SizeGe N₀) :
    Post (unseqLoad ctx s env tg bind tgt) fun r => r.1.SizeGe N₀ := by
  unfold unseqLoad; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact unseqLoad_sizeGe (by sg_h))

theorem applyStmtOpCore_sizeGe {s : Store} {op : StmtOp} {vs : List GoValue} (h : s.SizeGe N₀) :
    Post (applyStmtOpCore ctx s op vs) fun r => r.1.SizeGe N₀ := by
  unfold applyStmtOpCore; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStmtOpCore_sizeGe (by sg_h))

theorem applyStmtOp_sizeGe {s : Store} {ch : Choices} {op : StmtOp} {nt : Nat}
    {vs : List GoValue} (h : s.SizeGe N₀) :
    Post (applyStmtOp ctx s ch op nt vs) fun r => r.1.SizeGe N₀ := by
  unfold applyStmtOp; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyStmtOp_sizeGe (by sg_h))

/-! ## The step function -/

theorem deliverS_sizeGe {α : Type} {s : Store} {k : Cont} {ch : Choices}
    {next : α → Config × Store × Choices × StepLabel} {r : Result α} {chain : List PanicEntry}
    {Q : α → Prop} (h : s.SizeGe N₀) (hr : ∀ a, r = .ok a → Q a)
    (hnext : ∀ a, Q a → (next a).2.1.SizeGe N₀) : (deliverS s k ch next r chain).2.1.SizeGe N₀ := by
  cases r with
  | ok a => exact hnext a (hr a rfl)
  | panic msg => exact h

theorem deliverV_sizeGe {α : Type} {s : Store} {k : Cont} {ch : Choices}
    {next : α → Config × Store × Choices × StepLabel} {r : Result (Commit α)}
    {chain : List PanicEntry} {ps : List PickRecord} {proj : α → Store} (h : s.SizeGe N₀)
    (hr : ∀ c, r = .ok c → Commit.SizeGe N₀ c proj)
    (hnext : ∀ a, (proj a).SizeGe N₀ → (next a).2.1.SizeGe N₀) :
    Post (deliverV s k ch next r chain ps) fun x => x.2.1.SizeGe N₀ := by
  cases r with
  | ok c => exact Post.map (Post.mono (runCommit_sizeGe (hr c rfl) h) hnext)
  | panic msg => exact Post.ok h

macro_rules
  | `(tactic| sg_deliver) => `(tactic| first
      | (refine Post.pure (deliverS_sizeGe (by sg_h) ‹_› ?_); intro _ _; assumption)
      | (refine Post.pure (deliverS_sizeGe (Q := fun _ => True) (by sg_h) ‹_› ?_); intro _ _;
          first | assumption | (dsimp only; sg_h))
      | (refine deliverV_sizeGe (by sg_h) ‹_› ?_; intro _ _; assumption))

theorem stepFrameExit_sizeGe {s : Store} {targets : List (TargetShape × List Expr)}
    {tenv : LocalEnv} {results : List Loc} {ds : List (GoValue × List GoValue)} {k' : Cont}
    {fr : FuncId} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepFrameExit ctx s targets tenv results ds k' fr ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFrameExit; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepFrameExit_sizeGe (by sg_h))

theorem stepUnseqEnter_sizeGe {s : Store} {g : UnseqGraph} {thenB : Stmt} {env : LocalEnv}
    {k : Cont} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepUnseqEnter ctx s g thenB env k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepUnseqEnter; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepUnseqEnter_sizeGe (by sg_h))

theorem stepUnseqNext_sizeGe {s : Store} {g : UnseqGraph} {thenB : Stmt} {st : List UnseqStatus}
    {tg : List (VarId × TargetRef)} {env : LocalEnv} {ph : UnseqPhase} {k : Cont} {ch : Choices}
    (h : s.SizeGe N₀) :
    Post (stepUnseqNext ctx s g thenB st tg env ph k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepUnseqNext; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepUnseqNext_sizeGe (by sg_h))

theorem stepUnseqValue_sizeGe {s : Store} {v : GoValue} {g : UnseqGraph} {thenB : Stmt}
    {st : List UnseqStatus} {tg : List (VarId × TargetRef)} {env : LocalEnv} {ph : UnseqPhase}
    {k : Cont} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepUnseqValue ctx s v g thenB st tg env ph k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepUnseqValue; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepUnseqValue_sizeGe (by sg_h))

theorem stepPanicStop_sizeGe {s : Store} {first : PanicEntry} {rest : List PanicEntry}
    {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepPanicStop ctx s first rest ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepPanicStop; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepPanicStop_sizeGe (by sg_h))

theorem stepRetOther_sizeGe {s : Store} {v : GoValue} {k : Cont} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepRetOther s v k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepRetOther; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepRetOther_sizeGe (by sg_h))

theorem stepNextOther_sizeGe {s : Store} {k : Cont} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepNextOther ctx s k ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepNextOther; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepNextOther_sizeGe (by sg_h))

/-! `stepFn`, one `Config` constructor at a time (each sweep within the default budget). -/

theorem stepFn_sizeGe_exec {s : Store} {ch : Choices} {stmt : _} {env : _} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.exec stmt env k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_evalE {s : Store} {ch : Choices} {e : _} {env : _} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.evalE e env k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_retV {s : Store} {ch : Choices} {v : _} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.retV v k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_next {s : Store} {ch : Choices} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.next k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_signal {s : Store} {ch : Choices} {sg : _} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.signal sg k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_panicking {s : Store} {ch : Choices} {chain : _} {k : _} (h : s.SizeGe N₀) :
    Post (stepFn ctx s (.panicking chain k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_blockedSend {s : Store} {ch : Choices} {c : _} {v : _} {k : _} :
    Post (stepFn ctx s (.blockedSend c v k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_blockedRecv {s : Store} {ch : Choices} {c : _} {targets : _} {elem : _} {env : _} {k : _} :
    Post (stepFn ctx s (.blockedRecv c targets elem env k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_blockedSelect {s : Store} {ch : Choices} {clauses : _} {env : _} {k : _} :
    Post (stepFn ctx s (.blockedSelect clauses env k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

theorem stepFn_sizeGe_blockedSync {s : Store} {ch : Choices} {op : _} {loc : _} {env : _} {k : _} :
    Post (stepFn ctx s (.blockedSync op loc env k) ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepFn; sg

/-- **No machine step shrinks the heap below `n` cells.** -/
theorem stepFn_sizeGe {s : Store} {c : Config} {ch : Choices} (h : s.SizeGe N₀) :
    Post (stepFn ctx s c ch) fun r => r.2.1.SizeGe N₀ := by
  cases c with
  | exec => exact stepFn_sizeGe_exec h
  | evalE => exact stepFn_sizeGe_evalE h
  | retV => exact stepFn_sizeGe_retV h
  | next => exact stepFn_sizeGe_next h
  | signal => exact stepFn_sizeGe_signal h
  | panicking => exact stepFn_sizeGe_panicking h
  | blockedSend => exact stepFn_sizeGe_blockedSend
  | blockedRecv => exact stepFn_sizeGe_blockedRecv
  | blockedSelect => exact stepFn_sizeGe_blockedSelect
  | blockedSync => exact stepFn_sizeGe_blockedSync

/-! ## The drivers, setup, the seed and the pool

`stepFn_sizeGe` lifted to everything that iterates or surrounds the step: the fuel drivers
(`runConfig`, `execStmtLoop`, `stepFnIter`), program setup (`seedGlobals`, the package
initialiser), the seeded entry's cell loader (`seedCells`), and the goroutine pool
(`stepMulti`, `execProgLoop`), whose wake, pairing and spawn steps write the store without
going through `stepFn`. Not stated: `execProgLoopOut` (the output-carrying twin of
`execProgLoop`; `execProgLoopOut_eq_execProgLoop`, `PoolFacts.lean`, relates the two) and the
readout wrappers above setup, which return no store. -/

theorem runConfig_sizeGe : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    s.SizeGe N₀ → Post (runConfig ctx fuel s c ch) fun r => r.1.SizeGe N₀
  | fuel, s, c, ch, h => by
    unfold runConfig
    split
    · exact Post.pure h
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · rename_i fuel'
        refine Post.bind (stepFn_sizeGe h) fun a ha => ?_
        exact runConfig_sizeGe (fuel := fuel') ha

theorem seedGlobals_sizeGe {s : Store} {globals : Array GlobalDef} (h : s.SizeGe N₀) :
    Post (seedGlobals ctx s globals) (Store.SizeGe N₀) := by
  unfold seedGlobals
  split
  · exact Post.error
  · refine Post.bind (Q := fun st => st.1.SizeGe N₀) (Post.forIn_array h ?_) fun st hst => Post.pure hst
    intro g st hst
    sg

theorem execStmtLoop_sizeGe : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    s.SizeGe N₀ → Post (execStmtLoop ctx fuel s c ch) fun r => r.1.SizeGe N₀
  | fuel, s, c, ch, h => by
    unfold execStmtLoop
    split
    · exact Post.pure h
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · rename_i fuel'
        refine Post.bind (stepFn_sizeGe h) fun a ha => ?_
        exact execStmtLoop_sizeGe (fuel := fuel') ha

theorem stepFnIter_sizeGe : ∀ {n : Nat} {s : Store} {c : Config} {ch : Choices},
    s.SizeGe N₀ → Post (stepFnIter ctx n s c ch) fun r => r.2.1.SizeGe N₀
  | 0, s, c, ch, h => by unfold stepFnIter; exact Post.ok h
  | n + 1, s, c, ch, h => by
    unfold stepFnIter
    refine Post.bind (stepFn_sizeGe h) fun a ha => ?_
    exact stepFnIter_sizeGe (n := n) ha

theorem runInitConfig_sizeGe : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    s.SizeGe N₀ → Post (runInitConfig ctx fuel s c ch) fun r => r.1.SizeGe N₀
  | fuel, s, c, ch, h => by
    unfold runInitConfig
    split
    · exact Post.pure h
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · split
        · exact Post.throw
        · rename_i fuel'
          refine Post.bind (stepFn_sizeGe h) fun a ha => ?_
          exact runInitConfig_sizeGe (fuel := fuel') ha

theorem runPkgInitM_sizeGe {fuel : Nat} {s : Store} {ch : Choices} (h : s.SizeGe N₀) :
    Post (runPkgInitM ctx fuel s ch) fun r => r.1.SizeGe N₀ := by
  unfold runPkgInitM
  split
  · exact Post.pure h
  · dsimp only
    split
    · exact Post.error
    · split
      · rename_i r heq; exact Post.pure (runInitConfig_sizeGe h _ heq)
      · exact Post.throw
macro_rules | `(tactic| sg_db) => `(tactic| exact runPkgInitM_sizeGe (by sg_h))
macro_rules | `(tactic| sg_db) => `(tactic| exact stepFn_sizeGe (by sg_h))

theorem spawnStep_sizeGe {s : Store} {cv : GoValue} {args : List GoValue} {k : Cont} {ch : Choices}
    (h : s.SizeGe N₀) : Post (spawnStep ctx s cv args k ch) fun r => r.2.2.1.SizeGe N₀ := by
  unfold spawnStep
  split
  · refine Post.bind (enterFramePickV_sizeGe (N₀ := N₀)) fun a ha => ?_
    obtain ⟨r, ch', ps⟩ := a
    cases r with
    | ok c => exact Post.bind (runCommit_sizeGe (ha c rfl) h) fun b hb => Post.pure hb
    | panic msg => exact Post.pure h
  · exact Post.throw
  · exact Post.throw
macro_rules | `(tactic| sg_db) => `(tactic| exact spawnStep_sizeGe (by sg_h))

theorem resumeRecvDelivery_sizeGe {s : Store} {v : GoValue} {ok : Bool} {targets : List Assignee}
    {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (resumeRecvDelivery s v ok targets env k) fun r => r.2.SizeGe N₀ := by
  unfold resumeRecvDelivery; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact resumeRecvDelivery_sizeGe (by sg_h))

theorem selectRecvDelivery_sizeGe {s : Store} {v : GoValue} {ok : Bool} {targets : List Assignee}
    {body : Stmt} {env : LocalEnv} {k : Cont} (h : s.SizeGe N₀) :
    Post (selectRecvDelivery s v ok targets body env k) fun r => r.2.SizeGe N₀ := by
  unfold selectRecvDelivery; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact selectRecvDelivery_sizeGe (by sg_h))

theorem resumeThread_sizeGe {s : Store} {c : Config} (h : s.SizeGe N₀) :
    Post (resumeThread ctx s c) fun r => r.2.1.SizeGe N₀ := by
  unfold resumeThread; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact resumeThread_sizeGe (by sg_h))

theorem applyPairing_sizeGe {s : Store} {threads : Array Thread} {i : Nat} {bc : Config}
    {cand : Nat × PairTarget} (h : s.SizeGe N₀) :
    Post (applyPairing ctx s threads i bc cand) fun r => r.2.1.SizeGe N₀ := by
  unfold applyPairing; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact applyPairing_sizeGe (by sg_h))

theorem stepThread_sizeGe {s : Store} {threads : Array Thread} {i : Nat} {ch : Choices}
    (h : s.SizeGe N₀) : Post (stepThread ctx s threads i ch) fun r => r.2.1.SizeGe N₀ := by
  unfold stepThread; sg
  all_goals (rename_i hres; exact Post.pure (hres _ rfl))
macro_rules | `(tactic| sg_db) => `(tactic| exact stepThread_sizeGe (by sg_h))

theorem stepThreadInto_sizeGe {m : MultiConfig} {i : Nat} {ch : Choices} (h : m.shared.SizeGe N₀) :
    Post (stepThreadInto ctx m i ch) fun r => r.1.shared.SizeGe N₀ := by
  unfold stepThreadInto; sg
macro_rules | `(tactic| sg_db) => `(tactic| exact stepThreadInto_sizeGe (by sg_h))

/-- **No pool step shrinks the heap below `n` cells.** -/
theorem stepMulti_sizeGe {m : MultiConfig} {ch : Choices} (h : m.shared.SizeGe N₀) :
    Post (stepMulti ctx m ch) fun r => r.1.shared.SizeGe N₀ := by
  unfold stepMulti
  split
  · exact Post.throw
  · split
    · split
      · unfold deadlockOrRefusal; exact Post.error
      · dsimp only
        split
        · refine Post.bind (stepThreadInto_sizeGe h) fun a ha => Post.pure ha
        · exact Post.throw
    · exact stepThreadInto_sizeGe h

/-- **No pool run shrinks the heap below `n` cells**: the store `execProgLoop` returns is `SizeGe n` when the
pool's shared store is. -/
theorem execProgLoop_sizeGe : ∀ {fuel : Nat} {m : MultiConfig} {r : RaceState} {ch : Choices},
    m.shared.SizeGe N₀ → Post (execProgLoop ctx fuel m r ch) fun x => x.1.SizeGe N₀
  | fuel, m, r, ch, h => by
    unfold execProgLoop
    split
    · exact Post.throw
    · split
      · exact Post.throw
      · split
        · rename_i out hout
          have ho : out.SizeGe N₀ := MultiConfig.mainOutcome?_shared hout ▸ h
          split
          · unfold exitOrRefusal; split
            · exact Post.ok ho
            · exact Post.error
          · dsimp only
            split
            · exact Post.pure ho
            · split
              · exact Post.throw
              · rename_i fuel'
                refine Post.bind (stepMulti_sizeGe h) fun a ha => ?_
                refine Post.bind_any fun r' => ?_
                exact execProgLoop_sizeGe (fuel := fuel') ha
        · split
          · unfold deadlockOrRefusal; exact Post.error
          · split
            · exact Post.throw
            · rename_i fuel'
              refine Post.bind (stepMulti_sizeGe h) fun a ha => ?_
              refine Post.bind_any fun r' => ?_
              exact execProgLoop_sizeGe (fuel := fuel') ha

theorem seedAllocFrom_sizeGe {b : Nat} : ∀ {cs : List SeedCell} {s : Store} {k : Nat},
    s.SizeGe N₀ → Post (seedAllocFrom ctx b s k cs) (Store.SizeGe N₀)
  | [], s, k, h => by unfold seedAllocFrom; exact Post.ok h
  | c :: rest, s, k, h => by
    unfold seedAllocFrom
    refine Post.bind_any fun z => ?_
    refine Post.bind (Store.alloc_sizeGe h) fun a ha => ?_
    dsimp only
    split
    · exact Post.error
    · exact seedAllocFrom_sizeGe ha

theorem seedStoreFrom_sizeGe {b : Nat} : ∀ {vs : List GoValue} {s : Store} {k : Nat},
    s.SizeGe N₀ → Post (seedStoreFrom ctx b s k vs) (Store.SizeGe N₀)
  | [], s, k, h => by unfold seedStoreFrom; exact Post.ok h
  | v :: rest, s, k, h => by
    unfold seedStoreFrom
    refine Post.bind (storeLoc_sizeGe h) fun a ha => ?_
    exact seedStoreFrom_sizeGe ha

theorem seedCells_sizeGe {s : Store} {seed : Array SeedCell} (h : s.SizeGe N₀) :
    Post (seedCells ctx s seed) fun r => r.1.SizeGe N₀ := by
  unfold seedCells
  dsimp only
  refine Post.bind_any fun vals => ?_
  refine Post.bind (seedAllocFrom_sizeGe h) fun sA hA => ?_
  refine Post.bind (seedStoreFrom_sizeGe hA) fun sS hS => Post.pure hS

/-- A loop over a list zipped with a range, whose body allocates one cell per element. -/
theorem forIn_alloc_count {α : Type}
    {f : α → Store × Std.Legacy.Range → Except Stop (ForInStep (Store × Std.Legacy.Range))}
    (hf : ∀ a s r b, f a (s, r) = .ok b → r.start < r.stop →
      ∃ s' : Store, b = .yield (s', { r with start := r.start + r.step })
        ∧ s'.heap.size = s.heap.size + 1) :
    ∀ (l : List α) (s : Store) (r : Std.Legacy.Range) (out : Store × Std.Legacy.Range),
      r.step = 1 → r.start + l.length ≤ r.stop → forIn l (s, r) f = .ok out →
      out.1.heap.size = s.heap.size + l.length
  | [], s, r, out, _, _, h => by
    cases h
    rfl
  | a :: l, s, r, out, hstep, hlen, h => by
    simp only [List.forIn_cons] at h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain ⟨s', rfl, hs'⟩ := hf a s r b hb (by omega)
    have := forIn_alloc_count hf l s' { r with start := r.start + r.step } out hstep
      (by simp only [hstep]; omega) h
    simp only [List.length_cons]
    omega

/-- **Seeding the globals allocates exactly one cell per global**: the store `seedGlobals`
returns has `globals.size` cells (it starts from a store with none, by its own check). -/
theorem seedGlobals_size {s : Store} {globals : Array GlobalDef} :
    Post (seedGlobals ctx s globals) fun sf => sf.heap.size = globals.size := by
  unfold seedGlobals
  split
  · exact Post.error
  · rename_i h0
    have hs0 : s.heap.size = 0 := by
      simpa [Store.nextAddr] using h0
    intro sf h
    dsimp only at h
    rw [bind_eq_ok] at h
    obtain ⟨st, hloop, hsf⟩ := h
    cases hsf
    rw [← Array.forIn_toList] at hloop
    have := forIn_alloc_count ?_ globals.toList s _ st rfl
      (by simp [Std.toStream]) hloop
    · simpa [hs0] using this
    · intro g s₁ r b hb hlt
      have hn : Std.Stream.next? r
          = some (r.start, { r with start := r.start + r.step }) := by
        show (if r.start < r.stop then _ else _) = _
        rw [ite_eq_left hlt]
      simp only [hn] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨v, -, hb⟩ := hb
      rw [bind_eq_ok] at hb
      obtain ⟨⟨loc, s₂⟩, ha, hb⟩ := hb
      dsimp only at hb
      split at hb
      · cases hb
      · cases hb
        exact ⟨s₂, rfl, (alloc_shape ha).2.1⟩

/-- **A step never shrinks the heap.** -/
theorem stepFn_heap_size_le {s : Store} {c : Config} {ch : Choices} {c' : Config} {s' : Store}
    {ch' : Choices} {l : StepLabel} (h : stepFn ctx s c ch = .ok (c', s', ch', l)) :
    s.heap.size ≤ s'.heap.size :=
  stepFn_sizeGe (N₀ := s.heap.size) (Nat.le_refl _) _ h

end Machine

/-- **No run shrinks the heap.** -/
theorem ExecutionStatement.Prefix.sizeGe {ctx : ProgramCtx} {m : Nat} {s sf : Store}
    {c cf : Machine.Config} {ch chf : Choices} {ls : List StepLabel}
    (hp : ExecutionStatement.Prefix ctx m s c ch ls sf cf chf) : s.SizeGe N₀ → sf.SizeGe N₀ := by
  induction hp with
  | done => exact id
  | step hs _ ih => exact fun h => ih (Machine.stepFn_sizeGe h _ hs)

end GoLean.GoCore
