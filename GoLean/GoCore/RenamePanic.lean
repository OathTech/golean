import GoLean.GoCore.RenameWide
import GoLean.GoCore.StepFnFacts

/-!
# Renaming addresses: panics

[AGENT lane design/symbolic-memory-1128], 2026-11-30. The panic clause of the memory primitives
and of the wide operators' value forms (`docs/2026-11-28_symbolic-memory-design.md` §2): an
operation that raises a recoverable panic on the left raises THE SAME panic — the same text — on
the right. Same direction as the success statements; the converse is this at the inverse
renaming.

A panic text never contains an address: the only panics here are an index out of range (the
index and the array's length), a nil dereference, and the allocation-size panics of `make` and
`append`. Stores, allocations and the normalizer never panic at all (`Mem.store_noPanic`,
`Store.alloc_noPanic`, `normalizeValueForTy_noPanic`), so they need no clause.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- The left computation's panics are the right computation's, text included. -/
def PanicSim {α α' : Type} (x : Except Stop α) (x' : Except Stop α') : Prop :=
  ∀ m, x = .error (Stop.panic m) → x' = .error (Stop.panic m)

theorem PanicSim.rfl {α : Type} {x : Except Stop α} : PanicSim x x := fun _ h => h

theorem PanicSim.of_eq {α : Type} {x x' : Except Stop α} (h : x' = x) : PanicSim x x' :=
  fun _ hx => h ▸ hx

theorem PanicSim.of_noPanic {α α' : Type} {x : Except Stop α} {x' : Except Stop α'}
    (h : NoPanic x) : PanicSim x x' := fun m hx => absurd hx (h m)

/-- Sequencing: the heads agree on successes (related results) and on panics, and the
continuations agree on panics at related results. -/
theorem PanicSim.bind {α α' β β' : Type} {R : α → α' → Prop} {x : Except Stop α}
    {x' : Except Stop α'} {f : α → Except Stop β} {f' : α' → Except Stop β'}
    (hok : ∀ a, x = .ok a → ∃ a', x' = .ok a' ∧ R a a') (hp : PanicSim x x')
    (hf : ∀ a a', R a a' → PanicSim (f a) (f' a')) : PanicSim (x >>= f) (x' >>= f') := by
  intro m h
  cases hx : x with
  | error e =>
    rw [hx] at h
    have he : e = Stop.panic m := Except.error.inj h
    subst he
    rw [hp m hx]
    rfl
  | ok a =>
    rw [hx] at h
    obtain ⟨a', hx', hr⟩ := hok a hx
    rw [hx']
    exact hf a a' hr m h

/-- A load's panic is an index out of range somewhere on its path: the same index, and an array
of the same length on the right. -/
theorem loadLoc_panicSim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    ∀ {l l' : Loc}, Loc.rename π l = some l' → PanicSim (loadLoc ctx s l) (loadLoc ctx s' l')
  | .base a, l', hl => by
    intro m hm
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ha
    obtain ⟨i⟩ := a
    simp only [loadLoc, Heap.lookup, hc] at hm
    cases c <;> simp [stuck_def, pure, Except.pure] at hm
  | .field b t f, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [loadLoc]
    refine PanicSim.bind (R := fun v v' => GoValue.rename π v = some v')
      (fun v hv => by
        obtain ⟨v', hv', hl'⟩ := loadLoc_rename h hb hv
        exact ⟨v', hl', hv'⟩)
      (loadLoc_panicSim h hb) (fun v v' hv => ?_)
    -- past the base load a field access only refuses
    refine PanicSim.of_noPanic ?_
    intro m hm
    cases v <;> simp only [stuck_def] at hm <;> try (cases hm; done)
    split at hm
    · cases hm
    · split at hm <;> cases hm
  | .index b i, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [loadLoc]
    refine PanicSim.bind (R := fun v v' => GoValue.rename π v = some v')
      (fun v hv => by
        obtain ⟨v', hv', hl'⟩ := loadLoc_rename h hb hv
        exact ⟨v', hl', hv'⟩)
      (loadLoc_panicSim h hb) (fun v v' hv => ?_)
    cases v with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨vs', hvs, rfl⟩ := hv
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      intro m hm
      simp only at hm ⊢
      unfold arrayGet arrayIndexNat at hm ⊢
      rw [hlen]
      by_cases hneg : i < 0
      · simpa [hneg, indexOutOfRangePanic, bind, Except.bind] using hm
      · by_cases hlt : i.toNat < values.size
        · simp [hneg, hlt, bind, Except.bind, pure, Except.pure] at hm
        · simpa [hneg, hlt, indexOutOfRangePanic, bind, Except.bind] using hm
    | _ =>
      refine PanicSim.of_noPanic ?_
      intro m hm
      simp only [stuck_def] at hm
      cases hm

theorem Mem.load_panicSim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') : PanicSim (Mem.load ctx s l) (Mem.load ctx s' l') := by
  unfold Mem.load
  exact PanicSim.bind (R := fun _ _ => True)
    (fun v hv => by
      obtain ⟨v', -, hl'⟩ := loadLoc_rename h hl hv
      exact ⟨v', hl', trivial⟩)
    (loadLoc_panicSim h hl) (fun _ _ _ => PanicSim.of_noPanic (NoPanic.pure _))

theorem Mem.loadElems_panicSim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {base base' : Loc} (hb : Loc.rename π base = some base') :
    ∀ (n start : Nat),
      PanicSim (Mem.loadElems ctx s base start n) (Mem.loadElems ctx s' base' start n)
  | 0, start => PanicSim.of_noPanic (by simp only [Mem.loadElems]; exact NoPanic.pure _)
  | n + 1, start => by
    have hidx : Loc.rename π (.index base (Int.ofNat start))
        = some (.index base' (Int.ofNat start)) := by
      simp only [Loc.rename, hb, Option.map_some]
    simp only [Mem.loadElems]
    refine PanicSim.bind (R := fun _ _ => True)
      (fun r hr => by
        obtain ⟨v, t⟩ := r
        obtain ⟨v', t', -, hl'⟩ := Mem.load_rename h hidx hr
        exact ⟨(v', t'), hl', trivial⟩)
      (Mem.load_panicSim h hidx) (fun r r' _ => ?_)
    refine PanicSim.bind (R := fun _ _ => True)
      (fun r₂ hr₂ => by
        obtain ⟨vs, ts⟩ := r₂
        obtain ⟨vs', ts', -, hl'⟩ := Mem.loadElems_rename h hb n (start + 1) hr₂
        exact ⟨(vs', ts'), hl', trivial⟩)
      (Mem.loadElems_panicSim h hb n (start + 1))
      (fun _ _ _ => PanicSim.of_noPanic (NoPanic.pure _))

theorem Mem.loadRun_panicSim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl') (count : Nat) :
    PanicSim (Mem.loadRun ctx s sl count) (Mem.loadRun ctx s' sl' count) := by
  obtain ⟨hb, ho, -, -⟩ := hsl
  unfold Mem.loadRun
  cases hsb : sl.base with
  | none =>
    refine PanicSim.of_noPanic ?_
    simp only
    split
    · exact NoPanic.pure _
    · exact NoPanic.stuck _
  | some b =>
    rw [hsb] at hb
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', hb''⟩ := hb
    rw [← hb'']
    simp only
    rw [ho]
    exact Mem.loadElems_panicSim h hb' count sl.offset

theorem validateSlice_noPanic (sl : SliceValue) : NoPanic (validateSlice sl) := by
  intro m hm
  unfold validateSlice at hm
  simp only [bind, Except.bind, stuck_def, pure, Except.pure] at hm
  split at hm
  · cases hm
  · split at hm
    · cases hm
    · split at hm <;> cases hm

theorem Mem.loadSlice_panicSim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl') :
    PanicSim (Mem.loadSlice ctx s sl) (Mem.loadSlice ctx s' sl') := by
  have hval := validateSlice_renamed hsl
  obtain ⟨hb, ho, hlen, -⟩ := hsl
  unfold Mem.loadSlice
  rw [hval]
  refine PanicSim.bind (R := fun _ _ => True) (fun u hu => ⟨u, hu, trivial⟩) PanicSim.rfl
    (fun _ _ _ => ?_)
  cases hsb : sl.base with
  | none =>
    rw [hsb] at hb
    simp only [renameOptLoc, Option.some.injEq] at hb
    rw [← hb]
    exact PanicSim.rfl
  | some b =>
    rw [hsb] at hb
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', hb''⟩ := hb
    rw [← hb'']
    simp only
    rw [ho, hlen]
    exact PanicSim.bind (R := fun _ _ => True)
      (fun r hr => by
        obtain ⟨vs, ts⟩ := r
        obtain ⟨vs', ts', -, hl'⟩ := Mem.loadElems_rename h hb' sl.len sl.offset hr
        exact ⟨(vs', ts'), hl', trivial⟩)
      (Mem.loadElems_panicSim h hb' sl.len sl.offset)
      (fun _ _ _ => PanicSim.of_noPanic (NoPanic.pure _))

/-! ## The wide operators' value forms -/

theorem valueAsInt_noPanic (v : GoValue) : NoPanic (valueAsInt v) := by
  intro m hm
  cases v <;> simp [valueAsInt, stuck_def, pure, Except.pure] at hm

theorem valueAsSlice_noPanic (v : GoValue) : NoPanic (valueAsSlice v) := by
  intro m hm
  cases v <;> simp [valueAsSlice, stuck_def, pure, Except.pure] at hm

/-- An integer operand reads the same on both sides. -/
theorem valueAsInt_ok_rename {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v')
    (n : Int) (h : valueAsInt v = .ok n) : ∃ n', valueAsInt v' = .ok n' ∧ n = n' := by
  cases valueAsInt_rename h hv
  exact ⟨n, h, rfl⟩

/-- The integer head of a plan: both sides read the same integer, or the left refuses. -/
theorem PanicSim.bindInt {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v')
    {β β' : Type} {f : Int → Except Stop β} {f' : Int → Except Stop β'}
    (hf : ∀ n, PanicSim (f n) (f' n)) :
    PanicSim (valueAsInt v >>= f) (valueAsInt v' >>= f') :=
  PanicSim.bind (R := Eq) (valueAsInt_ok_rename hv) (PanicSim.of_noPanic (valueAsInt_noPanic v))
    (fun n _ hn => hn ▸ hf n)

/-- The slice head of a plan: both sides read a slice, the right one the left one renamed. -/
theorem PanicSim.bindSlice {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v')
    {β β' : Type} {f : SliceValue → Except Stop β} {f' : SliceValue → Except Stop β'}
    (hf : ∀ sl sl', SliceValue.Renamed π sl sl' → PanicSim (f sl) (f' sl')) :
    PanicSim (valueAsSlice v >>= f) (valueAsSlice v' >>= f') :=
  PanicSim.bind (R := SliceValue.Renamed π)
    (fun _ hsl => valueAsSlice_rename hsl hv)
    (PanicSim.of_noPanic (valueAsSlice_noPanic v)) hf

/-- A head that is the same computation on both sides. -/
theorem PanicSim.bindSame {α β β' : Type} {x : Except Stop α} {f : α → Except Stop β}
    {f' : α → Except Stop β'} (hf : ∀ a, PanicSim (f a) (f' a)) :
    PanicSim (x >>= f) (x >>= f') :=
  PanicSim.bind (R := Eq) (fun a ha => ⟨a, ha, Eq.refl a⟩) PanicSim.rfl (fun a _ h => h ▸ hf a)

/-- Two target checks that agree: a pass on the left is a pass on the right, a panic on the left
is the same panic on the right. The machine's check of a target and of its image are such a pair
(`targetCheck_pair`, `RenameStmt.lean`); so is any check with itself. -/
def CheckPair (check check' : Except Stop Unit) : Prop :=
  (∀ u, check = .ok u → check' = .ok ()) ∧ PanicSim check check'

theorem CheckPair.refl (check : Except Stop Unit) : CheckPair check check :=
  ⟨fun _ h => h, PanicSim.rfl⟩

theorem PanicSim.bindCheck {check check' : Except Stop Unit} (hck : CheckPair check check')
    {β β' : Type} {f : Unit → Except Stop β} {f' : Unit → Except Stop β'}
    (hf : ∀ u u', PanicSim (f u) (f' u')) : PanicSim (check >>= f) (check' >>= f') :=
  PanicSim.bind (R := fun _ _ => True) (fun u hu => ⟨(), hck.1 u hu, trivial⟩) hck.2
    (fun u u' _ => hf u u')

/-- Walk two plans that are the same computation except for their target check. -/
local macro "psim_walk" : tactic => `(tactic|
  repeat' first
    | (refine PanicSim.bindSame fun _ => ?_)
    | (refine PanicSim.bindCheck (by assumption) fun _ _ => ?_)
    | exact PanicSim.of_noPanic (NoPanic.pure _)
    | (split <;> rename_i hc <;> (try simp only [hc, ↓reduceIte]))
    | exact PanicSim.rfl)

/-- **The five stream-free targeted operators: the left plan's panic is the right plan's**, at
two target checks that agree. -/
theorem applyStmtOpValueCore_planWith_panicSim {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') {check check' : Except Stop Unit} (hck : CheckPair check check')
    {op : StmtOp} {vs vs' : List GoValue} (hvs : renameList π vs = some vs') :
    PanicSim (applyStmtOpValueCore.planWith ctx check s op vs)
      (applyStmtOpValueCore.planWith ctx check' s' op vs') := by
  cases op with
  | allocNew typ =>
    rcases vs with _ | ⟨value, _ | ⟨x, r⟩⟩
    · cases renameList_nil_inv hvs; exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨value', r1, rfl, -, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      simp only [applyStmtOpValueCore.planWith]
      psim_walk
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
  | makeSlice elem hasCap =>
    rcases vs with _ | ⟨lenV, _ | ⟨capV, _ | ⟨x, r⟩⟩⟩
    · cases hasCap <;> exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨lenV', r1, rfl, hlv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      cases hasCap
      · simp only [applyStmtOpValueCore.planWith, pure_bind]
        exact PanicSim.bindInt hlv fun _ => by psim_walk
      · exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨lenV', r1, rfl, hlv, hr1⟩ := renameList_cons_inv hvs
      obtain ⟨capV', r2, rfl, hcv, hr2⟩ := renameList_cons_inv hr1
      cases renameList_nil_inv hr2
      cases hasCap
      · exact PanicSim.of_noPanic (NoPanic.stuck _)
      · simp only [applyStmtOpValueCore.planWith, pure_bind]
        exact PanicSim.bindInt hlv fun _ => PanicSim.bindInt hcv fun _ => by psim_walk
    · cases hasCap <;> exact PanicSim.of_noPanic (NoPanic.stuck _)
  | makeMap hasSpace =>
    rcases vs with _ | ⟨spaceV, _ | ⟨x, r⟩⟩
    · cases renameList_nil_inv hvs
      cases hasSpace <;> simp only [applyStmtOpValueCore.planWith, pure_bind] <;> psim_walk
    · obtain ⟨spaceV', r1, rfl, hsv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      cases hasSpace
      · exact PanicSim.of_noPanic (NoPanic.stuck _)
      · simp only [applyStmtOpValueCore.planWith, pure_bind]
        exact PanicSim.bindInt hsv fun _ => by psim_walk
    · cases hasSpace <;> exact PanicSim.of_noPanic (NoPanic.stuck _)
  | makeChan elem hasCap =>
    rcases vs with _ | ⟨capV, _ | ⟨x, r⟩⟩
    · cases renameList_nil_inv hvs
      cases hasCap <;> simp only [applyStmtOpValueCore.planWith, pure_bind] <;> psim_walk
    · obtain ⟨capV', r1, rfl, hcv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      cases hasCap
      · exact PanicSim.of_noPanic (NoPanic.stuck _)
      · simp only [applyStmtOpValueCore.planWith, pure_bind]
        exact PanicSim.bindInt hcv fun _ => by psim_walk
    · cases hasCap <;> exact PanicSim.of_noPanic (NoPanic.stuck _)
  | copySlice =>
    rcases vs with _ | ⟨dstV, _ | ⟨srcV, _ | ⟨x, r⟩⟩⟩
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨dstV', r1, rfl, hdv, hr1⟩ := renameList_cons_inv hvs
      obtain ⟨srcV', r2, rfl, hsv, hr2⟩ := renameList_cons_inv hr1
      cases renameList_nil_inv hr2
      simp only [applyStmtOpValueCore.planWith]
      refine PanicSim.bindSlice hdv fun dst dst' hdr => ?_
      refine PanicSim.bindSlice hsv fun src src' hsr => ?_
      rw [validateSlice_renamed hdr, validateSlice_renamed hsr, hdr.2.2.1, hsr.2.2.1]
      refine PanicSim.bindSame fun _ => ?_
      refine PanicSim.bindSame fun _ => ?_
      refine PanicSim.bind (R := fun _ _ => True)
        (fun r hr => by
          obtain ⟨vals, tr⟩ := r
          obtain ⟨vals', tr', -, hl'⟩ := Mem.loadRun_rename hrel hsr hr
          exact ⟨(vals', tr'), hl', trivial⟩)
        (Mem.loadRun_panicSim hrel hsr _) (fun _ _ _ => ?_)
      psim_walk
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
  | appendSlice e => exact PanicSim.rfl
  | randIntn => exact PanicSim.rfl
  | _ => exact PanicSim.of_noPanic (NoPanic.stuck _)

/-- **The seven targeted operators: the left plan's panic is the right plan's** (at any target
two checks that agree; the two stream-consulting heads consult the same stream on both sides). -/
theorem applyStmtOpValue_planWith_panicSim {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') {check check' : Except Stop Unit} (hck : CheckPair check check')
    {ch : Choices} {op : StmtOp} {nt : Nat}
    {vs vs' : List GoValue} (hvs : renameList π vs = some vs') :
    PanicSim (applyStmtOpValue.planWith ctx check s ch op nt vs)
      (applyStmtOpValue.planWith ctx check' s' ch op nt vs') := by
  cases op with
  | appendSlice elem =>
    rcases vs with _ | ⟨sliceV, _ | ⟨elemsV, _ | ⟨x, r⟩⟩⟩
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨sliceV', r1, rfl, hslv, hr1⟩ := renameList_cons_inv hvs
      obtain ⟨elemsV', r2, rfl, helv, hr2⟩ := renameList_cons_inv hr1
      cases renameList_nil_inv hr2
      simp only [applyStmtOpValue.planWith]
      refine PanicSim.bindSlice hslv fun sl sl' hsr => ?_
      refine PanicSim.bindSlice helv fun el el' her => ?_
      rw [validateSlice_renamed hsr, validateSlice_renamed her, hsr.2.2.1, hsr.2.2.2]
      refine PanicSim.bindSame fun _ => ?_
      refine PanicSim.bindSame fun _ => ?_
      refine PanicSim.bind (R := fun r r' => r'.1.size = r.1.size)
        (fun r hr => by
          obtain ⟨vals, tr⟩ := r
          obtain ⟨vals', tr', hren, hl'⟩ := Mem.loadSlice_rename hrel her hr
          exact ⟨(vals'.toArray, tr'), hl', by simpa using renameList_length hren⟩)
        (Mem.loadSlice_panicSim hrel her) (fun r r' hsize => ?_)
      simp only [hsize]
      refine PanicSim.bindCheck hck fun _ _ => ?_
      split
      · exact PanicSim.of_noPanic (NoPanic.pure _)
      · refine PanicSim.bindSame fun elemSize => ?_
        split
        · exact PanicSim.rfl
        · refine PanicSim.bindSame fun pointerful => ?_
          refine PanicSim.bind (R := fun _ _ => True)
            (fun r hr => by
              obtain ⟨vals, tr⟩ := r
              obtain ⟨vals', tr', -, hl'⟩ := Mem.loadSlice_rename hrel hsr hr
              exact ⟨(vals'.toArray, tr'), hl', trivial⟩)
            (Mem.loadSlice_panicSim hrel hsr) (fun _ _ _ => ?_)
          refine PanicSim.of_noPanic ?_
          exact NoPanic.bind (appendSpillFootprintCheck_noPanic _ _ _) fun _ =>
            NoPanic.bind (buildAppendBackingValue_noPanic _ _ _ _) fun _ => NoPanic.pure _
    · exact PanicSim.of_noPanic (NoPanic.stuck _)
  | randIntn =>
    rcases vs with _ | ⟨bv, _ | ⟨x, r⟩⟩
    · cases renameList_nil_inv hvs; exact PanicSim.of_noPanic (NoPanic.stuck _)
    · obtain ⟨bv', r1, rfl, hbv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      cases bv with
      | int n k =>
        simp only [GoValue.rename, Option.some.injEq] at hbv
        subst hbv
        cases k <;> simp only [applyStmtOpValue.planWith] <;> psim_walk
      | _ => exact PanicSim.of_noPanic (NoPanic.stuck _)
    · exact PanicSim.of_noPanic (by
        cases bv with
        | int n k => cases k <;> exact NoPanic.stuck _
        | _ => exact NoPanic.stuck _)
  | _ =>
    simp only [applyStmtOpValue.planWith]
    intro m hm
    cases hcore : applyStmtOpValueCore.planWith ctx check s _ vs with
    | error e =>
      rw [hcore] at hm
      have he : e = Stop.panic m := Except.error.inj hm
      subst he
      rw [applyStmtOpValueCore_planWith_panicSim hrel hck hvs m hcore]
      rfl
    | ok c => rw [hcore] at hm; cases hm

/-- **A wide operator's value form that panics on the left panics on the right, with the same
text.** (Its commit never panics — `applyStmtOpValue_planWith_commit_noPanic` — so the panic is
the validate phase's.) -/
theorem applyStmtOpValue_rename_panic {π : Renaming} {s s' : Store} (hrel : Store.Rel π s s')
    {ch : Choices} {op : StmtOp} {nt : Nat} {vs vs' : List GoValue} {m : String}
    (hvs : renameList π vs = some vs')
    (h : applyStmtOpValue ctx s ch op nt vs = .error (Stop.panic m)) :
    applyStmtOpValue ctx s' ch op nt vs' = .error (Stop.panic m) := by
  unfold applyStmtOpValue applyStmtOpValue.plan at h ⊢
  cases hplan : applyStmtOpValue.planWith ctx (pure ()) s ch op nt vs with
  | error e =>
    rw [hplan] at h
    have he : e = Stop.panic m := Except.error.inj h
    subst he
    rw [applyStmtOpValue_planWith_panicSim hrel (CheckPair.refl _) hvs m hplan]
    rfl
  | ok c =>
    rw [hplan] at h
    exact absurd h (applyStmtOpValue_planWith_commit_noPanic _ _ _ _ _ _ c hplan s m)

end GoLean.GoCore.Machine
