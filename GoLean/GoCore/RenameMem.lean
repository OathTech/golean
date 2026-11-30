import GoLean.GoCore.Rename
import GoLean.GoCore.Ops

/-!
# Renaming addresses: the memory primitives

[AGENT lane design/symbolic-memory-1128], 2026-11-28. The first operator-level facts of «memory
is symbolic» (`docs/2026-11-28_symbolic-memory-design.md`; definitions in `Rename.lean`).

Stated in ONE direction: what the left store answers, the right store answers renamed. The
other direction is the same statement at the inverse renaming (`Store.Rel.inv`,
`Renaming.IsInv`). The renamability of a result is a CONCLUSION, never a premise.

So far: the read side — `loadLoc_rename`, `Mem.load_rename`. A load allocates nothing, so the
renaming is the same before and after.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- A non-trivial instance of `Store.Rel`, so the relation is seen to be inhabited beyond the
empty renaming: a store with a dead cell at address 0 and an integer at address 1, and the
compact store holding that integer at address 0, related by `1 ↦ 0`. -/
example :
    Store.Rel (fun a => if a = ⟨1⟩ then some ⟨0⟩ else none)
      { heap := #[.dead, .value .int (.int 7 .int)] } { heap := #[.value .int (.int 7 .int)] } := by
  intro a a' h
  dsimp only at h
  split at h
  · rename_i ha
    cases h
    subst ha
    exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

/-! ## Lists and fields -/

theorem renameList_getElem? {π : Renaming} :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      ∀ (i : Nat) (v : GoValue), vs[i]? = some v →
        ∃ v', vs'[i]? = some v' ∧ GoValue.rename π v = some v'
  | [], _, _, i, v, hi => by simp at hi
  | w :: ws, vs', h, i, v, hi => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π w with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameList π ws with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨w', rfl, h1⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact renameList_getElem? h2 j v hi

theorem renameList_length {π : Renaming} :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' → vs'.length = vs.length
  | [], _, h => by
    simp only [renameList, Option.some.injEq] at h
    subst h; rfl
  | w :: ws, vs', h => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π w with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameList π ws with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [List.length_cons, renameList_length h2]

/-- Two optional values, both absent or the second the first renamed. -/
def OptRel (π : Renaming) : Option GoValue → Option GoValue → Prop
  | none, none => True
  | some v, some v' => GoValue.rename π v = some v'
  | _, _ => False

/-- The field search's fold step (`StructFields.lookup`). -/
private def lookupStep (needle : String) (found : Option GoValue) (nv : String × GoValue) :
    Option GoValue :=
  match found with
  | some value => some value
  | none => if nv.1 == needle then some nv.2 else none

private theorem lookup_foldl {π : Renaming} (needle : String) :
    ∀ {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' →
      ∀ {acc acc' : Option GoValue}, OptRel π acc acc' →
        OptRel π (fs.foldl (lookupStep needle) acc) (fs'.foldl (lookupStep needle) acc')
  | [], _, h, acc, acc', ha => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    exact ha
  | (n, v) :: fs, fs', h, acc, acc', ha => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some v' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws =>
        rw [h1, h2] at h
        cases h
        simp only [List.foldl_cons]
        refine lookup_foldl needle h2 ?_
        cases acc with
        | some a =>
          cases acc' with
          | some a' => exact ha
          | none => exact ha.elim
        | none =>
          cases acc' with
          | some a' => exact ha.elim
          | none =>
            simp only [lookupStep]
            split
            · exact h1
            · trivial

/-- A struct's field lookup commutes with the renaming: the same field is found, renamed. -/
theorem StructFields.lookup_rename {π : Renaming} {fields : Array (String × GoValue)}
    {fs' : List (String × GoValue)} (h : renameFields π fields.toList = some fs')
    (needle : String) :
    OptRel π (StructFields.lookup fields needle) (StructFields.lookup fs'.toArray needle) := by
  have key := lookup_foldl needle h (acc := none) (acc' := none) trivial
  simp only [StructFields.lookup, ← Array.foldl_toList]
  exact key

/-- An array index read succeeds exactly at a non-negative index with an element there. -/
theorem arrayGet_ok_iff {values : Array GoValue} {i : Int} {w : GoValue} :
    arrayGet values i = .ok w ↔ ¬ i < 0 ∧ values[i.toNat]? = some w := by
  unfold arrayGet arrayIndexNat
  by_cases hneg : i < 0
  · simp [hneg, indexOutOfRangePanic, panic_def, bind, Except.bind]
  · by_cases hlt : i.toNat < values.size
    · simp [hneg, hlt, bind, Except.bind, pure, Except.pure]
    · simp [hneg, hlt, indexOutOfRangePanic, panic_def, bind, Except.bind]

/-! ## Loads -/

/-- **A load commutes with the renaming.** In related stores, a location inside the renaming
that loads on the left loads at its image on the right, and the value loaded there is the left
value renamed — in particular the left value IS renamable: the related part of the store is
closed. -/
theorem loadLoc_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    ∀ {l l' : Loc} {v : GoValue}, Loc.rename π l = some l' → loadLoc ctx s l = .ok v →
      ∃ v', GoValue.rename π v = some v' ∧ loadLoc ctx s' l' = .ok v'
  | .base a, l', v, hl, hv => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ha
    obtain ⟨i⟩ := a
    obtain ⟨i'⟩ := a'
    simp only [loadLoc, Heap.lookup, hc] at hv
    cases c with
    | value ty w =>
      obtain ⟨w', hw, rfl⟩ := HeapCell.rename_value hcc
      simp only [pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      exact ⟨w', hw, by simp only [loadLoc, Heap.lookup, hc']; rfl⟩
    | mapPayload es n => cases hv
    | chanPayload b c d => cases hv
    | dead => cases hv
  | .field b t f, l', v, hl, hv => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [loadLoc] at hv
    cases hbv : loadLoc ctx s b with
    | error e => rw [hbv] at hv; cases hv
    | ok bv =>
      rw [hbv] at hv
      obtain ⟨bv', hbv', hload'⟩ := loadLoc_rename h hb hbv
      cases bv with
      | struct actualType fields =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at hbv'
        obtain ⟨fs', hfs, rfl⟩ := hbv'
        simp only [loadLoc, hload']
        simp only [bind, Except.bind] at hv ⊢
        split at hv
        · cases hv
        · rename_i hcompat
          rw [ite_eq_right hcompat]
          have hrel := StructFields.lookup_rename hfs f
          cases hlk : StructFields.lookup fields f with
          | none => rw [hlk] at hv; cases hv
          | some w =>
            rw [hlk] at hv hrel
            simp only [pure, Except.pure, Except.ok.injEq] at hv
            subst hv
            cases hlk' : StructFields.lookup fs'.toArray f with
            | none => rw [hlk'] at hrel; exact hrel.elim
            | some w' =>
              rw [hlk'] at hrel
              exact ⟨w', hrel, rfl⟩
      | _ => cases hv
  | .index b i, l', v, hl, hv => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [loadLoc] at hv
    cases hbv : loadLoc ctx s b with
    | error e => rw [hbv] at hv; cases hv
    | ok bv =>
      rw [hbv] at hv
      obtain ⟨bv', hbv', hload'⟩ := loadLoc_rename h hb hbv
      cases bv with
      | array values =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at hbv'
        obtain ⟨vs', hvs, rfl⟩ := hbv'
        simp only [loadLoc, hload']
        simp only [bind, Except.bind] at hv ⊢
        obtain ⟨hneg, hget⟩ := arrayGet_ok_iff.mp hv
        obtain ⟨w', hw', hren⟩ := renameList_getElem? hvs i.toNat v (by simpa using hget)
        exact ⟨w', hren, arrayGet_ok_iff.mpr ⟨hneg, by simpa using hw'⟩⟩
      | _ => cases hv

/-- The emitting read: the value renamed, and the access recorded at the renamed location. -/
theorem Mem.load_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    {v : GoValue} {tr : AccessTrace} (hl : Loc.rename π l = some l')
    (hv : Mem.load ctx s l = .ok (v, tr)) :
    ∃ v' tr', GoValue.rename π v = some v' ∧ Mem.load ctx s' l' = .ok (v', tr') := by
  unfold Mem.load at hv ⊢
  cases hld : loadLoc ctx s l with
  | error e => rw [hld] at hv; cases hv
  | ok w =>
    rw [hld] at hv
    cases hv
    obtain ⟨w', hw, hld'⟩ := loadLoc_rename h hl hld
    exact ⟨w', _, hw, by rw [hld']; rfl⟩

end GoLean.GoCore.Machine
