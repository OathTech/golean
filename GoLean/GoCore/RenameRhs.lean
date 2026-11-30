import GoLean.GoCore.RenameTarget

/-!
# Renaming addresses: the comma-ok sources

[AGENT lane core/symbolic-targets-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `applyRhsOp` — the value source of an
assignment's right-hand side: the evaluated values themselves, a comma-ok map lookup, a comma-ok
type assertion — commutes with an injective renaming, both clauses, for every source
(`applyRhsOp_sim`, one statement over the operator). The values produced are the left values
renamed; the store is not touched.

The comma-ok type assertion never panics and never builds the assertion's panic text.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- The comma-ok map lookup: the value renamed, the verdict equal. -/
theorem mapLookupValue_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {m m' : MapValue} (hm : renameOptLoc π m.base = some m'.base)
    {key key' : GoValue} (hkey : GoValue.rename π key = some key') (keyTy valueTy : Ty) :
    Sim (fun r r' => GoValue.rename π r.1.1 = some r'.1.1 ∧ r'.1.2 = r.1.2)
      (mapLookupValue ctx s m key keyTy valueTy) (mapLookupValue ctx s' m' key' keyTy valueTy) := by
  obtain ⟨mb⟩ := m
  obtain ⟨mb'⟩ := m'
  dsimp only at hm
  unfold mapLookupValue
  cases mb with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hm
    subst hm
    dsimp only
    rw [checkKeyHashable_rename hkey]
    exact Sim.bindSame fun _ _ => Sim.bindSame fun d hd =>
      Sim.pure ⟨defaultValue_rename π hd, rfl⟩
  | some loc =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hm
    obtain ⟨loc', hloc, rfl⟩ := hm
    simp only [Mem.mapRead]
    refine Sim.bind (R := fun r r' => renameEntries π r.1.1.toList = some r'.1.1.toList)
      (Sim.bind (mapPayload?_sim h hloc) fun p p' hp _ => Sim.pure hp.1) fun r r' hr _ => ?_
    obtain ⟨⟨entries, n⟩, tr⟩ := r
    obtain ⟨⟨entries', n'⟩, tr'⟩ := r'
    dsimp only at hr ⊢
    refine Sim.bind (mapEntryIndex?_sim hπ keyTy hr hkey false) fun idx idx' hidx _ => ?_
    subst hidx
    cases idx with
    | none => exact Sim.bindSame fun d hd => Sim.pure ⟨defaultValue_rename π hd, rfl⟩
    | some k =>
      dsimp only
      cases hget : entries[k]? with
      | none => exact Sim.of_stuck
      | some e =>
        obtain ⟨e', hget', -, -, hval⟩ :=
          (renameEntries_forall2 hr).getElem? k e (by simpa using hget)
        have : entries'[k]? = some e' := by simpa using hget'
        rw [this]
        obtain ⟨ei, ek, ev⟩ := e
        obtain ⟨ei', ek', ev'⟩ := e'
        exact Sim.pure ⟨hval, rfl⟩

/-- **Every comma-ok source commutes with an injective renaming**: the produced values are the
left values renamed; a panic (an unhashable key) is the same panic. Exhaustive over `RhsOp`;
no source is excluded. -/
theorem applyRhsOp_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (op : RhsOp) :
    Sim (fun r r' => renameList π r.1 = some r'.1) (applyRhsOp ctx s op vs)
      (applyRhsOp ctx s' op vs') := by
  cases op with
  | vals =>
    simp only [applyRhsOp]
    exact Sim.pure hvs
  | mapLookup keyTy valueTy =>
    rcases vs with _ | ⟨b, _ | ⟨k, _ | ⟨x, rest⟩⟩⟩
    · simp only [applyRhsOp]; exact Sim.of_stuck
    · simp only [applyRhsOp]; exact Sim.of_stuck
    · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
      obtain ⟨k', r2, rfl, hk, h2⟩ := renameList_cons_inv h1
      cases renameList_nil_inv h2
      simp only [applyRhsOp]
      refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
      refine Sim.bind (normalizeValueForTy_sim keyTy hk) fun key key' hkey _ => ?_
      refine Sim.bind (mapLookupValue_sim hπ h hm hkey keyTy valueTy) fun r r' hr _ => ?_
      obtain ⟨hr1, hr2⟩ := hr
      refine Sim.pure ?_
      simp only [renameList, hr1, hr2, GoValue.rename]
    · simp only [applyRhsOp]; exact Sim.of_stuck
  | typeAssert targetTy =>
    rcases vs with _ | ⟨v, _ | ⟨x, rest⟩⟩
    · simp only [applyRhsOp]; exact Sim.of_stuck
    · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv h1
      simp only [applyRhsOp]
      refine Sim.bind (typeAssertValue_sim targetTy hv) fun r r' hr _ => ?_
      obtain ⟨hr1, hr2⟩ := hr
      refine Sim.pure ?_
      simp only [renameList, hr1, hr2, GoValue.rename]
    · simp only [applyRhsOp]; exact Sim.of_stuck

end GoLean.GoCore.Machine
