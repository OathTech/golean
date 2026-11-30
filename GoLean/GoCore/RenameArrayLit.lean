import GoLean.GoCore.RenameMap

/-!
# Renaming addresses: array literals

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `buildArrayValue` — an array of defaults with the
literal's keyed elements normalized into place — and the `arrayLit` strict operator commute with
the renaming, both clauses.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

theorem ArrRel.setIfInBounds {π : Renaming} {vs vs' : Array GoValue} (h : ArrRel π vs vs')
    (k : Nat) {x x' : GoValue} (hx : GoValue.rename π x = some x') :
    ArrRel π (vs.setIfInBounds k x) (vs'.setIfInBounds k x') := by
  unfold ArrRel
  simp only [Array.toList_setIfInBounds]
  exact renameList_set hx h k

/-- **The array-literal builder commutes with the renaming.** -/
theorem buildArrayValue_sim {π : Renaming} (n : Nat) (elem : Ty)
    {args args' : Array (Int × GoValue)}
    (hargs : Rename.Forall2 (fun p p' => p'.1 = p.1 ∧ GoValue.rename π p.2 = some p'.2)
      args.toList args'.toList) :
    Sim (fun w w' => GoValue.rename π w = some w') (buildArrayValue ctx n elem args)
      (buildArrayValue ctx n elem args') := by
  unfold buildArrayValue
  dsimp only
  refine Sim.bind (R := ArrRel π) ?_ fun vs vs' hvs _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine forIn_list_simB (Q := Eq) (R := ArrRel π) ?_ (Rename.Forall2.refl _)
      (show ArrRel π #[] #[] from rfl)
    intro a a' b b' _ hb
    exact Sim.bindSame fun d hd => Sim.pure (hb.push (defaultValue_rename π hd))
  · rw [← Array.forIn_toList, ← Array.forIn_toList]
    refine Sim.bind (R := fun st st' => ArrRel π st.1 st'.1 ∧ st'.2 = st.2)
      (forIn_list_simB (Q := fun p p' => p'.1 = p.1 ∧ GoValue.rename π p.2 = some p'.2) ?_
        hargs ⟨hvs, rfl⟩) fun st st' hst _ => ?_
    · intro a a' b b' hq hb
      obtain ⟨key, value⟩ := a
      obtain ⟨key', value'⟩ := a'
      obtain ⟨hkey, hvalue⟩ := hq
      dsimp only at hkey hvalue
      subst hkey
      obtain ⟨ws, seen⟩ := b
      obtain ⟨ws', seen'⟩ := b'
      obtain ⟨hws, hseen⟩ := hb
      dsimp only at hws hseen
      subst hseen
      dsimp only
      by_cases hc : seen'.contains key' = true
      · simp only [hc, ↓reduceIte]
        exact Sim.of_stuck
      · simp only [hc]
        by_cases hneg : key' < 0
        · simp only [hneg, ↓reduceIte]
          exact Sim.of_stuck
        · simp only [hneg, ↓reduceIte]
          cases hget : ws[key'.toNat]? with
          | none => exact Sim.of_stuck
          | some x =>
            obtain ⟨x', hget', -⟩ := renameList_getElem? hws key'.toNat x (by simpa using hget)
            have : ws'[key'.toNat]? = some x' := by simpa using hget'
            rw [this]
            refine Sim.bind (normalizeValueForTy_sim elem hvalue) fun w w' hw _ => ?_
            exact Sim.pure ⟨hws.setIfInBounds _ hw, rfl⟩
    · have : renameList π st.1.toList = some st'.1.toList := hst.1
      exact Sim.pure (by simp only [GoValue.rename, this, Option.map_some, Array.toArray_toList])

theorem zip_forall2_rename {π : Renaming} :
    ∀ (keys : List Int) {vs vs' : List GoValue}, renameList π vs = some vs' →
      Rename.Forall2 (fun p p' => p'.1 = p.1 ∧ GoValue.rename π p.2 = some p'.2)
        (keys.zip vs) (keys.zip vs')
  | [], vs, vs', _ => by simp only [List.zip_nil_left]; exact .nil
  | k :: ks, [], vs', h => by
    cases renameList_nil_inv h
    simp only [List.zip_nil_right]
    exact .nil
  | k :: ks, v :: vs, vs', h => by
    obtain ⟨v', vs₂, rfl, hv, hvs⟩ := renameList_cons_inv h
    simp only [List.zip_cons_cons]
    exact .cons ⟨rfl, hv⟩ (zip_forall2_rename ks hvs)

theorem applyStrictOp_sim_arrayLit {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {n : Nat} {elem : Ty} {keys : List Int} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.arrayLit n elem keys) vs)
      (applyStrictOp ctx s' leafOf' (.arrayLit n elem keys) vs') := by
  simp only [applyStrictOp, renameList_length hvs]
  split
  · exact Sim.of_stuck
  · exact Sim.bind (buildArrayValue_sim n elem (by simpa using zip_forall2_rename keys hvs))
      fun w w' hw _ => Sim.pure ⟨hw, rfl, rfl⟩

end GoLean.GoCore.Machine
