import GoLean.GoCore.RenameAssert

/-!
# Renaming addresses: map lookup

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). The `mapGet` strict operator commutes with an
injective renaming, both clauses. A map is searched by a linear scan of its entries in cell
order, comparing keys with Go's `==` (`valueEq_sim`); the hashability precheck walks the key's
constructors and dynamic types. No hash and no order on addresses is involved: a pointer key is
found by equality.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Hashability of a key -/

mutual

theorem valueHashability_rename {π : Renaming} :
    ∀ (v : GoValue) {v' : GoValue}, GoValue.rename π v = some v' →
      valueHashability ctx v' = valueHashability ctx v
  | .interface d inner, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨inner', hin, rfl⟩ := h
    simp only [valueHashability, valueHashability_rename inner hin]
  | .struct t fields, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨fs', hfs, rfl⟩ := h
    simp only [valueHashability, valueHashabilityFields_rename fields.toList hfs]
  | .array values, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨vs', hvs, rfl⟩ := h
    simp only [valueHashability, valueHashabilityList_rename values.toList hvs]
  | .unit, _, h | .bool _, _, h | .int _ _, _, h | .float _ _, _, h | .string _, _, h
  | .nil, _, h | .syncData _, _, h => by
    simp only [GoValue.rename, Option.some.injEq] at h
    subst h; rfl
  | .addr l, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨l', -, rfl⟩ := h; rfl
  | .slice s, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h; rfl
  | .map m, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h; rfl
  | .chan c, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h; rfl
  | .funcVal fid captured, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, rfl⟩ := h; rfl

theorem valueHashabilityList_rename {π : Renaming} :
    ∀ (vs : List GoValue) {vs' : List GoValue}, renameList π vs = some vs' →
      valueHashabilityList ctx vs' = valueHashabilityList ctx vs
  | [], _, h => by cases renameList_nil_inv h; rfl
  | v :: vs, _, h => by
    obtain ⟨v', vs₂, rfl, hv, hvs⟩ := renameList_cons_inv h
    simp only [valueHashabilityList, valueHashability_rename v hv,
      valueHashabilityList_rename vs hvs]

theorem valueHashabilityFields_rename {π : Renaming} :
    ∀ (fs : List (String × GoValue)) {fs' : List (String × GoValue)},
      renameFields π fs = some fs' →
      valueHashabilityFields ctx fs' = valueHashabilityFields ctx fs
  | [], _, h => by cases renameFields_nil_inv h; rfl
  | (n, v) :: fs, _, h => by
    obtain ⟨v', fs₂, rfl, hv, hfs⟩ := renameFields_cons_inv h
    simp only [valueHashabilityFields, valueHashability_rename v hv,
      valueHashabilityFields_rename fs hfs]

end

/-- The hashability precheck is the same computation on a renamed key. -/
theorem checkKeyHashable_rename {π : Renaming} {key key' : GoValue}
    (hk : GoValue.rename π key = some key') (isInsert nonEmpty : Bool) :
    checkKeyHashable ctx key' isInsert nonEmpty = checkKeyHashable ctx key isInsert nonEmpty := by
  unfold checkKeyHashable
  rw [valueHashability_rename key hk]

/-! ## The entry scan -/

/-- Related loops, both clauses, when the bodies agree on successes and on panics. -/
theorem forIn_list_simB {α α' β β' : Type} {Q : α → α' → Prop} {R : β → β' → Prop}
    {f : α → β → Except Stop (ForInStep β)} {f' : α' → β' → Except Stop (ForInStep β')}
    (hstep : ∀ a a' b b', Q a a' → R b b' → Sim (Rename.StepRel R) (f a b) (f' a' b')) :
    ∀ {l : List α} {l' : List α'}, Rename.Forall2 Q l l' → ∀ {b : β} {b' : β'}, R b b' →
      Sim R (forIn l b f) (forIn l' b' f')
  | [], _, .nil, b, b', hb => by
    simp only [List.forIn_nil]
    exact Sim.pure hb
  | a :: as, a' :: as', .cons hq hrest, b, b', hb => by
    rw [List.forIn_cons, List.forIn_cons]
    refine Sim.bind (hstep a a' b b' hq hb) fun r r' hr _ => ?_
    cases r with
    | done x =>
      cases r' with
      | done x' => exact Sim.pure hr
      | yield x' => exact hr.elim
    | yield x =>
      cases r' with
      | done x' => exact hr.elim
      | yield x' => exact forIn_list_simB hstep hrest hr

/-- A map's entries and their images: the same stamp, the key and the value renamed. -/
def EntryRel (π : Renaming) (e e' : Nat × GoValue × GoValue) : Prop :=
  e'.1 = e.1 ∧ GoValue.rename π e.2.1 = some e'.2.1 ∧ GoValue.rename π e.2.2 = some e'.2.2

theorem renameEntries_forall2 {π : Renaming} :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      Rename.Forall2 (EntryRel π) es es'
  | [], _, h => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    exact .nil
  | (i, k, v) :: es, es', h => by
    simp only [renameEntries] at h
    cases hk : GoValue.rename π k with
    | none => rw [hk] at h; cases h
    | some k' =>
      cases hv : GoValue.rename π v with
      | none => rw [hk, hv] at h; cases h
      | some v' =>
        cases hes : renameEntries π es with
        | none => rw [hk, hv, hes] at h; cases h
        | some ws =>
          rw [hk, hv, hes] at h
          cases h
          exact .cons ⟨rfl, hk, hv⟩ (renameEntries_forall2 hes)

theorem Rename.Forall2.getElem? {α α' : Type} {Q : α → α' → Prop} :
    ∀ {l : List α} {l' : List α'}, Rename.Forall2 Q l l' → ∀ (i : Nat) (a : α),
      l[i]? = some a → ∃ a', l'[i]? = some a' ∧ Q a a'
  | [], _, .nil, i, a, h => by simp at h
  | x :: xs, x' :: xs', .cons hq hrest, i, a, h => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨x', rfl, hq⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact Rename.Forall2.getElem? hrest j a h

/-- **The entry scan commutes with an injective renaming**: the same index, or the same
absence; the same hash panic. -/
theorem mapEntryIndex?_sim {π : Renaming} (hπ : π.Injective) (keyTy : Ty)
    {entries entries' : Array (Nat × GoValue × GoValue)} {key key' : GoValue}
    (hes : renameEntries π entries.toList = some entries'.toList)
    (hk : GoValue.rename π key = some key') (isInsert : Bool) :
    Sim Eq (mapEntryIndex? ctx keyTy entries key isInsert)
      (mapEntryIndex? ctx keyTy entries' key' isInsert) := by
  have hsize : entries'.size = entries.size := by simpa using renameEntries_length hes
  have hempty : entries'.isEmpty = entries.isEmpty := by simp [Array.isEmpty, hsize]
  unfold mapEntryIndex?
  rw [checkKeyHashable_rename hk, hempty]
  refine Sim.bindSame fun _ _ => ?_
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  refine Sim.bind (forIn_list_simB (Q := EntryRel π) (R := Eq) ?_ (renameEntries_forall2 hes)
    rfl) fun r r' hr _ => ?_
  · intro a a' b b' hq hb
    subst hb
    obtain ⟨i, k, v⟩ := a
    obtain ⟨i', k', v'⟩ := a'
    obtain ⟨-, hkk, -⟩ := hq
    refine Sim.bind (valueEq_sim hπ k hkk hk) fun c c' hc _ => ?_
    subst hc
    split <;> exact Sim.pure rfl
  · subst hr
    exact Sim.rflEq

/-! ## The operator -/

theorem valueAsMap_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (fun m m' => renameOptLoc π m.base = some m'.base) (valueAsMap v) (valueAsMap v') := by
  cases v with
  | map m =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    exact Sim.pure hb
  | _ => exact Sim.of_stuck

theorem applyStrictOp_sim_mapGet {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {keyTy valueTy : Ty}
    {b b' i i' : GoValue} (hb : GoValue.rename π b = some b')
    (hi : GoValue.rename π i = some i') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.mapGet keyTy valueTy) [b, i])
      (applyStrictOp ctx s' leafOf' (.mapGet keyTy valueTy) [b', i']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
  refine Sim.bind (normalizeValueForTy_sim keyTy hi) fun key key' hkey _ => ?_
  obtain ⟨mb⟩ := m
  obtain ⟨mb'⟩ := m'
  dsimp only at hm ⊢
  cases mb with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hm
    subst hm
    dsimp only
    rw [checkKeyHashable_rename hkey]
    exact Sim.bindSame fun _ _ => Sim.bindSame fun d hd =>
      Sim.pure ⟨defaultValue_rename π hd, rfl, rfl⟩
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
    | none =>
      exact Sim.bindSame fun d hd => Sim.pure ⟨defaultValue_rename π hd, rfl, rfl⟩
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
        exact Sim.pure ⟨hval, rfl, rfl⟩

end GoLean.GoCore.Machine
