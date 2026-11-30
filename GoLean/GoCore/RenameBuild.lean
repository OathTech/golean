import GoLean.GoCore.RenameRun

/-!
# Renaming addresses: values that hold no address, and the backing builders

[AGENT lane design/symbolic-memory-1128], 2026-11-30. What the wide operators' value forms need
beside the memory primitives (`docs/2026-11-28_symbolic-memory-design.md`):

* a value in which no location occurs is its own image under every renaming
  (`GoValue.rename_of_locSup_zero`) — default values and `make`'s zeroed backing are such;
* two loops over related lists with related bodies end related (`forIn_list_rel`);
* the append backing (`buildAppendBackingValue`) commutes with the renaming.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Values without addresses -/

mutual

/-- A value in which no location occurs is renamed to itself, by any renaming. -/
theorem GoValue.rename_of_locSup_zero (π : Renaming) :
    ∀ (v : GoValue), GoValue.locSup v = 0 → GoValue.rename π v = some v
  | .unit, _ | .bool _, _ | .int _ _, _ | .float _ _, _ | .string _, _ | .nil, _
  | .syncData _, _ => by simp only [GoValue.rename]
  | .addr l, h => by simp [GoValue.locSup, Loc.locSup] at h
  | .interface d v, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, GoValue.rename_of_locSup_zero π v h, Option.map_some]
  | .struct t fields, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameFields_of_sup_zero π fields.toList h, Option.map_some,
      Array.toArray_toList]
  | .array values, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameList_of_sup_zero π values.toList h, Option.map_some,
      Array.toArray_toList]
  | .slice s, h => by
    simp only [GoValue.locSup] at h
    cases hb : s.base with
    | none => simp only [GoValue.rename, hb, renameOptLoc, Option.map_some]; rw [← hb]
    | some l => rw [hb] at h; simp [optLocSup, Loc.locSup] at h
  | .map m, h => by
    simp only [GoValue.locSup] at h
    cases hb : m.base with
    | none => simp only [GoValue.rename, hb, renameOptLoc, Option.map_some]; rw [← hb]
    | some l => rw [hb] at h; simp [optLocSup, Loc.locSup] at h
  | .chan c, h => by
    simp only [GoValue.locSup] at h
    cases hb : c.base with
    | none => simp only [GoValue.rename, hb, renameOptLoc, Option.map_some]; rw [← hb]
    | some l => rw [hb] at h; simp [optLocSup, Loc.locSup] at h
  | .funcVal fid captured, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameList_of_sup_zero π captured h, Option.map_some]

theorem renameList_of_sup_zero (π : Renaming) :
    ∀ (vs : List GoValue), goValueListSup vs = 0 → renameList π vs = some vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [goValueListSup] at h
    have h1 : GoValue.locSup v = 0 := by omega
    have h2 : goValueListSup vs = 0 := by omega
    simp only [renameList, GoValue.rename_of_locSup_zero π v h1, renameList_of_sup_zero π vs h2]

theorem renameFields_of_sup_zero (π : Renaming) :
    ∀ (fs : List (String × GoValue)), goValueFieldsSup fs = 0 → renameFields π fs = some fs
  | [], _ => rfl
  | (n, v) :: fs, h => by
    simp only [goValueFieldsSup] at h
    have h1 : GoValue.locSup v = 0 := by omega
    have h2 : goValueFieldsSup fs = 0 := by omega
    simp only [renameFields, GoValue.rename_of_locSup_zero π v h1,
      renameFields_of_sup_zero π fs h2]

end

/-- A default value is its own image. -/
theorem defaultValue_rename (π : Renaming) {ty : Ty} {v : GoValue}
    (h : defaultValue ctx ty = .ok v) : GoValue.rename π v = some v :=
  GoValue.rename_of_locSup_zero π v (defaultValue_locSup h)

/-- `make`'s zeroed backing is its own image. -/
theorem buildDefaultArrayValue_rename (π : Renaming) {len : Nat} {elem : Ty} {r : GoValue}
    (h : buildDefaultArrayValue ctx len elem = .ok r) : GoValue.rename π r = some r :=
  GoValue.rename_of_locSup_zero π r (buildDefaultArrayValue_locSup h)

/-! ## Related loops -/

/-- Two lists related position by position. -/
inductive Rename.Forall2 {α α' : Type} (Q : α → α' → Prop) : List α → List α' → Prop
  | nil : Rename.Forall2 Q [] []
  | cons {a : α} {b : α'} {l₁ : List α} {l₂ : List α'} :
      Q a b → Rename.Forall2 Q l₁ l₂ → Rename.Forall2 Q (a :: l₁) (b :: l₂)

theorem Rename.Forall2.append {α α' : Type} {Q : α → α' → Prop} :
    ∀ {l₁ : List α} {l₁' : List α'} {l₂ : List α} {l₂' : List α'},
      Rename.Forall2 Q l₁ l₁' → Rename.Forall2 Q l₂ l₂' → Rename.Forall2 Q (l₁ ++ l₂) (l₁' ++ l₂')
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hq h₁, h₂ => .cons hq (Rename.Forall2.append h₁ h₂)

/-- Two loop steps that both continue, or both stop, at related states. -/
def Rename.StepRel {β β' : Type} (R : β → β' → Prop) : ForInStep β → ForInStep β' → Prop
  | .yield b, .yield b' => R b b'
  | .done b, .done b' => R b b'
  | _, _ => False

/-- Two `for` loops over pointwise related lists, from related states, whose bodies keep the
relation: when the left loop finishes, the right one does, at a related state. -/
theorem forIn_list_rel {α α' β β' : Type} {Q : α → α' → Prop} {R : β → β' → Prop}
    {f : α → β → Except Stop (ForInStep β)} {f' : α' → β' → Except Stop (ForInStep β')}
    (hstep : ∀ a a' b b' r, Q a a' → R b b' → f a b = .ok r →
      ∃ r', f' a' b' = .ok r' ∧ Rename.StepRel R r r') :
    ∀ {l : List α} {l' : List α'}, Rename.Forall2 Q l l' → ∀ {b : β} {b' : β'} {bf : β},
      R b b' → forIn l b f = .ok bf → ∃ bf', forIn l' b' f' = .ok bf' ∧ R bf bf'
  | [], _, .nil, b, b', bf, hb, hrun => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨b', rfl, hb⟩
  | a :: as, a' :: as', .cons hq hrest, b, b', bf, hb, hrun => by
    rw [List.forIn_cons] at hrun ⊢
    rw [bind_eq_ok] at hrun
    obtain ⟨r, hr, hk⟩ := hrun
    obtain ⟨r', hr', hrel⟩ := hstep a a' b b' r hq hb hr
    rw [hr']
    cases r with
    | done x =>
      cases r' with
      | done x' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hk
        subst hk
        exact ⟨x', rfl, hrel⟩
      | yield x' => exact hrel.elim
    | yield x =>
      cases r' with
      | done x' => exact hrel.elim
      | yield x' => exact forIn_list_rel hstep hrest hrel hk

theorem renameList_forall2 {π : Renaming} :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      Rename.Forall2 (fun v v' => GoValue.rename π v = some v') vs vs'
  | [], _, h => by
    simp only [renameList, Option.some.injEq] at h
    subst h
    exact .nil
  | v :: vs, vs', h => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameList π vs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        exact .cons h1 (renameList_forall2 h2)

theorem Rename.Forall2.refl {α : Type} : ∀ (l : List α), Rename.Forall2 (· = ·) l l
  | [] => .nil
  | _ :: as => .cons rfl (Rename.Forall2.refl as)

/-- Two arrays, the second the first renamed element by element. -/
def ArrRel (π : Renaming) (vs vs' : Array GoValue) : Prop :=
  renameList π vs.toList = some vs'.toList

theorem ArrRel.push {π : Renaming} {vs vs' : Array GoValue} (h : ArrRel π vs vs')
    {x x' : GoValue} (hx : GoValue.rename π x = some x') : ArrRel π (vs.push x) (vs'.push x') := by
  unfold ArrRel
  simpa only [Array.toList_push] using renameList_concat h hx

theorem ArrRel.size {π : Renaming} {vs vs' : Array GoValue} (h : ArrRel π vs vs') :
    vs'.size = vs.size := by
  simpa using renameList_length h

/-- **The append backing commutes with the renaming**: built from renamed old and appended
elements at the same capacity, it is the left backing renamed. -/
theorem buildAppendBackingValue_rename {π : Renaming} {elem : Ty}
    {oldValues oldValues' elemValues elemValues' : Array GoValue} {newCap : Nat} {r : GoValue}
    (hold : ArrRel π oldValues oldValues') (helems : ArrRel π elemValues elemValues')
    (h : buildAppendBackingValue ctx elem oldValues elemValues newCap = .ok r) :
    ∃ r', GoValue.rename π r = some r'
      ∧ buildAppendBackingValue ctx elem oldValues' elemValues' newCap = .ok r' := by
  unfold buildAppendBackingValue at h ⊢
  simp only [bind_eq_ok] at h
  obtain ⟨vs₁, hloop, h⟩ := h
  rw [← Array.forIn_toList] at hloop
  have hall : Rename.Forall2 (fun v v' => GoValue.rename π v = some v')
      (oldValues ++ elemValues).toList (oldValues' ++ elemValues').toList := by
    simp only [Array.toList_append]
    exact Rename.Forall2.append (renameList_forall2 hold) (renameList_forall2 helems)
  obtain ⟨vs₁', hloop', hrel₁⟩ := forIn_list_rel (R := ArrRel π)
    (f' := fun value (acc : Array GoValue) => do
      let v ← normalizeValueForTy ctx elem value
      pure (ForInStep.yield (acc.push v)))
    (fun a a' b b' rr hq hb hr => by
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      obtain ⟨w', hw', hn'⟩ := normalizeValueForTy_renameComm π elem a a' w hq hw
      exact ⟨.yield (b'.push w'), by simp only [hn', bind, Except.bind]; rfl, hb.push hw'⟩)
    hall (b := #[]) (b' := #[]) rfl hloop
  have hsz := hrel₁.size
  split at h
  · simp [Bind.bind, Except.bind] at h
  · rename_i hfit
    simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at h
    obtain ⟨vs₂, hloop₂, rfl⟩ := h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop₂
    obtain ⟨vs₂', hloop₂', hrel₂⟩ := forIn_list_rel (R := ArrRel π)
      (f' := fun (_ : Nat) (acc : Array GoValue) => do
        let v ← defaultValue ctx elem
        pure (ForInStep.yield (acc.push v)))
      (fun a a' b b' rr _ hb hr => by
        simp only [bind_eq_ok, Except.ok.injEq] at hr
        obtain ⟨d, hd, rfl⟩ := hr
        exact ⟨.yield (b'.push d), by simp only [hd, bind, Except.bind]; rfl,
          hb.push (defaultValue_rename π hd)⟩)
      (Rename.Forall2.refl _) hrel₁ hloop₂
    refine ⟨.array vs₂', ?_, bind_eq_ok.mpr ⟨vs₁', ?_, ?_⟩⟩
    · have : renameList π vs₂.toList = some vs₂'.toList := hrel₂
      simp only [GoValue.rename, this, Option.map_some, Array.toArray_toList]
    · rw [← Array.forIn_toList]
      exact hloop'
    · dsimp only
      rw [hsz, ite_eq_right hfit]
      refine bind_eq_ok.mpr ⟨vs₂', ?_, rfl⟩
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact hloop₂'

end GoLean.GoCore.Machine
