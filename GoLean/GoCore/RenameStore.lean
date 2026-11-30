import GoLean.GoCore.RenameNorm

/-!
# Renaming addresses: writes and allocation

[AGENT lane design/symbolic-memory-1128], 2026-11-28. The write side of the memory primitives
(`docs/2026-11-28_symbolic-memory-design.md`): the in-place leaf write `writeAt`, `storeLoc`,
`Mem.store`, and the allocating `Store.alloc`. One direction, as in `RenameMem.lean`.

A store allocates nothing: the renaming is the SAME before and after and the related stores stay
related. An allocation extends the renaming by the two fresh addresses. That a store leaves
every other root cell as it was — so a dead cell stays dead — is NOT restated here: it is the
existing per-side frame law (`storeLoc_frame`, `WideValueFacts.lean`).
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Lists and fields under a point update -/

theorem renameList_set {π : Renaming} {x x' : GoValue} (hx : GoValue.rename π x = some x') :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      ∀ k, renameList π (vs.set k x) = some (vs'.set k x')
  | [], _, h, k => by
    simp only [renameList, Option.some.injEq] at h
    subst h
    simp [renameList]
  | v :: vs, vs', h, k => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameList π vs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        cases k with
        | zero => simp only [List.set_cons_zero, renameList, hx, h2]
        | succ j => simp only [List.set_cons_succ, renameList, h1, renameList_set hx h2 j]

theorem renameFields_set {π : Renaming} {n : String} {x x' : GoValue}
    (hx : GoValue.rename π x = some x') :
    ∀ {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' →
      ∀ k, renameFields π (fs.set k (n, x)) = some (fs'.set k (n, x'))
  | [], _, h, k => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    simp [renameFields]
  | (m, v) :: fs, fs', h, k => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        cases k with
        | zero => simp only [List.set_cons_zero, renameFields, hx, h2]
        | succ j => simp only [List.set_cons_succ, renameFields, h1, renameFields_set hx h2 j]

/-- The renaming keeps a field list's names, position by position, and renames each value. -/
theorem renameFields_getElem? {π : Renaming} :
    ∀ {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' →
      ∀ (k : Nat), (fs'[k]?).map Prod.fst = (fs[k]?).map Prod.fst
        ∧ ∀ n v, fs[k]? = some (n, v) →
            ∃ v', fs'[k]? = some (n, v') ∧ GoValue.rename π v = some v'
  | [], _, h, k => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    simp
  | (m, w) :: fs, fs', h, k => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π w with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        cases k with
        | zero =>
          refine ⟨rfl, fun n v hk => ?_⟩
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact ⟨w', rfl, h1⟩
        | succ j =>
          simpa only [List.getElem?_cons_succ] using renameFields_getElem? h2 j

/-- The field search reads names only. -/
theorem fieldIdxFrom_names {a b : Array (String × GoValue)} (f : String)
    (h : ∀ k : Nat, (b[k]?).map Prod.fst = (a[k]?).map Prod.fst) :
    ∀ (fuel i : Nat), fieldIdxFrom b f fuel i = fieldIdxFrom a f fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [fieldIdxFrom]
    have hi := h i
    cases ha : a[i]? with
    | none =>
      rw [ha] at hi
      cases hb : b[i]? with
      | none => rfl
      | some p => rw [hb] at hi; cases hi
    | some p =>
      rw [ha] at hi
      cases hb : b[i]? with
      | none => rw [hb] at hi; cases hi
      | some q =>
        rw [hb] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        obtain ⟨n, x⟩ := p
        obtain ⟨m, y⟩ := q
        simp only at hi
        subst hi
        simp only [fieldIdxFrom_names f h fuel (i + 1)]

theorem fieldIdx?_rename {π : Renaming} {fields : Array (String × GoValue)}
    {fs' : List (String × GoValue)} (h : renameFields π fields.toList = some fs') (f : String) :
    fieldIdx? fs'.toArray f = fieldIdx? fields f := by
  have hlen : fs'.toArray.size = fields.size := by simpa using renameFields_length h
  unfold fieldIdx?
  rw [hlen]
  refine fieldIdxFrom_names f (fun k => ?_) _ _
  have := (renameFields_getElem? h k).1
  simpa using this

/-! ## The in-place leaf write -/

/-- **The leaf write commutes with the renaming**: writing a renamed value at the same path
into the renamed root gives the left result renamed. The path, the declared type and the
descent bound hold no address. -/
theorem writeAt_rename {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    ∀ (path : List PathStep) (b : Nat) (ty : Ty) (root root' out : GoValue),
      GoValue.rename π root = some root' → writeAt ctx b ty root path v = .ok out →
      ∃ out', GoValue.rename π out = some out' ∧ writeAt ctx b ty root' path v' = .ok out'
  | [], b, ty, root, root', out, hr, hw => by
    simp only [writeAt] at hw ⊢
    exact RenameComm.bind
      (normalizeValueForTyTy_renameComm (normalizeValueForTyAt_renameComm π ctx.types b) ty)
      (boxesGuard_renameComm π) v v' out hv hw
  | .field typeId fieldName :: rest, b, ty, root, root', out, hr, hw => by
    cases root with
    | struct actual fields =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hr
      obtain ⟨fs', hfs, rfl⟩ := hr
      simp only [writeAt, fieldIdx?_rename hfs] at hw ⊢
      by_cases hc : (actual != typeId && !structTagCompatible ctx actual typeId) = true
      · simp [hc, stuck_def, bind, Except.bind] at hw
      · rw [ite_eq_right hc] at hw ⊢
        cases hk : fieldIdx? fields fieldName with
        | none => simp [hk, stuck_def] at hw
        | some k =>
          simp only [hk] at hw ⊢
          have hklt := fieldIdx?_lt hk
          cases hsd : Ty.stepDown ctx.types b ty (PathStep.field typeId fieldName) with
          | error e => simp [hsd, bind, Except.bind] at hw
          | ok x =>
            simp only [hsd, bind, Except.bind] at hw ⊢
            split at hw
            · cases hw
            · rename_i fields'' hm
              simp only [pure, Except.pure, Except.ok.injEq] at hw
              subst hw
              obtain ⟨p, hp, rfl⟩ := (Array.modifyM_ok_iff fields k hklt _ _).mp hm
              cases hwr : writeAt ctx x.snd x.fst fields[k].snd rest v with
              | error e => rw [hwr] at hp; cases hp
              | ok o =>
                rw [hwr] at hp
                simp only [pure, Except.pure, Except.ok.injEq] at hp
                subst hp
                have hget : fields.toList[k]? = some (fields[k].fst, fields[k].snd) := by
                  simp [hklt]
                obtain ⟨w', hw', hren⟩ := (renameFields_getElem? hfs k).2 _ _ hget
                obtain ⟨o', ho, hwr'⟩ := writeAt_rename hv rest x.snd x.fst _ w' o hren hwr
                have hklt' : k < fs'.toArray.size := by
                  simpa [renameFields_length hfs] using hklt
                have hget' : fs'.toArray[k] = (fields[k].fst, w') := by
                  have := hw'
                  simp only [List.getElem?_eq_some_iff] at this
                  obtain ⟨_, h2⟩ := this
                  simpa using h2
                refine ⟨.struct actual (fs'.toArray.set k (fields[k].fst, o') hklt'), ?_, ?_⟩
                · simp [GoValue.rename, Array.toList_set, renameFields_set ho hfs k]
                · unfold Array.modifyM
                  rw [dite_eq_left hklt']
                  simp only [bind, Except.bind, hget', hwr']
                  rfl
    | _ => cases rest <;> simp [writeAt, stuck_def] at hw
  | .index index :: rest, b, ty, root, root', out, hr, hw => by
    cases root with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hr
      obtain ⟨vs', hvs, rfl⟩ := hr
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      simp only [writeAt, bind, Except.bind] at hw ⊢
      have hidx : arrayIndexNatFormed vs'.toArray index = arrayIndexNatFormed values index := by
        simp only [arrayIndexNatFormed, hlen]
      rw [hidx]
      cases hk : arrayIndexNatFormed values index with
      | error e => rw [hk] at hw; cases hw
      | ok k =>
        rw [hk] at hw
        simp only at hw ⊢
        have hklt : k < values.size := by
          unfold arrayIndexNatFormed at hk
          split at hk
          · rename_i hin
            simp only [pure, Except.pure, Except.ok.injEq] at hk
            subst hk
            exact hin.2
          · cases hk
        cases hsd : Ty.stepDown ctx.types b ty (PathStep.index index) with
        | error e => rw [hsd] at hw; cases hw
        | ok x =>
          rw [hsd] at hw
          simp only at hw ⊢
          split at hw
          · cases hw
          · rename_i values'' hm
            simp only [pure, Except.pure, Except.ok.injEq] at hw
            subst hw
            obtain ⟨o, hwr, rfl⟩ := (Array.modifyM_ok_iff values k hklt _ _).mp hm
            have hget : values.toList[k]? = some values[k] := by simp [hklt]
            obtain ⟨w', hw', hren⟩ := renameList_getElem? hvs k _ hget
            obtain ⟨o', ho, hwr'⟩ := writeAt_rename hv rest x.snd x.fst _ w' o hren hwr
            have hklt' : k < vs'.toArray.size := by rw [hlen]; exact hklt
            have hget' : vs'.toArray[k] = w' := by
              have := hw'
              simp only [List.getElem?_eq_some_iff] at this
              obtain ⟨_, h2⟩ := this
              simpa using h2
            refine ⟨.array (vs'.toArray.set k o' hklt'), ?_, ?_⟩
            · simp [GoValue.rename, Array.toList_set, renameList_set ho hvs k]
            · unfold Array.modifyM
              rw [dite_eq_left hklt']
              simp only [bind, Except.bind, hget', hwr']
              rfl
    | _ => cases rest <;> simp [writeAt, stuck_def] at hw

/-! ## Stores -/

/-- A renamed location has the renamed root and the same path. -/
theorem Loc.rootPath_rename {π : Renaming} :
    ∀ {l l' : Loc}, Loc.rename π l = some l' →
      π (Loc.rootPath l).1 = some (Loc.rootPath l').1 ∧ (Loc.rootPath l').2 = (Loc.rootPath l).2
  | .base a, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    exact ⟨ha, rfl⟩
  | .field b t f, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Loc.rootPath_rename hb
    exact ⟨h1, by simp only [Loc.rootPath, h2]⟩
  | .index b i, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Loc.rootPath_rename hb
    exact ⟨h1, by simp only [Loc.rootPath, h2]⟩

/-- What a successful `storeLoc` did: the root cell was a value cell, the leaf write
succeeded on its value, and the store is the old one with that cell replaced. -/
theorem storeLoc_ok_inv {s s₁ : Store} {l : Loc} {v : GoValue}
    (h : storeLoc ctx s l v = .ok s₁) :
    ∃ (hi : (Loc.rootPath l).1.id < s.heap.size) (ty : Ty) (root out : GoValue),
      s.heap[(Loc.rootPath l).1.id] = .value ty root
      ∧ writeAt ctx ctx.types.size ty root (Loc.rootPath l).2 v = .ok out
      ∧ s₁ = { heap := s.heap.set (Loc.rootPath l).1.id (.value ty out) hi } := by
  unfold storeLoc Store.updateCell at h
  simp only at h
  split at h
  · rename_i hi
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i cell' hf
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases hc : s.heap[(Loc.rootPath l).1.id] with
      | value ty root =>
        rw [hc] at hf
        simp only at hf
        cases hw : writeAt ctx ctx.types.size ty root (Loc.rootPath l).2 v with
        | error e => rw [hw] at hf; cases hf
        | ok out =>
          rw [hw] at hf
          cases hf
          exact ⟨hi, ty, root, out, hc, hw, rfl⟩
      | mapPayload es n => rw [hc] at hf; simp only at hf; split at hf <;> cases hf
      | chanPayload b c d => rw [hc] at hf; simp only at hf; split at hf <;> cases hf
      | dead => rw [hc] at hf; simp only at hf; split at hf <;> cases hf
  · cases h

/-- The converse: those three facts make `storeLoc` succeed with that store. -/
theorem storeLoc_ok_of {s : Store} {l : Loc} {v : GoValue}
    (hi : (Loc.rootPath l).1.id < s.heap.size) {ty : Ty} {root out : GoValue}
    (hc : s.heap[(Loc.rootPath l).1.id] = .value ty root)
    (hw : writeAt ctx ctx.types.size ty root (Loc.rootPath l).2 v = .ok out) :
    storeLoc ctx s l v = .ok { heap := s.heap.set (Loc.rootPath l).1.id (.value ty out) hi } := by
  unfold storeLoc Store.updateCell
  rw [dite_eq_left hi]
  simp only [hc, hw, bind, Except.bind]
  rfl

/-- **A store commutes with the renaming.** In related stores, storing a value through a
location inside the renaming on the left, and the renamed value through the renamed location on
the right, both succeed when the left does, and the stores stay related under the SAME
renaming: a store allocates nothing. -/
theorem storeLoc_rename {π : Renaming} {s s' s₁ : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {l l' : Loc} {v v' : GoValue} (hl : Loc.rename π l = some l')
    (hv : GoValue.rename π v = some v') (hs : storeLoc ctx s l v = .ok s₁) :
    ∃ s₁', storeLoc ctx s' l' v' = .ok s₁' ∧ Store.Rel π s₁ s₁' := by
  obtain ⟨hi, ty, root, out, hc, hw, rfl⟩ := storeLoc_ok_inv hs
  obtain ⟨hroot, hpath⟩ := Loc.rootPath_rename hl
  obtain ⟨c, c', hcl, hcr, hcc⟩ := h _ _ hroot
  have hceq : c = .value ty root := by
    have := (Array.getElem?_eq_some_iff.mp hcl).2
    rw [← this]; exact hc
  subst hceq
  obtain ⟨root', hroot', rfl⟩ := HeapCell.rename_value hcc
  obtain ⟨hi', hc'⟩ := Array.getElem?_eq_some_iff.mp hcr
  obtain ⟨out', hout, hw'⟩ := writeAt_rename hv _ _ _ _ _ _ hroot' hw
  rw [← hpath] at hw'
  refine ⟨_, storeLoc_ok_of hi' hc' hw', ?_⟩
  intro x x' hx
  by_cases hxa : x = (Loc.rootPath l).1
  · subst hxa
    have hx' : x' = (Loc.rootPath l').1 := Option.some.inj (hx.symm.trans hroot)
    subst hx'
    exact ⟨.value ty out, .value ty out', by simp [hi], by simp [hi'],
      by simp only [HeapCell.rename, hout, Option.map_some]⟩
  · have hx'a : x' ≠ (Loc.rootPath l').1 := fun e => hxa (hπ _ _ _ hx (e ▸ hroot))
    obtain ⟨d, d', hd, hd', hdd⟩ := h x x' hx
    refine ⟨d, d', ?_, ?_, hdd⟩
    · have : (Loc.rootPath l).1.id ≠ x.id := fun e => hxa (by cases x; cases hr : (Loc.rootPath l).1; simp_all)
      rw [Array.getElem?_set, ite_eq_right this]
      exact hd
    · have : (Loc.rootPath l').1.id ≠ x'.id := fun e => hx'a (by cases x'; cases hr : (Loc.rootPath l').1; simp_all)
      rw [Array.getElem?_set, ite_eq_right this]
      exact hd'

/-- The emitting store: the stores stay related under the same renaming, and the right side
records its write at the renamed location. -/
theorem Mem.store_rename {π : Renaming} {s s' s₁ : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {l l' : Loc} {v v' : GoValue} {tr : AccessTrace}
    (hl : Loc.rename π l = some l') (hv : GoValue.rename π v = some v')
    (hs : Mem.store ctx s l v = .ok (s₁, tr)) :
    ∃ s₁', Mem.store ctx s' l' v' = .ok (s₁', [.access .write (.data l'.canon)])
      ∧ Store.Rel π s₁ s₁' ∧ tr = [.access .write (.data l.canon)] := by
  unfold Mem.store at hs ⊢
  cases hst : storeLoc ctx s l v with
  | error e => rw [hst] at hs; cases hs
  | ok s₂ =>
    rw [hst] at hs
    cases hs
    obtain ⟨s₁', hst', hrel⟩ := storeLoc_rename h hπ hl hv hst
    exact ⟨s₁', by rw [hst']; rfl, hrel, rfl⟩

/-- **An allocation commutes with the renaming and extends it.** Allocating a value on the
left and its image on the right, at the same declared type: the right side succeeds when the
left does, the two fresh locations — each its own store's next address — are related under the
renaming extended by that pair, the extension is still injective, and the stores are related
under it. -/
theorem Store.alloc_rename {π : Renaming} {s s' s₁ : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {v v' : GoValue} {ty : Ty} {l : Loc}
    (hv : GoValue.rename π v = some v') (ha : Store.alloc ctx s v ty = .ok (l, s₁)) :
    ∃ l' s₁', Store.alloc ctx s' v' ty = .ok (l', s₁')
      ∧ l = .base ⟨s.heap.size⟩ ∧ l' = .base ⟨s'.heap.size⟩
      ∧ π.le (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩)
      ∧ (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩).Injective
      ∧ Loc.rename (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) l = some l'
      ∧ Store.Rel (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) s₁ s₁' := by
  unfold Store.alloc at ha ⊢
  cases hn : normalizeValueForTy ctx ty v with
  | error e => rw [hn] at ha; cases ha
  | ok w =>
    rw [hn] at ha
    cases ha
    obtain ⟨w', hw, hn'⟩ := normalizeValueForTy_renameComm π ty v v' w hv hn
    have hc : HeapCell.rename π (.value ty w) = some (.value ty w') := by
      simp only [HeapCell.rename, hw, Option.map_some]
    obtain ⟨hle, hinj, hloc, hrel⟩ := h.allocCell hπ hc
    exact ⟨_, _, by rw [hn']; rfl, rfl, rfl, hle, hinj, hloc, hrel⟩

end GoLean.GoCore.Machine
