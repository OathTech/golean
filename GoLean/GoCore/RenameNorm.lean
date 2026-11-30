import GoLean.GoCore.RenameMem

/-!
# Renaming addresses: the normalizer

[AGENT lane design/symbolic-memory-1128], 2026-11-28. Every store and every allocation
normalizes its value at the cell's declared type (`normalizeValueForTy`). The normalizer looks
at a value's constructors, integer and float payloads, struct tags and sizes — never at an
address — so it commutes with the renaming: a value the normalizer accepts on the left is
accepted renamed on the right, and the result there is the left result renamed.

One direction, as in `RenameMem.lean`; the converse is this statement at the inverse renaming.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## What the renaming keeps of a value's head -/

theorem renameFields_length {π : Renaming} :
    ∀ {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' → fs'.length = fs.length
  | [], _, h => by
    simp only [renameFields, Option.some.injEq] at h
    subst h; rfl
  | (n, v) :: fs, fs', h => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [List.length_cons, renameFields_length h2]

/-- The head check of a box's payload does not see addresses. -/
theorem boxHeadTy_rename {π : Renaming} {w w' : GoValue} (h : GoValue.rename π w = some w')
    (ty : Ty) : boxHeadTy ty w' = boxHeadTy ty w := by
  cases w with
  | array values =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    have := renameList_length hvs
    cases ty <;> simp [boxHeadTy, this]
  | struct t fields =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨fs, -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | addr l =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨l', -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | interface d v =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨v', -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | slice s =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | map m =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | chan c =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | funcVal fid captured =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, rfl⟩ := h
    cases ty <;> simp [boxHeadTy]
  | _ =>
    simp only [GoValue.rename, Option.some.injEq] at h
    subst h
    rfl

theorem boxHeadAt_rename {π : Renaming} {w w' : GoValue} (h : GoValue.rename π w = some w')
    (types : TypeEnv) : ∀ (bound : Nat) (i : TypeIdx),
      boxHeadAt types bound i w' = boxHeadAt types bound i w
  | 0, _ => rfl
  | bound + 1, i => by
    simp only [boxHeadAt]
    split
    · -- a struct declaration: tag and field count
      cases w with
      | struct t fields =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨fs, hfs, rfl⟩ := h
        have := renameFields_length hfs
        simp [this]
      | array values =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨vs, -, rfl⟩ := h; rfl
      | addr l =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨l', -, rfl⟩ := h; rfl
      | interface d v =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨v', -, rfl⟩ := h; rfl
      | slice s =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨b, -, rfl⟩ := h; rfl
      | map m =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨b, -, rfl⟩ := h; rfl
      | chan c =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨b, -, rfl⟩ := h; rfl
      | funcVal fid captured =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at h
        obtain ⟨vs, -, rfl⟩ := h; rfl
      | _ =>
        simp only [GoValue.rename, Option.some.injEq] at h
        subst h
        rfl
    · exact boxHeadAt_rename h types bound _
    · exact boxHeadTy_rename h _
    · rfl
    · rfl
    · rfl

theorem boxHeadNormal_rename {π : Renaming} {w w' : GoValue}
    (h : GoValue.rename π w = some w') (types : TypeEnv) (dyn : Ty) :
    boxHeadNormal types dyn w' = boxHeadNormal types dyn w := by
  cases dyn with
  | interface _ => rfl
  | defined i =>
    simp only [boxHeadNormal, boxHeadAt_rename h]
    congr 2
    cases w with
    | string s =>
      simp only [GoValue.rename, Option.some.injEq] at h
      subst h; rfl
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨vs, -, rfl⟩ := h; rfl
    | struct t fields =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨fs, -, rfl⟩ := h; rfl
    | addr l =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨l', -, rfl⟩ := h; rfl
    | interface d v =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨v', -, rfl⟩ := h; rfl
    | slice s =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h; rfl
    | map m =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h; rfl
    | chan c =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h; rfl
    | funcVal fid captured =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at h
      obtain ⟨vs, -, rfl⟩ := h; rfl
    | _ =>
      simp only [GoValue.rename, Option.some.injEq] at h
      subst h
      rfl
  | _ => first | exact boxHeadTy_rename h _ | (simp only [boxHeadNormal]; exact boxHeadTy_rename h _)

mutual

/-- The box walk does not see addresses: it answers the same on a value and on its image. -/
theorem GoValue.boxesNormal_rename {π : Renaming} (types : TypeEnv) :
    ∀ {v v' : GoValue}, GoValue.rename π v = some v' →
      GoValue.boxesNormal types v' = GoValue.boxesNormal types v
  | .interface d w, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨w', hw, rfl⟩ := h
    simp only [GoValue.boxesNormal, boxHeadNormal_rename hw]
  | .struct t fields, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨fs, hfs, rfl⟩ := h
    simp only [GoValue.boxesNormal, boxesNormalFields_rename types hfs]
  | .array values, v', h => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp only [GoValue.boxesNormal, boxesNormalList_rename types hvs]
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

theorem boxesNormalList_rename {π : Renaming} (types : TypeEnv) :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      boxesNormalList types vs' = boxesNormalList types vs
  | [], _, h => by
    simp only [renameList, Option.some.injEq] at h
    subst h; rfl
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
        simp only [boxesNormalList, GoValue.boxesNormal_rename types h1,
          boxesNormalList_rename types h2]

theorem boxesNormalFields_rename {π : Renaming} (types : TypeEnv) :
    ∀ {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' →
      boxesNormalFields types fs' = boxesNormalFields types fs
  | [], _, h => by
    simp only [renameFields, Option.some.injEq] at h
    subst h; rfl
  | (n, v) :: fs, fs', h => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [boxesNormalFields, GoValue.boxesNormal_rename types h1,
          boxesNormalFields_rename types h2]

end

/-! ## The normalizer -/

/-- A value-to-value operation commutes with the renaming on its successes: what it returns on
a value, it returns renamed on the value renamed. -/
def RenameComm (π : Renaming) (f : GoValue → Except Stop GoValue) : Prop :=
  ∀ v v' w, GoValue.rename π v = some v' → f v = .ok w →
    ∃ w', GoValue.rename π w = some w' ∧ f v' = .ok w'

theorem boxesGuard_renameComm (π : Renaming) : RenameComm π (boxesGuard ctx) := by
  intro v v' w hv hw
  unfold boxesGuard at hw ⊢
  split at hw
  · rename_i hb
    cases hw
    exact ⟨v', hv, by rw [GoValue.boxesNormal_rename ctx.types hv, ite_eq_left hb]; rfl⟩
  · cases hw

theorem renameList_concat {π : Renaming} :
    ∀ {vs vs' : List GoValue} {x x' : GoValue}, renameList π vs = some vs' →
      GoValue.rename π x = some x' → renameList π (vs ++ [x]) = some (vs' ++ [x'])
  | [], _, x, x', h, hx => by
    simp only [renameList, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, renameList, hx]
  | v :: vs, vs', x, x', h, hx => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameList π vs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [List.cons_append, renameList, h1, renameList_concat h2 hx]

theorem renameFields_concat {π : Renaming} :
    ∀ {fs fs' : List (String × GoValue)} {n : String} {x x' : GoValue},
      renameFields π fs = some fs' → GoValue.rename π x = some x' →
      renameFields π (fs ++ [(n, x)]) = some (fs' ++ [(n, x')])
  | [], _, n, x, x', h, hx => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, renameFields, hx]
  | (m, v) :: fs, fs', n, x, x', h, hx => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some w' =>
      cases h2 : renameFields π fs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [List.cons_append, renameFields, h1, renameFields_concat h2 hx]

theorem normalizeListWithAux_rename {π : Renaming} {f : GoValue → Except Stop GoValue}
    (hf : RenameComm π f) :
    ∀ (vs vs' : List GoValue) (acc acc' out : Array GoValue),
      renameList π vs = some vs' → renameList π acc.toList = some acc'.toList →
      normalizeListWithAux f acc vs = .ok out →
      ∃ out', renameList π out.toList = some out'.toList
        ∧ normalizeListWithAux f acc' vs' = .ok out'
  | [], vs', acc, acc', out, h, hacc, hout => by
    simp only [renameList, Option.some.injEq] at h
    subst h
    simp only [normalizeListWithAux, pure, Except.pure, Except.ok.injEq] at hout
    subst hout
    exact ⟨acc', hacc, rfl⟩
  | v :: vs, vs', acc, acc', out, h, hacc, hout => by
    simp only [renameList] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some v' =>
      cases h2 : renameList π vs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [normalizeListWithAux, bind, Except.bind] at hout ⊢
        cases hfv : f v with
        | error e => rw [hfv] at hout; cases hout
        | ok head =>
          rw [hfv] at hout
          obtain ⟨head', hh, hfv'⟩ := hf v v' head h1 hfv
          rw [hfv']
          refine normalizeListWithAux_rename hf vs ws' (acc.push head) (acc'.push head') out h2 ?_
            hout
          simpa only [Array.toList_push] using renameList_concat hacc hh

theorem normalizeFieldsWithAux_rename {π : Renaming} {f : Ty → GoValue → Except Stop GoValue}
    (hf : ∀ t, RenameComm π (f t)) :
    ∀ (defs : List FieldDef) (vs vs' : List (String × GoValue))
      (acc acc' out : Array (String × GoValue)),
      renameFields π vs = some vs' → renameFields π acc.toList = some acc'.toList →
      normalizeFieldsWithAux f acc defs vs = .ok out →
      ∃ out', renameFields π out.toList = some out'.toList
        ∧ normalizeFieldsWithAux f acc' defs vs' = .ok out'
  | [], vs, vs', acc, acc', out, h, hacc, hout => by
    simp only [normalizeFieldsWithAux, pure, Except.pure, Except.ok.injEq] at hout
    subst hout
    exact ⟨acc', hacc, by simp only [normalizeFieldsWithAux]; rfl⟩
  | d :: defs, [], vs', acc, acc', out, h, hacc, hout => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    simp only [normalizeFieldsWithAux, pure, Except.pure, Except.ok.injEq] at hout
    subst hout
    exact ⟨acc', hacc, rfl⟩
  | d :: defs, (n, v) :: vs, vs', acc, acc', out, h, hacc, hout => by
    simp only [renameFields] at h
    cases h1 : GoValue.rename π v with
    | none => rw [h1] at h; cases h
    | some v' =>
      cases h2 : renameFields π vs with
      | none => rw [h1, h2] at h; cases h
      | some ws' =>
        rw [h1, h2] at h
        cases h
        simp only [normalizeFieldsWithAux, bind, Except.bind] at hout ⊢
        split at hout
        · cases hout
        · rename_i hname
          rw [ite_eq_right hname]
          cases hfv : f d.typ v with
          | error e => rw [hfv] at hout; cases hout
          | ok head =>
            rw [hfv] at hout
            obtain ⟨head', hh, hfv'⟩ := hf d.typ v v' head h1 hfv
            rw [hfv']
            refine normalizeFieldsWithAux_rename hf defs vs ws' (acc.push (d.name, head))
              (acc'.push (d.name, head')) out h2 ?_ hout
            simpa only [Array.toList_push] using renameFields_concat hacc hh

end GoLean.GoCore.Machine

namespace GoLean.GoCore.Machine
open GoLean

theorem normalizeStructValueWith_renameComm {π : Renaming}
    {f : Ty → GoValue → Except Stop GoValue} (hf : ∀ t, RenameComm π (f t)) (name : TypeId)
    (fields : Array FieldDef) : RenameComm π (normalizeStructValueWith f name fields) := by
  intro v v' w hv hw
  cases v with
  | struct actual fv =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs', hfs, rfl⟩ := hv
    have hlen := renameFields_length hfs
    have hS : fs'.toArray.size = fv.size := by simpa using hlen
    have hE : emptyStructAssignable actual name fields fs'.toArray
        = emptyStructAssignable actual name fields fv := by
      simp [emptyStructAssignable, Array.isEmpty, hS]
    unfold normalizeStructValueWith at hw ⊢
    simp only [hS, hE]
    simp only at hw
    by_cases h1 : (actual != name) = true
    · by_cases h2 : emptyStructAssignable actual name fields fv = true
      · simp only [h1, h2, ite_true, pure, Except.pure, Except.ok.injEq] at hw ⊢
        subst hw
        exact ⟨.struct name #[], rfl, rfl⟩
      · simp [h1, h2, stuck_def, bind, Except.bind] at hw
    · by_cases h3 : (fv.size != fields.size) = true
      · simp [h1, h3, stuck_def, bind, Except.bind] at hw
      · simp only [h1, h3] at hw ⊢
        cases hn : normalizeFieldsWith f fields.toList fv.toList with
        | error e => rw [hn] at hw; cases hw
        | ok out =>
          rw [hn] at hw
          cases hw
          obtain ⟨out', hren, hn'⟩ :=
            normalizeFieldsWithAux_rename hf fields.toList fv.toList fs' #[] #[] out hfs rfl hn
          refine ⟨.struct name out', ?_, ?_⟩
          · simp only [GoValue.rename, hren, Option.map_some, Array.toArray_toList]
          · show GoValue.struct name <$> normalizeFieldsWith f fields.toList fs' = _
            unfold normalizeFieldsWith
            rw [hn']
            rfl
  | _ => simp [normalizeStructValueWith, stuck_def] at hw

/-- **The type layer of the normalizer commutes with the renaming**, given that its handler for
named types does. -/
theorem normalizeValueForTyTy_renameComm {π : Renaming}
    {atDefined : TypeIdx → GoValue → Except Stop GoValue}
    (hat : ∀ i, RenameComm π (atDefined i)) :
    ∀ ty, RenameComm π (normalizeValueForTyTy atDefined ty) := by
  intro ty
  induction ty using Ty.arrayInduction with
  | array length elem ih =>
    intro v v' w hv hw
    cases v with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨vs', hvs, rfl⟩ := hv
      have hS : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      simp only [normalizeValueForTyTy, hS] at hw ⊢
      by_cases hl : (values.size != length) = true
      · simp [hl, stuck_def, bind, Except.bind] at hw
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hw ⊢
        cases hn : normalizeListWith (normalizeValueForTyTy atDefined elem) values.toList with
        | error e => rw [hn] at hw; cases hw
        | ok out =>
          rw [hn] at hw
          cases hw
          obtain ⟨out', hren, hn'⟩ :=
            normalizeListWithAux_rename ih values.toList vs' #[] #[] out hvs rfl hn
          refine ⟨.array out', ?_, ?_⟩
          · simp only [GoValue.rename, hren, Option.map_some, Array.toArray_toList]
          · unfold normalizeListWith
            rw [hn']
            rfl
    | _ => simp [normalizeValueForTyTy, stuck_def] at hw
  | leaf t hna =>
    intro v v' w hv hw
    cases t with
    | array n e => exact absurd rfl (hna n e)
    | defined i =>
      simp only [normalizeValueForTyTy] at hw ⊢
      exact hat i v v' w hv hw
    | _ =>
      cases v <;>
        simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at hv <;>
        (try obtain ⟨x', hx', rfl⟩ := hv) <;> (try subst hv) <;>
        simp only [normalizeValueForTyTy, stuck_def, unsupported_def, pure, Except.pure,
          Except.ok.injEq, reduceCtorEq] at hw ⊢ <;>
        (try (split at hw <;> simp_all)) <;>
        (try (subst hw; simp_all [GoValue.rename, renameOptLoc]))

end GoLean.GoCore.Machine

namespace GoLean.GoCore.Machine
open GoLean
variable {ctx : ProgramCtx}

/-- The index layer of the normalizer commutes with the renaming. -/
theorem normalizeValueForTyAt_renameComm (π : Renaming) (types : TypeEnv) :
    ∀ (bound : Nat) (i : TypeIdx), RenameComm π (normalizeValueForTyAt types bound i)
  | 0, i => by
    intro v v' w hv hw
    simp [normalizeValueForTyAt, typeIndexExhausted, unsupported_def] at hw
  | bound + 1, i => by
    intro v v' w hv hw
    have ih := normalizeValueForTyAt_renameComm π types bound
    simp only [normalizeValueForTyAt] at hw ⊢
    cases hti : types[i]? with
    | none => simp [hti, unsupported_def] at hw
    | some p =>
      obtain ⟨name, d⟩ := p
      cases d with
      | struct fields =>
        simp only [hti] at hw ⊢
        exact normalizeStructValueWith_renameComm
          (fun t => normalizeValueForTyTy_renameComm ih t) name fields v v' w hv hw
      | defined target =>
        simp only [hti] at hw ⊢
        exact normalizeValueForTyTy_renameComm ih target v v' w hv hw
      | opaqueDecl feature => simp [hti, unsupported_def] at hw
      | interfaceDef ms => simp [hti, unsupported_def] at hw

/-- Two operations that commute with the renaming, in sequence. -/
theorem RenameComm.bind {π : Renaming} {f g : GoValue → Except Stop GoValue}
    (hf : RenameComm π f) (hg : RenameComm π g) : RenameComm π fun v => f v >>= g := by
  intro v v' w hv hw
  cases hfv : f v with
  | error e => simp only [hfv] at hw; cases hw
  | ok u =>
    simp only [hfv] at hw
    obtain ⟨u', hu, hfv'⟩ := hf v v' u hv hfv
    obtain ⟨w', hw', hg'⟩ := hg u u' w hu hw
    exact ⟨w', hw', by simp only [hfv']; exact hg'⟩

/-- **The normalizer commutes with the renaming.** A value accepted at a type on the left is
accepted, renamed, on the right, and the normal form there is the left normal form renamed. -/
theorem normalizeValueForTy_renameComm (π : Renaming) (ty : Ty) :
    RenameComm π (normalizeValueForTy ctx ty) :=
  RenameComm.bind
    (normalizeValueForTyTy_renameComm (normalizeValueForTyAt_renameComm π ctx.types _) ty)
    (boxesGuard_renameComm π)

end GoLean.GoCore.Machine
