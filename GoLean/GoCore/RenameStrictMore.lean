import GoLean.GoCore.RenameEq

/-!
# Renaming addresses: more strict operators

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). Continues `RenameStrict.lean` after Go's `==`
(`RenameEq.lean`): nil literals, index reads, `math.Float64bits` and its family.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Nil literals and float bit patterns -/

theorem applyStrictOp_sim_nilLit {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {typ : Option Ty} :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.nilLit typ) [])
      (applyStrictOp ctx s' leafOf' (.nilLit typ) []) := by
  simp only [applyStrictOp]
  repeat' first
    | exact Sim.of_stuck
    | exact Sim.of_unsupported
    | exact Sim.pure ⟨rfl, rfl, rfl⟩
    | exact Sim.bindSame fun x hx => Sim.pure ⟨defaultValue_rename π hx, rfl, rfl⟩
    | split

theorem floatBitsApply_scalar (op : FloatBitsOp) (v : GoValue) :
    Post (floatBitsApply op v) fun x => GoValue.locSup x = 0 := by
  unfold floatBitsApply
  repeat' first
    | exact Post.pure rfl
    | exact Post.ok rfl
    | exact Post.stuck
    | exact Post.unsupported
    | exact Post.error
    | split

/-- The float bit-pattern operators accept a float or an integer only. -/
theorem floatBitsApply_operand_scalar {op : FloatBitsOp} {v x : GoValue}
    (h : floatBitsApply op v = .ok x) : GoValue.locSup v = 0 := by
  cases v <;> first
    | rfl
    | (cases op <;> simp [floatBitsApply, stuck_def] at h)

theorem floatBitsApply_noPanic (op : FloatBitsOp) (v : GoValue) :
    NoPanic (floatBitsApply op v) := by
  unfold floatBitsApply
  repeat' first
    | exact NoPanic.pure _
    | exact NoPanic.stuck _
    | exact NoPanic.unsupported _
    | split

theorem applyStrictOp_sim_floatBits {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {op : FloatBitsOp} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.floatBits op) [v])
      (applyStrictOp ctx s' leafOf' (.floatBits op) [v']) := by
  simp only [applyStrictOp]
  refine ⟨fun r hr => ?_, PanicSim.of_noPanic
    (NoPanic.bind (floatBitsApply_noPanic op v) fun _ => NoPanic.pure _)⟩
  rw [bind_eq_ok] at hr
  obtain ⟨x, hx, hr⟩ := hr
  cases hr
  have hself := GoValue.rename_of_locSup_zero π v (floatBitsApply_operand_scalar hx)
  have hvv : v' = v := Option.some.inj (hv.symm.trans hself)
  subst hvv
  exact ⟨(x, s', []), by rw [hx]; rfl,
    GoValue.rename_of_locSup_zero _ _ (floatBitsApply_scalar _ _ x hx), rfl, rfl⟩

/-! ## Index reads -/

/-- A string's byte is an integer. -/
theorem stringByteGet_scalar (value : GoString) (i : Int) :
    Post (stringByteGet value i) fun x => GoValue.locSup x = 0 := by
  unfold stringByteGet indexOutOfRangePanic
  repeat' first
    | exact Post.pure rfl
    | exact Post.ok rfl
    | exact Post.panic
    | exact Post.error
    | (refine Post.bind_any fun _ => ?_)
    | split
    | dsimp only

/-- An array element read, both clauses: the element renamed; out of range is the same panic. -/
theorem arrayGet_sim {π : Renaming} {values : Array GoValue} {vs' : List GoValue}
    (hvs : renameList π values.toList = some vs') (i : Int) :
    Sim (fun v v' => GoValue.rename π v = some v') (arrayGet values i)
      (arrayGet vs'.toArray i) := by
  have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
  refine ⟨fun w hw => ?_, fun m hm => ?_⟩
  · obtain ⟨hneg, hget⟩ := arrayGet_ok_iff.mp hw
    obtain ⟨w', hw', hren⟩ := renameList_getElem? hvs i.toNat w (by simpa using hget)
    exact ⟨w', arrayGet_ok_iff.mpr ⟨hneg, by simpa using hw'⟩, hren⟩
  · unfold arrayGet arrayIndexNat at hm ⊢
    rw [hlen]
    by_cases hneg : i < 0
    · simpa [hneg, indexOutOfRangePanic, bind, Except.bind] using hm
    · by_cases hlt : i.toNat < values.size
      · simp [hneg, hlt, bind, Except.bind, pure, Except.pure] at hm
      · simpa [hneg, hlt, indexOutOfRangePanic, bind, Except.bind] using hm

/-- The emitting load, both clauses. -/
theorem Mem.load_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') :
    Sim (fun r r' => GoValue.rename π r.1 = some r'.1) (Mem.load ctx s l) (Mem.load ctx s' l') :=
  ⟨fun r hr => by
      obtain ⟨v, tr⟩ := r
      obtain ⟨v', tr', hv', hl'⟩ := Mem.load_rename h hl hr
      exact ⟨(v', tr'), hl', hv'⟩,
    Mem.load_panicSim h hl⟩

theorem applyStrictOp_sim_indexGet {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {b b' i i' : GoValue} (hb : GoValue.rename π b = some b')
    (hi : GoValue.rename π i = some i') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .indexGet [b, i])
      (applyStrictOp ctx s' leafOf' .indexGet [b', i']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsInt_sim hi) fun n n' hn _ => ?_
  subst hn
  cases b with
  | array values =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hb
    obtain ⟨vs', hvs, rfl⟩ := hb
    exact Sim.bind (arrayGet_sim hvs n) fun x x' hx _ => Sim.pure ⟨hx, rfl, rfl⟩
  | string value =>
    simp only [GoValue.rename, Option.some.injEq] at hb
    subst hb
    exact Sim.bindSame fun x hx => Sim.pure
      ⟨GoValue.rename_of_locSup_zero _ _ (stringByteGet_scalar _ _ x hx), rfl, rfl⟩
  | slice sl =>
    obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hb
    cases hsl'
    refine Sim.bind (sliceIndexLoc_sim hsr n) fun l l' hl _ => ?_
    exact Sim.bind (Mem.load_sim h hl) fun r r' hr _ => Sim.pure ⟨hr, rfl, rfl⟩
  | addr l =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hb
    obtain ⟨l', hl, rfl⟩ := hb
    simp only [Mem.loadFor]
    refine Sim.bind (R := fun r r' => GoValue.rename π r.1 = some r'.1)
      (Sim.bind (loadLoc_sim h hl) fun x x' hx _ => Sim.pure hx) fun r r' hr _ => ?_
    obtain ⟨cell, tr⟩ := r
    obtain ⟨cell', tr'⟩ := r'
    cases cell with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hr
      obtain ⟨vs', hvs, rfl⟩ := hr
      exact Sim.bind (arrayGet_sim hvs n) fun x x' hx _ => Sim.pure ⟨hx, rfl, rfl⟩
    | _ => exact Sim.of_stuck
  | nil =>
    simp only [GoValue.rename, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ hx => (by cases hx), PanicSim.rfl⟩
  | _ => exact Sim.of_stuck

/-! ## Struct literals -/

theorem Sim.map {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop}
    {x : Except Stop α} {x' : Except Stop α'} {f : α → β} {f' : α' → β'} (hx : Sim R x x')
    (hf : ∀ a a', R a a' → S (f a) (f' a')) : Sim S (f <$> x) (f' <$> x') := by
  refine ⟨fun b hb => ?_, fun m hm => ?_⟩
  · cases hxa : x with
    | error e => rw [hxa] at hb; cases hb
    | ok a =>
      rw [hxa] at hb
      cases hb
      obtain ⟨a', hx', hr⟩ := hx.1 a hxa
      exact ⟨f' a', by rw [hx']; rfl, hf a a' hr⟩
  · cases hxa : x with
    | error e =>
      rw [hxa] at hm
      have he : e = Stop.panic m := Except.error.inj hm
      subst he
      rw [hx.2 m hxa]
      rfl
    | ok a => rw [hxa] at hm; cases hm

/-- The normalizer, both clauses (it never panics). -/
theorem normalizeValueForTy_sim {π : Renaming} (ty : Ty) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (normalizeValueForTy ctx ty v)
      (normalizeValueForTy ctx ty v') :=
  ⟨fun w hw => by
      obtain ⟨w', hw', hn⟩ := normalizeValueForTy_renameComm π ty v v' w hv hw
      exact ⟨w', hn, hw'⟩,
    PanicSim.of_noPanic (normalizeValueForTy_noPanic ty v)⟩

theorem buildStructFields_sim {π : Renaming} :
    ∀ (defs : List FieldDef) (vs : List GoValue) {vs' : List GoValue},
      renameList π vs = some vs' →
      Sim (fun a a' => renameFields π a.toList = some a'.toList)
        (buildStructFields ctx defs vs) (buildStructFields ctx defs vs')
  | [], [], vs', h => by
    cases renameList_nil_inv h
    simp only [buildStructFields]
    exact Sim.pure rfl
  | [], v :: vs, vs', h => by
    obtain ⟨v', vs₂, rfl, -, -⟩ := renameList_cons_inv h
    simp only [buildStructFields]
    exact Sim.of_internal
  | d :: ds, [], vs', h => by
    cases renameList_nil_inv h
    simp only [buildStructFields]
    exact Sim.of_internal
  | d :: ds, v :: vs, vs', h => by
    obtain ⟨v', vs₂, rfl, hv, hvs⟩ := renameList_cons_inv h
    simp only [buildStructFields]
    refine Sim.bind (normalizeValueForTy_sim d.typ hv) fun w w' hw _ => ?_
    refine Sim.bind (buildStructFields_sim ds vs hvs) fun tl tl' htl _ => ?_
    refine Sim.pure ?_
    simp only [Array.toList_append, List.cons_append, List.nil_append, renameFields, hw, htl]

theorem buildStructValue_sim {π : Renaming} (ty : Ty) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (fun w w' => GoValue.rename π w = some w') (buildStructValue ctx ty vs.toArray)
      (buildStructValue ctx ty vs'.toArray) := by
  have hlen : vs'.length = vs.length := renameList_length hvs
  unfold buildStructValue
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e => exact Sim.sameError
  | ok body =>
    cases body with
    | struct name fields =>
      simp only [List.size_toArray, hlen]
      split
      · exact Sim.of_stuck
      · refine Sim.map (buildStructFields_sim fields.toList vs hvs) fun a a' ha => ?_
        simp only [GoValue.rename, ha, Option.map_some, Array.toArray_toList]
    | interfaceDecl name => exact Sim.of_unsupported
    | «opaque» n f => exact Sim.of_unsupported
    | plain t => cases t <;> exact Sim.of_unsupported

theorem applyStrictOp_sim_structLit {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {ty : Ty} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.structLit ty) vs)
      (applyStrictOp ctx s' leafOf' (.structLit ty) vs') := by
  simp only [applyStrictOp]
  exact Sim.bind (buildStructValue_sim ty hvs) fun w w' hw _ => Sim.pure ⟨hw, rfl, rfl⟩

/-! ## Strings from byte and rune slices -/

theorem valueAsSlice_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (SliceValue.Renamed π) (valueAsSlice v) (valueAsSlice v') :=
  ⟨fun _ hsl => valueAsSlice_rename hsl hv, PanicSim.of_noPanic (valueAsSlice_noPanic v)⟩

theorem Mem.loadSlice_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl') :
    Sim (fun r r' => renameList π r.1.toList = some r'.1.toList) (Mem.loadSlice ctx s sl)
      (Mem.loadSlice ctx s' sl') :=
  ⟨fun r hr => by
      obtain ⟨vs, tr⟩ := r
      obtain ⟨vs', tr', hvs, hl'⟩ := Mem.loadSlice_rename h hsl hr
      exact ⟨(vs'.toArray, tr'), hl', by simpa using hvs⟩,
    Mem.loadSlice_panicSim h hsl⟩

/-- A loop whose body reads each element as a scalar (and refuses anything else, never
panicking) ends at the SAME state on renamed elements. -/
theorem forIn_array_sim_eq {π : Renaming} {β : Type}
    {f : GoValue → β → Except Stop (ForInStep β)}
    (hf : ∀ a a' b r, GoValue.rename π a = some a' → f a b = .ok r → f a' b = .ok r)
    (hnp : ∀ a b, NoPanic (f a b)) {vs vs' : Array GoValue}
    (hvs : renameList π vs.toList = some vs'.toList) (b : β) :
    Sim Eq (forIn vs b f) (forIn vs' b f) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  refine ⟨fun r hr => ?_, PanicSim.of_noPanic (forIn_noPanic hnp _ _)⟩
  obtain ⟨r', hr', hrr⟩ := forIn_list_rel (Q := fun v v' => GoValue.rename π v = some v')
    (R := Eq) (f := f) (f' := f)
    (fun a a' x x' rr hq hx hrun => by
      subst hx
      refine ⟨rr, hf a a' x rr hq hrun, ?_⟩
      cases rr <;> exact rfl)
    (renameList_forall2 hvs) rfl hr
  exact ⟨r', hr', hrr⟩

theorem applyStrictOp_sim_stringFromByteSlice {π : Renaming} {s s' : Store}
    (h : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .stringFromByteSlice [v])
      (applyStrictOp ctx s' leafOf' .stringFromByteSlice [v']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsSlice_sim hv) fun sl sl' hsl _ => ?_
  refine Sim.bind (Mem.loadSlice_sim h hsl) fun r r' hr _ => ?_
  refine Sim.bind (forIn_array_sim_eq (π := π) ?_ ?_ hr #[]) fun bs bs' hbs _ => ?_
  · intro a a' b rr ha hrun
    rename_cases a ha <;> first
      | exact hrun
      | (simp [stuck_def, bind, Except.bind] at hrun; done)
  · intro a b
    repeat' first
      | exact NoPanic.pure _
      | exact NoPanic.stuck _
      | (refine NoPanic.bind ?_ fun _ => ?_)
      | split
  · subst hbs
    exact Sim.pure ⟨rfl, rfl, rfl⟩

theorem applyStrictOp_sim_stringFromRuneSlice {π : Renaming} {s s' : Store}
    (h : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .stringFromRuneSlice [v])
      (applyStrictOp ctx s' leafOf' .stringFromRuneSlice [v']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsSlice_sim hv) fun sl sl' hsl _ => ?_
  refine Sim.bind (Mem.loadSlice_sim h hsl) fun r r' hr _ => ?_
  refine Sim.bind (forIn_array_sim_eq (π := π) ?_ ?_ hr GoString.empty) fun bs bs' hbs _ => ?_
  · intro a a' b rr ha hrun
    rename_cases a ha <;> first
      | exact hrun
      | (simp [stuck_def, bind, Except.bind] at hrun; done)
  · intro a b
    repeat' first
      | exact NoPanic.pure _
      | exact NoPanic.stuck _
      | (refine NoPanic.bind ?_ fun _ => ?_)
      | split
  · subst hbs
    exact Sim.pure ⟨rfl, rfl, rfl⟩

/-! ## `min` and `max` -/

/-- Related loops whose left body never panics, both clauses. -/
theorem forIn_list_sim {α α' β β' : Type} {Q : α → α' → Prop} {R : β → β' → Prop}
    {f : α → β → Except Stop (ForInStep β)} {f' : α' → β' → Except Stop (ForInStep β')}
    (hstep : ∀ a a' b b' r, Q a a' → R b b' → f a b = .ok r →
      ∃ r', f' a' b' = .ok r' ∧ Rename.StepRel R r r')
    (hnp : ∀ a b, NoPanic (f a b)) {l : List α} {l' : List α'} (hl : Rename.Forall2 Q l l')
    {b : β} {b' : β'} (hb : R b b') : Sim R (forIn l b f) (forIn l' b' f') :=
  ⟨fun _ hr => forIn_list_rel hstep hl hb hr, PanicSim.of_noPanic (forIn_noPanic hnp _ _)⟩

theorem anyFloatOperand_rename {π : Renaming} :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      anyFloatOperand vs' = anyFloatOperand vs
  | [], _, h => by cases renameList_nil_inv h; rfl
  | v :: vs, _, h => by
    obtain ⟨v', vs₂, rfl, hv, hvs⟩ := renameList_cons_inv h
    have ih := anyFloatOperand_rename hvs
    unfold anyFloatOperand at ih ⊢
    rename_cases v hv <;> simp only [List.any_cons, ih]

/-- The float `min`/`max` step on renamed operands: floats only, so the same float. -/
theorem floatMinMax_ok_rename {π : Renaming} {isMin : Bool} {l r l' r' x : GoValue}
    (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r')
    (h : floatMinMax isMin l r = .ok x) :
    floatMinMax isMin l' r' = .ok x ∧ GoValue.rename π x = some x := by
  rename_cases l hl <;> rename_cases r hr <;> simp only [floatMinMax, stuck_def] at h ⊢ <;>
    first
      | (cases h; done)
      | (split at h
         · cases h; exact ⟨by simp only [*, ↓reduceIte]; rfl, rfl⟩
         · cases h)

theorem floatMinMax_noPanic (isMin : Bool) (l r : GoValue) : NoPanic (floatMinMax isMin l r) := by
  unfold floatMinMax
  repeat' first
    | exact NoPanic.pure _
    | exact NoPanic.stuck _
    | split

/-- `<` on renamed operands: scalars only, so the same answer. -/
theorem valueLess_ok_rename {π : Renaming} {l r l' r' : GoValue} {b : Bool}
    (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r')
    (h : valueLess l r = .ok b) : valueLess l' r' = .ok b := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [valueLess, floatCompareResult, stuck_def] at h ⊢ <;>
    first
      | exact h
      | (cases h; done)

theorem valueLess_noPanic (l r : GoValue) : NoPanic (valueLess l r) := by
  unfold valueLess
  repeat' first
    | exact NoPanic.pure _
    | exact NoPanic.stuck _
    | (unfold floatCompareResult)
    | split

theorem applyStrictOp_sim_minOf {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {v : GoValue} {vs vs₀ : List GoValue}
    (hvs : renameList π (v :: vs) = some vs₀) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .minOf (v :: vs))
      (applyStrictOp ctx s' leafOf' .minOf vs₀) := by
  have hany := anyFloatOperand_rename hvs
  obtain ⟨v', vs', rfl, hv, hvs'⟩ := renameList_cons_inv hvs
  simp only [applyStrictOp, hany]
  split
  · refine Sim.bind (forIn_list_sim (Q := fun a a' => GoValue.rename π a = some a')
      (R := fun b b' => GoValue.rename π b = some b') ?_ ?_ (renameList_forall2 hvs') hv)
      fun b b' hb _ => Sim.pure ⟨hb, rfl, rfl⟩
    · intro a a' b b' r ha hb hrun
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hrun
      obtain ⟨x, hx, rfl⟩ := hrun
      obtain ⟨hx', hself⟩ := floatMinMax_ok_rename hb ha hx
      exact ⟨.yield x, by simp only [hx', bind, Except.bind]; rfl, hself⟩
    · intro a b
      exact NoPanic.bind (floatMinMax_noPanic _ _ _) fun _ => NoPanic.pure _
  · refine Sim.bind (forIn_list_sim (Q := fun a a' => GoValue.rename π a = some a')
      (R := fun b b' => GoValue.rename π b = some b') ?_ ?_ (renameList_forall2 hvs') hv)
      fun b b' hb _ => Sim.pure ⟨hb, rfl, rfl⟩
    · intro a a' b b' r ha hb hrun
      simp only [bind_eq_ok] at hrun
      obtain ⟨c, hc, hrun⟩ := hrun
      have hc' := valueLess_ok_rename ha hb hc
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_eq_ok, Except.ok.injEq] at hrun
        subst hrun
        exact ⟨.yield b', by simp only [hc', bind, Except.bind]; rfl, hb⟩
      · simp only [↓reduceIte, pure_eq_ok, Except.ok.injEq] at hrun
        subst hrun
        exact ⟨.yield a', by simp only [hc', bind, Except.bind]; rfl, ha⟩
    · intro a b
      refine NoPanic.bind (valueLess_noPanic _ _) fun c => ?_
      split <;> exact NoPanic.pure _

theorem applyStrictOp_sim_maxOf {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {v : GoValue} {vs vs₀ : List GoValue}
    (hvs : renameList π (v :: vs) = some vs₀) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .maxOf (v :: vs))
      (applyStrictOp ctx s' leafOf' .maxOf vs₀) := by
  have hany := anyFloatOperand_rename hvs
  obtain ⟨v', vs', rfl, hv, hvs'⟩ := renameList_cons_inv hvs
  simp only [applyStrictOp, hany]
  split
  · refine Sim.bind (forIn_list_sim (Q := fun a a' => GoValue.rename π a = some a')
      (R := fun b b' => GoValue.rename π b = some b') ?_ ?_ (renameList_forall2 hvs') hv)
      fun b b' hb _ => Sim.pure ⟨hb, rfl, rfl⟩
    · intro a a' b b' r ha hb hrun
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hrun
      obtain ⟨x, hx, rfl⟩ := hrun
      obtain ⟨hx', hself⟩ := floatMinMax_ok_rename hb ha hx
      exact ⟨.yield x, by simp only [hx', bind, Except.bind]; rfl, hself⟩
    · intro a b
      exact NoPanic.bind (floatMinMax_noPanic _ _ _) fun _ => NoPanic.pure _
  · refine Sim.bind (forIn_list_sim (Q := fun a a' => GoValue.rename π a = some a')
      (R := fun b b' => GoValue.rename π b = some b') ?_ ?_ (renameList_forall2 hvs') hv)
      fun b b' hb _ => Sim.pure ⟨hb, rfl, rfl⟩
    · intro a a' b b' r ha hb hrun
      simp only [bind_eq_ok] at hrun
      obtain ⟨c, hc, hrun⟩ := hrun
      have hc' := valueLess_ok_rename hb ha hc
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_eq_ok, Except.ok.injEq] at hrun
        subst hrun
        exact ⟨.yield b', by simp only [hc', bind, Except.bind]; rfl, hb⟩
      · simp only [↓reduceIte, pure_eq_ok, Except.ok.injEq] at hrun
        subst hrun
        exact ⟨.yield a', by simp only [hc', bind, Except.bind]; rfl, ha⟩
    · intro a b
      refine NoPanic.bind (valueLess_noPanic _ _) fun c => ?_
      split <;> exact NoPanic.pure _

end GoLean.GoCore.Machine
