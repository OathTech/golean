import GoLean.GoCore.RenameStmt

/-!
# Renaming addresses: map iteration

[AGENT lane core/symbolic-resolve-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). The reads a `range` over a map makes: the start
set (`mapRangeStartSets_sim`), the live entries (`mapIterLiveEntries_sim`) and the pick-time
candidates (`mapIterCandidates_sim`) are related ENTRY-WISE, in the same order and with the same
entry ids — keys and values renamed — and the mandatory-candidate test answers the same
(`mapIterMandatoryRemains_rename`). The candidate filter reads ids only; the self-normalization
check does not see addresses (`isNormalForTy_rename`).

Not here: `bindIterVars` declares the iteration variables in the ENVIRONMENT, whose renaming
belongs to the step level.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## The self-normalization check does not see addresses -/

theorem isNormalListWith_rename {π : Renaming} {g : GoValue → Bool}
    (hg : ∀ v v', GoValue.rename π v = some v' → g v' = g v) :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' →
      isNormalListWith g vs' = isNormalListWith g vs
  | [], _, h => by cases renameList_nil_inv h; rfl
  | v :: vs, _, h => by
    obtain ⟨v', r, rfl, hv, hr⟩ := renameList_cons_inv h
    simp only [isNormalListWith, hg v v' hv, isNormalListWith_rename hg hr]

theorem isNormalFieldsWith_rename {π : Renaming} {g : Ty → GoValue → Bool}
    (hg : ∀ t v v', GoValue.rename π v = some v' → g t v' = g t v) :
    ∀ (fds : List FieldDef) {fs fs' : List (String × GoValue)}, renameFields π fs = some fs' →
      isNormalFieldsWith g fds fs' = isNormalFieldsWith g fds fs
  | fds, [], _, h => by
    simp only [renameFields, Option.some.injEq] at h
    subst h
    rfl
  | fds, (n, v) :: fs, fs', h => by
    simp only [renameFields] at h
    split at h
    · rename_i v' fs₁ hv hfs
      cases h
      cases fds with
      | nil => rfl
      | cons fd fds =>
        simp only [isNormalFieldsWith, hg _ v v' hv, isNormalFieldsWith_rename hg fds hfs]
    · cases h

theorem isNormalForTyTy_rename {π : Renaming} {f : TypeIdx → GoValue → Bool}
    (hf : ∀ i v v', GoValue.rename π v = some v' → f i v' = f i v) :
    ∀ (ty : Ty) (v v' : GoValue), GoValue.rename π v = some v' →
      isNormalForTyTy f ty v' = isNormalForTyTy f ty v
  | ty, v, v', hv => by
    cases ty with
    | array n elem =>
      rename_cases v hv <;> first
        | rfl
        | (rename_i hvs
           simp only [isNormalForTyTy, List.size_toArray, renameList_length hvs,
             Array.length_toList, isNormalListWith_rename (isNormalForTyTy_rename hf elem) hvs])
    | defined i => exact hf i v v' hv
    | _ => rename_cases v hv <;> rfl

theorem isNormalForTyAt_rename {π : Renaming} (types : TypeEnv) :
    ∀ (bound : Nat) (i : TypeIdx) (v v' : GoValue), GoValue.rename π v = some v' →
      isNormalForTyAt types bound i v' = isNormalForTyAt types bound i v
  | 0, _, _, _, _ => rfl
  | bound + 1, i, v, v', hv => by
    have ih := isNormalForTyAt_rename (π := π) types bound
    simp only [isNormalForTyAt]
    cases hti : types[i]? with
    | none => rfl
    | some p =>
      obtain ⟨name, d⟩ := p
      cases d with
      | struct fields =>
        rename_cases v hv <;> first
          | rfl
          | (rename_i hfs
             simp only [List.size_toArray, renameFields_length hfs, Array.length_toList,
               isNormalFieldsWith_rename (fun t => isNormalForTyTy_rename ih t) fields.toList
                 hfs])
      | defined target => exact isNormalForTyTy_rename ih target v v' hv
      | opaqueDecl feature => rfl
      | interfaceDef ms => rfl

/-- **The self-normalization check answers the same on a value and on its image.** -/
theorem isNormalForTy_rename {π : Renaming} (types : TypeEnv) (ty : Ty) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    isNormalForTy types ty v' = isNormalForTy types ty v := by
  unfold isNormalForTy
  rw [isNormalForTyTy_rename (isNormalForTyAt_rename types types.size) ty v v' hv,
    GoValue.boxesNormal_rename types hv]

/-! ## Entry lists -/

theorem snapshotEntriesSelfNormalizedList_rename {π : Renaming} (types : TypeEnv)
    (keyTy valTy : Ty) :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      snapshotEntriesSelfNormalizedList types keyTy valTy es'
        = snapshotEntriesSelfNormalizedList types keyTy valTy es
  | [], _, h => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    rfl
  | (i, k, v) :: es, es', h => by
    simp only [renameEntries] at h
    split at h
    · rename_i k' v' es₁ hk hv hes
      cases h
      simp only [snapshotEntriesSelfNormalizedList, isNormalForTy_rename types keyTy hk,
        isNormalForTy_rename types valTy hv,
        snapshotEntriesSelfNormalizedList_rename types keyTy valTy hes]
    · cases h

/-- The candidate filter reads entry ids only. -/
theorem filterCandidateList_rename {π : Renaming} (produced : Array Nat) :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      renameEntries π (filterCandidateList produced es) = some (filterCandidateList produced es')
  | [], _, h => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    rfl
  | (i, k, v) :: es, es', h => by
    simp only [renameEntries] at h
    split at h
    · rename_i k' v' es₁ hk hv hes
      cases h
      have ih := filterCandidateList_rename produced hes
      unfold filterCandidateList at ih ⊢
      simp only [List.filter_cons]
      split
      · simp only [renameEntries, hk, hv, ih]
      · exact ih
    · cases h

/-- The entry ids of a renamed entry list are the entry ids. -/
theorem renameEntries_ids {π : Renaming} :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      es'.map (·.1) = es.map (·.1)
  | [], _, h => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    rfl
  | (i, k, v) :: es, es', h => by
    simp only [renameEntries] at h
    split at h
    · rename_i k' v' es₁ hk hv hes
      cases h
      simp only [List.map_cons, renameEntries_ids hes]
    · cases h

/-- The mandatory-candidate test reads entry ids only. -/
theorem mapIterMandatoryRemains_rename {π : Renaming}
    {cs cs' : Array (Nat × GoValue × GoValue)} (h : renameEntries π cs.toList = some cs'.toList)
    (start : Array Nat) : mapIterMandatoryRemains cs' start = mapIterMandatoryRemains cs start := by
  have hids := renameEntries_ids h
  unfold mapIterMandatoryRemains
  rw [← Array.any_toList, ← Array.any_toList]
  have key : ∀ l : List (Nat × GoValue × GoValue),
      l.any (fun e => start.contains e.1) = (l.map (·.1)).any (fun i => start.contains i) := by
    intro l
    simp only [List.any_map]
    rfl
  rw [key, key, hids]

/-! ## The reads -/

/-- A map payload read, with its trace. -/
theorem Mem.mapRead_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {loc loc' : Loc}
    (hl : Loc.rename π loc = some loc') :
    Sim (fun r r' => renameEntries π r.1.1.toList = some r'.1.1.toList ∧ r'.1.2 = r.1.2)
      (Mem.mapRead s loc) (Mem.mapRead s' loc') := by
  unfold Mem.mapRead
  exact Sim.bind (mapPayload?_sim h hl) fun p p' hp _ => Sim.pure hp

/-- **Range start**: the base renamed, the start-id set the same. -/
theorem mapRangeStartSets_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (fun r r' => renameOptLoc π r.1 = some r'.1 ∧ r'.2.1 = r.2.1)
      (mapRangeStartSets s v) (mapRangeStartSets s' v') := by
  unfold mapRangeStartSets
  refine Sim.bind (valueAsMap_sim hv) fun m m' hm _ => ?_
  obtain ⟨mb⟩ := m
  obtain ⟨mb'⟩ := m'
  dsimp only at hm ⊢
  cases mb with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hm
    subst hm
    exact Sim.pure ⟨rfl, rfl⟩
  | some loc =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hm
    obtain ⟨loc', hloc, rfl⟩ := hm
    dsimp only
    refine Sim.bind (Mem.mapRead_sim h hloc) fun r r' hr _ => ?_
    obtain ⟨⟨es, n⟩, tr⟩ := r
    obtain ⟨⟨es', n'⟩, tr'⟩ := r'
    refine Sim.pure ⟨by simp only [renameOptLoc, hloc, Option.map_some], ?_⟩
    have hids := renameEntries_ids hr.1
    apply Array.ext'
    simpa using hids

/-- **The live entries of an in-flight range**: related entry-wise, in order, ids kept. -/
theorem mapIterLiveEntries_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {b b' : Option Loc} (hb : renameOptLoc π b = some b') :
    Sim (fun r r' => renameEntries π r.1.toList = some r'.1.toList)
      (mapIterLiveEntries s b) (mapIterLiveEntries s' b') := by
  unfold mapIterLiveEntries
  cases b with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hb
    subst hb
    exact Sim.pure rfl
  | some loc =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨loc', hloc, rfl⟩ := hb
    dsimp only
    refine Sim.bind (Mem.mapRead_sim h hloc) fun r r' hr _ => ?_
    obtain ⟨⟨es, n⟩, tr⟩ := r
    obtain ⟨⟨es', n'⟩, tr'⟩ := r'
    exact Sim.pure hr.1

/-- **The pick-time candidates**: related entry-wise, in the same order, with the same ids. -/
theorem mapIterCandidates_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (keyTy valTy : Ty) {b b' : Option Loc} (hb : renameOptLoc π b = some b')
    (produced : Array Nat) :
    Sim (fun r r' => renameEntries π r.1.toList = some r'.1.toList)
      (mapIterCandidates ctx s keyTy valTy b produced)
      (mapIterCandidates ctx s' keyTy valTy b' produced) := by
  unfold mapIterCandidates
  refine Sim.bind (mapIterLiveEntries_sim h hb) fun r r' hr _ => ?_
  obtain ⟨es, tr⟩ := r
  obtain ⟨es', tr'⟩ := r'
  dsimp only at hr ⊢
  have hf := filterCandidateList_rename produced hr
  have hn := snapshotEntriesSelfNormalizedList_rename ctx.types keyTy valTy hf
  simp only [snapshotEntriesSelfNormalized, hn]
  by_cases hc : snapshotEntriesSelfNormalizedList ctx.types keyTy valTy
      (filterCandidateList produced es.toList) = true
  · simp only [hc, ↓reduceIte]
    refine Sim.pure ?_
    exact hf
  · simp only [hc]
    exact Sim.of_stuck

end GoLean.GoCore.Machine
