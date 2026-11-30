import GoLean.GoCore.RenameStrictAll

/-!
# Renaming addresses: assignment targets

[AGENT lane core/symbolic-targets-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `storeTarget` — every assignment through a
variable, a pointer, a field, an index or a map element — commutes with an injective renaming,
both clauses (`Sim`): a store that lands on the left lands on the right and the stores stay
related under the SAME renaming (an assignment allocates nothing); a panic of the target's own
checks (a nil dereference, an index out of range, an assignment into a nil map, an unhashable
key) is the same panic.

A target reference (`TargetRef`) is renamed by renaming the values it holds.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Target references -/

/-- A resolved target renamed: its operand values through the renaming, its shape kept. -/
def TargetRef.rename (π : Renaming) : TargetRef → Option TargetRef
  | .chain anchor idxs steps =>
      match GoValue.rename π anchor, renameList π idxs with
      | some anchor', some idxs' => some (.chain anchor' idxs' steps)
      | _, _ => none
  | .mapElem b k kt vt =>
      match GoValue.rename π b, GoValue.rename π k with
      | some b', some k' => some (.mapElem b' k' kt vt)
      | _, _ => none

/-- Rebuilding a target from its shape and operands commutes with the renaming. -/
theorem completeTargetRef_rename {π : Renaming} (shape : TargetShape) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') {r : TargetRef} (h : completeTargetRef shape vs = some r) :
    ∃ r', completeTargetRef shape vs' = some r' ∧ TargetRef.rename π r = some r' := by
  cases shape with
  | chain steps =>
    cases vs with
    | nil => simp [completeTargetRef] at h
    | cons anchor idxs =>
      obtain ⟨anchor', idxs', rfl, ha, hi⟩ := renameList_cons_inv hvs
      simp only [completeTargetRef] at h ⊢
      split at h
      · rename_i hlen
        cases h
        rw [renameList_length hi, ite_eq_left hlen]
        exact ⟨_, rfl, by simp only [TargetRef.rename, ha, hi]⟩
      · cases h
  | mapElem kt vt =>
    rcases vs with _ | ⟨b, _ | ⟨k, _ | ⟨x, rest⟩⟩⟩ <;> simp only [completeTargetRef] at h <;>
      try (cases h; done)
    obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    obtain ⟨k', r2, rfl, hk, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    cases h
    exact ⟨_, rfl, by simp only [TargetRef.rename, hb, hk]⟩

/-- A target that cannot be rebuilt on the left cannot be rebuilt on the right. -/
theorem completeTargetRef_none_rename {π : Renaming} (shape : TargetShape)
    {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (h : completeTargetRef shape vs = none) : completeTargetRef shape vs' = none := by
  have hlen := renameList_length hvs
  cases shape with
  | chain steps =>
    cases vs with
    | nil => cases renameList_nil_inv hvs; rfl
    | cons anchor idxs =>
      obtain ⟨anchor', idxs', rfl, -, hi⟩ := renameList_cons_inv hvs
      simp only [completeTargetRef] at h ⊢
      rw [renameList_length hi]
      split at h
      · cases h
      · rename_i hne
        rw [ite_eq_right hne]
  | mapElem kt vt =>
    rcases vs with _ | ⟨b, _ | ⟨k, _ | ⟨x, rest⟩⟩⟩
    · cases renameList_nil_inv hvs; rfl
    · obtain ⟨b', r1, rfl, -, h1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv h1; rfl
    · simp [completeTargetRef] at h
    · obtain ⟨b', r1, rfl, -, h1⟩ := renameList_cons_inv hvs
      obtain ⟨k', r2, rfl, -, h2⟩ := renameList_cons_inv h1
      obtain ⟨x', r3, rfl, -, -⟩ := renameList_cons_inv h2
      rfl

/-! ## The address chain -/

/-- Replaying a target's address chain at store time: the same checks, the address renamed. -/
theorem resolveChain_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    ∀ (steps : List TargetStep) {cur cur' : GoValue} {idxs idxs' : List GoValue},
      GoValue.rename π cur = some cur' → renameList π idxs = some idxs' →
      Sim (fun v v' => GoValue.rename π v = some v') (resolveChain ctx s cur steps idxs)
        (resolveChain ctx s' cur' steps idxs')
  | [], cur, cur', idxs, idxs', hc, hi => by
    cases idxs with
    | nil =>
      cases renameList_nil_inv hi
      simp only [resolveChain]
      exact Sim.pure hc
    | cons i rest => simp only [resolveChain]; exact Sim.of_stuck
  | .index :: steps, cur, cur', idxs, idxs', hc, hi => by
    cases idxs with
    | nil => simp only [resolveChain]; exact Sim.of_stuck
    | cons i rest =>
      obtain ⟨i', rest', rfl, hiv, hrest⟩ := renameList_cons_inv hi
      simp only [resolveChain]
      refine Sim.bind (indexTargetLoc_sim h hc hiv) fun l l' hl _ => ?_
      exact resolveChain_sim h steps (by simp only [GoValue.rename, hl, Option.map_some]) hrest
  | .field tid f :: steps, cur, cur', idxs, idxs', hc, hi => by
    simp only [resolveChain]
    refine Sim.bind (valueAsLoc_sim hc) fun l l' hl _ => ?_
    exact resolveChain_sim h steps
      (by simp only [GoValue.rename, Loc.rename, hl, Option.map_some]) hi

/-! ## Map payload writes -/

theorem renameEntries_concat {π : Renaming} :
    ∀ {es es' : List (Nat × GoValue × GoValue)} {i : Nat} {k k' v v' : GoValue},
      renameEntries π es = some es' → GoValue.rename π k = some k' →
      GoValue.rename π v = some v' →
      renameEntries π (es ++ [(i, k, v)]) = some (es' ++ [(i, k', v')])
  | [], _, i, k, k', v, v', h, hk, hv => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, renameEntries, hk, hv]
  | (j, a, b) :: es, es', i, k, k', v, v', h, hk, hv => by
    simp only [renameEntries] at h
    cases ha : GoValue.rename π a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : GoValue.rename π b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        cases hes : renameEntries π es with
        | none => rw [ha, hb, hes] at h; cases h
        | some ws =>
          rw [ha, hb, hes] at h
          cases h
          simp only [List.cons_append, renameEntries, ha, hb, renameEntries_concat hes hk hv]

theorem renameEntries_set {π : Renaming} {i : Nat} {k k' v v' : GoValue}
    (hk : GoValue.rename π k = some k') (hv : GoValue.rename π v = some v') :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      ∀ n, renameEntries π (es.set n (i, k, v)) = some (es'.set n (i, k', v'))
  | [], _, h, n => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    simp [renameEntries]
  | (j, a, b) :: es, es', h, n => by
    simp only [renameEntries] at h
    cases ha : GoValue.rename π a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : GoValue.rename π b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        cases hes : renameEntries π es with
        | none => rw [ha, hb, hes] at h; cases h
        | some ws =>
          rw [ha, hb, hes] at h
          cases h
          cases n with
          | zero => simp only [List.set_cons_zero, renameEntries, hk, hv, hes]
          | succ m =>
            simp only [List.set_cons_succ, renameEntries, ha, hb, renameEntries_set hk hv hes m]

/-- **A map payload write commutes with the renaming**: the stores stay related under the same
renaming. -/
theorem Mem.mapWrite_rename {π : Renaming} {s s' s₁ : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {loc loc' : Loc} {entries entries' : Array (Nat × GoValue × GoValue)}
    {n : Nat} {tr : AccessTrace} (hl : Loc.rename π loc = some loc')
    (hes : renameEntries π entries.toList = some entries'.toList)
    (hw : Mem.mapWrite s loc entries n = .ok (s₁, tr)) :
    ∃ s₁' tr', Mem.mapWrite s' loc' entries' n = .ok (s₁', tr') ∧ Store.Rel π s₁ s₁' := by
  unfold Mem.mapWrite at hw ⊢
  rw [bind_eq_ok] at hw
  obtain ⟨s₂, hst, hw⟩ := hw
  simp only [pure_eq_ok, Except.ok.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  cases loc with
  | base a =>
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ha
    obtain ⟨hi, hci⟩ := Array.getElem?_eq_some_iff.mp hc
    obtain ⟨hi', hci'⟩ := Array.getElem?_eq_some_iff.mp hc'
    simp only [storeMapPayload, Store.updateCell, dite_eq_left hi, hci, bind, Except.bind] at hst
    cases c with
    | mapPayload es₀ n₀ =>
      simp only [HeapCell.rename, Option.map_eq_some_iff] at hcc
      obtain ⟨es₀', -, rfl⟩ := hcc
      simp only [pure, Except.pure, Except.ok.injEq] at hst
      subst hst
      refine ⟨_, _, by
        simp only [storeMapPayload, Store.updateCell, dite_eq_left hi', hci', bind, Except.bind]
        rfl, ?_⟩
      intro x x' hx
      by_cases hxa : x = a
      · subst hxa
        have hx' : x' = a' := Option.some.inj (hx.symm.trans ha)
        subst hx'
        exact ⟨.mapPayload entries n, .mapPayload entries' n, by simp [hi], by simp [hi'],
          by simp only [HeapCell.rename, hes, Option.map_some, Array.toArray_toList]⟩
      · have hx'a : x' ≠ a' := fun e => hxa (hπ _ _ _ hx (e ▸ ha))
        obtain ⟨d, d', hd, hd', hdd⟩ := h x x' hx
        refine ⟨d, d', ?_, ?_, hdd⟩
        · have : a.id ≠ x.id := fun e => hxa (by cases x; cases a; simp_all)
          rw [Array.getElem?_set, ite_eq_right this]
          exact hd
        · have : a'.id ≠ x'.id := fun e => hx'a (by cases x'; cases a'; simp_all)
          rw [Array.getElem?_set, ite_eq_right this]
          exact hd'
    | value ty v => simp [stuck_def] at hst
    | chanPayload b cap cl => simp [stuck_def] at hst
    | dead => simp [stuck_def] at hst
  | field b t f => simp [storeMapPayload, stuck_def] at hst
  | index b i => simp [storeMapPayload, stuck_def] at hst

/-! ## Map element assignment -/

/-- What a map's payload read gives on the two sides: no payload on both (a nil map), or the
payload's location renamed, the entries renamed and the counter equal. -/
def MapEntriesRel (π : Renaming) :
    Option (Loc × Array (Nat × GoValue × GoValue) × Nat) →
    Option (Loc × Array (Nat × GoValue × GoValue) × Nat) → Prop
  | none, none => True
  | some (l, es, n), some (l', es', n') =>
      Loc.rename π l = some l' ∧ renameEntries π es.toList = some es'.toList ∧ n' = n
  | _, _ => False

theorem mapEntries_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {m m' : MapValue}
    (hm : renameOptLoc π m.base = some m'.base) :
    Sim (MapEntriesRel π) (mapEntries s m) (mapEntries s' m') := by
  obtain ⟨mb⟩ := m
  obtain ⟨mb'⟩ := m'
  dsimp only at hm
  unfold mapEntries
  cases mb with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hm
    subst hm
    exact Sim.pure trivial
  | some loc =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hm
    obtain ⟨loc', hloc, rfl⟩ := hm
    exact Sim.bind (mapPayload?_sim h hloc) fun p p' hp _ => Sim.pure ⟨hloc, hp.1, hp.2⟩

/-- A commit on the two sides: run on the related stores, it lands on related stores, and
never panics. -/
def CommitRel (π : Renaming) (s s' : Store) (c c' : Commit (Store × AccessTrace)) : Prop :=
  Sim (fun r r' => Store.Rel π r.1 r'.1) (c s) (c' s')

/-- The map write as a commit, on the two sides. -/
theorem commitRel_mapWrite {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {loc loc' : Loc} {es es' : Array (Nat × GoValue × GoValue)} {n : Nat}
    (hl : Loc.rename π loc = some loc') (hes : renameEntries π es.toList = some es'.toList) :
    CommitRel π s s' (fun s => Mem.mapWrite s loc es n) (fun s => Mem.mapWrite s loc' es' n) :=
  ⟨fun r hr => by
      obtain ⟨s₁, tr⟩ := r
      obtain ⟨s₁', tr', hw', hrel'⟩ := Mem.mapWrite_rename h hπ hl hes hr
      exact ⟨(s₁', tr'), hw', hrel'⟩,
    PanicSim.of_noPanic (Mem.mapWrite_noPanic _ _ _ _)⟩

/-- **The map-element assignment's validate phase commutes with an injective renaming**: the
same panics (a nil map, an unhashable key), and a commit that writes the related payload. -/
theorem mapAssignValue_plan_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') (keyTy valueTy : Ty) {b b' k k' v v' : GoValue}
    (hb : GoValue.rename π b = some b') (hk : GoValue.rename π k = some k')
    (hv : GoValue.rename π v = some v') :
    Sim (CommitRel π s s') (mapAssignValue.plan ctx s keyTy valueTy b k v)
      (mapAssignValue.plan ctx s' keyTy valueTy b' k' v') := by
  unfold mapAssignValue.plan
  refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
  refine Sim.bind (normalizeValueForTy_sim keyTy hk) fun key key' hkey _ => ?_
  refine Sim.bind (normalizeValueForTy_sim valueTy hv) fun val val' hval _ => ?_
  refine Sim.bind (mapEntries_sim h hm) fun me me' hme _ => ?_
  cases me with
  | none =>
    cases me' with
    | none => exact Sim.sameError
    | some x => exact hme.elim
  | some x =>
    cases me' with
    | none => exact hme.elim
    | some x' =>
      obtain ⟨loc, entries, n⟩ := x
      obtain ⟨loc', entries', n'⟩ := x'
      obtain ⟨hloc, hes, rfl⟩ := hme
      dsimp only
      refine Sim.bind (mapEntryIndex?_sim hπ keyTy hes hkey true) fun idx idx' hidx _ => ?_
      subst hidx
      cases idx with
      | none =>
        simp only [pure_bind]
        refine Sim.pure (commitRel_mapWrite hπ h hloc ?_)
        simpa only [Array.toList_push] using renameEntries_concat hes hkey hval
      | some i =>
        dsimp only
        cases hget : entries[i]? with
        | none => exact Sim.of_stuck
        | some e =>
          obtain ⟨e', hget', hid, -, -⟩ :=
            (renameEntries_forall2 hes).getElem? i e (by simpa using hget)
          have : entries'[i]? = some e' := by simpa using hget'
          rw [this]
          obtain ⟨ei, ek, ev⟩ := e
          obtain ⟨ei', ek', ev'⟩ := e'
          dsimp only at hid
          subst hid
          simp only [pure_bind]
          refine Sim.pure (commitRel_mapWrite hπ h hloc ?_)
          simpa only [Array.set!, Array.toList_setIfInBounds] using
            renameEntries_set (i := ei') hkey hval hes i

/-! ## The store through a target -/

/-- **An assignment's store commutes with an injective renaming.** Through a variable, a
pointer, a field, an index or a map element: a store that lands on the left lands on the right
with the stores related under the SAME renaming, and the target's own panics — a nil
dereference, an index out of range, an assignment into a nil map, an unhashable key — are the
same panics. -/
theorem storeTarget_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {r r' : TargetRef} {v v' : GoValue}
    (hr : TargetRef.rename π r = some r') (hv : GoValue.rename π v = some v') :
    Sim (fun x x' => Store.Rel π x.1 x'.1) (storeTarget ctx s r v) (storeTarget ctx s' r' v') := by
  unfold storeTarget
  refine Sim.bind (R := CommitRel π s s') ?_ fun c c' hc _ => hc
  unfold storeTarget.plan
  cases r with
  | chain anchor idxs steps =>
    simp only [TargetRef.rename] at hr
    cases ha : GoValue.rename π anchor with
    | none => rw [ha] at hr; cases hr
    | some anchor' =>
      cases hi : renameList π idxs with
      | none => rw [ha, hi] at hr; cases hr
      | some idxs' =>
        rw [ha, hi] at hr
        cases hr
        dsimp only
        refine Sim.bind (resolveChain_sim h steps ha hi) fun a a' haa _ => ?_
        refine Sim.bind (valueAsLoc_sim haa) fun loc loc' hloc _ => ?_
        refine Sim.pure ?_
        exact ⟨fun x hx => by
            obtain ⟨s₁, tr⟩ := x
            obtain ⟨s₁', tr', hst', hrel'⟩ := Mem.storeThrough_rename h hπ hloc hv hx
            exact ⟨(s₁', tr'), hst', hrel'⟩,
          PanicSim.of_noPanic (Mem.storeThrough_noPanic _ _ _)⟩
  | mapElem b k kt vt =>
    simp only [TargetRef.rename] at hr
    cases hb : GoValue.rename π b with
    | none => rw [hb] at hr; cases hr
    | some b' =>
      cases hk : GoValue.rename π k with
      | none => rw [hb, hk] at hr; cases hr
      | some k' =>
        rw [hb, hk] at hr
        cases hr
        exact mapAssignValue_plan_sim hπ h kt vt hb hk hv

end GoLean.GoCore.Machine
