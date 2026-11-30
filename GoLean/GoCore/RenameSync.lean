import GoLean.GoCore.RenameRhs

/-!
# Renaming addresses: the sync operators

[AGENT lane core/symbolic-targets-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `applySyncOp` — `Lock`, `Unlock`, the `RWMutex`
and `WaitGroup` operations, `Once`, the `TryLock` family — commutes with an injective renaming,
both clauses (`applySyncOp_sim`, one statement over the operator).

The frame. A sync operator returns a CONFIGURATION, which holds the environment and the
continuation it was given. Those are not renamed yet (the renaming's action on environments and
continuations belongs to the step level), so the statement is at the SAME environment and
continuation on both sides — the form a consumer running one operator at a time uses, with both
empty. A blocked configuration names the primitive's location, renamed (`SyncCfgRel`).

One exclusion, in the statement: an operator that delivers a result into assignment targets
through the environment — `Once.Do`'s begin, and a `TryLock` with a result target — is covered
only with NO target (`SyncOp.frameFree`); with targets it resolves them through the environment,
which needs the environment renamed.

Not stated: the FATAL throws (`sync: unlock of unlocked mutex` and its kin) are neither a
success nor a recoverable panic, so `Sim` says nothing of them.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

theorem Sim.of_fatal {α α' : Type} {R : α → α' → Prop} {x' : Except Stop α'} {m : String} :
    Sim R (.error (.fatal m) : Except Stop α) x' :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- A sync primitive's state, read on both sides: the same state (it holds no location). -/
theorem syncCell_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {loc loc' : Loc}
    (hl : Loc.rename π loc = some loc') :
    Sim Eq (syncCell ctx s loc) (syncCell ctx s' loc') := by
  unfold syncCell
  refine Sim.bind (loadLoc_sim h hl) fun v v' hv _ => ?_
  cases v with
  | syncData p =>
    simp only [GoValue.rename, Option.some.injEq] at hv
    subst hv
    exact Sim.pure rfl
  | _ => exact Sim.of_stuck

/-- Writing a sync primitive's state: the stores stay related under the same renaming. -/
theorem storeLoc_sync_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {loc loc' : Loc} (hl : Loc.rename π loc = some loc') (p : SyncPrim) :
    Sim (Store.Rel π) (storeLoc ctx s loc (.syncData p)) (storeLoc ctx s' loc' (.syncData p)) :=
  ⟨fun _ hs => storeLoc_rename h hπ hl rfl hs, PanicSim.of_noPanic (storeLoc_noPanic _ _ _)⟩

/-- The configuration a sync operator returns, on the two sides (same environment and
continuation given to both): a blocked configuration at the primitive's renamed location, or the
same configuration. -/
def SyncCfgRel (π : Renaming) : Config → Config → Prop
  | .blockedSync op loc env k, .blockedSync op' loc' env' k' =>
      op' = op ∧ env' = env ∧ k' = k ∧ Loc.rename π loc = some loc'
  | c, c' => c' = c

/-- The sync operators that deliver no result through the environment. -/
def SyncOp.frameFree : SyncOp → Bool
  | .onceBegin _ => false
  | .tryLock ts | .tryRLock ts | .tryWLock ts => ts.isEmpty
  | _ => true

/-- Walk the two sides of a sync arm past the receiver and the cell read. -/
local macro "sync_tail" : tactic => `(tactic|
  repeat' first
    | exact Sim.of_stuck
    | exact Sim.of_fatal
    | exact Sim.of_internal
    | exact Sim.pure ⟨by first | rfl | exact ⟨rfl, rfl, rfl, by assumption⟩, by assumption⟩
    | (refine Sim.bind (storeLoc_sync_sim (by assumption) (by assumption) (by assumption) _)
        fun _ _ _ _ => ?_)
    | split)

/-- The sync operators that take the choice stream nowhere (`applySyncOpCore`), at the same
environment and continuation on both sides. -/
theorem applySyncOpCore_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (env : LocalEnv) (k : Cont) (op : SyncOp) (hop : op.frameFree = true) :
    Sim (fun r r' => SyncCfgRel π r.1 r'.1 ∧ Store.Rel π r.2.1 r'.2.1)
      (applySyncOpCore ctx s op vs env k) (applySyncOpCore ctx s' op vs' env k) := by
  rcases vs with _ | ⟨av, _ | ⟨dv, _ | ⟨x, rest⟩⟩⟩
  · cases renameList_nil_inv hvs
    cases op <;> first
      | (cases hop; done)
      | (simp only [applySyncOpCore]; first | exact Sim.of_stuck | exact Sim.of_internal)
  · obtain ⟨av', r1, rfl, hav, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    cases op <;> first
      | (cases hop; done)
      | (simp only [applySyncOpCore]; first | exact Sim.of_stuck | exact Sim.of_internal)
      | (simp only [applySyncOpCore]
         refine Sim.bind (valueAsLoc_sim hav) fun loc loc' hloc _ => ?_
         refine Sim.bind (syncCell_sim h hloc) fun pre pre' hpre _ => ?_
         subst hpre
         cases pre <;> dsimp only <;> sync_tail)
  · obtain ⟨av', r1, rfl, hav, h1⟩ := renameList_cons_inv hvs
    obtain ⟨dv', r2, rfl, hdv, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    cases op <;> first
      | (cases hop; done)
      | (simp only [applySyncOpCore]; first | exact Sim.of_stuck | exact Sim.of_internal)
      | (simp only [applySyncOpCore]
         refine Sim.bind (valueAsLoc_sim hav) fun loc loc' hloc _ => ?_
         refine Sim.bind (valueAsInt_sim hdv) fun n n' hn _ => ?_
         subst hn
         refine Sim.bind (syncCell_sim h hloc) fun pre pre' hpre _ => ?_
         subst hpre
         cases pre <;> dsimp only <;> sync_tail)
  · cases op <;> first
      | (cases hop; done)
      | (simp only [applySyncOpCore]; first | exact Sim.of_stuck | exact Sim.of_internal)

/-- A TRY head with no result target: the acquisition, or the failure, on both sides. -/
theorem applyTryLock_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {loc loc' : Loc} (hl : Loc.rename π loc = some loc') (op : SyncOp)
    (pre : SyncPrim) (spurious : Bool) (env : LocalEnv) (k : Cont) :
    Sim (fun r r' => SyncCfgRel π r.1 r'.1 ∧ Store.Rel π r.2.1 r'.2.1)
      (applyTryLock ctx s op loc pre spurious [] env k)
      (applyTryLock ctx s' op loc' pre spurious [] env k) := by
  unfold applyTryLock
  dsimp only
  refine Sim.bindSame fun acq _ => ?_
  cases acq with
  | none =>
    simp only [tryDeliver, pure_bind]
    exact Sim.pure ⟨rfl, h⟩
  | some post =>
    dsimp only
    refine Sim.bind (storeLoc_sync_sim hπ h hl post) fun t t' ht _ => ?_
    split
    · simp only [tryDeliver, pure_bind]
      exact Sim.pure ⟨rfl, h⟩
    · simp only [tryDeliver, pure_bind]
      exact Sim.pure ⟨rfl, ht⟩

/-- **Every sync operator that delivers nothing through the environment commutes with an
injective renaming**, at the same environment and continuation on both sides and the same
choice stream: the configuration related (`SyncCfgRel`), the stores related under the same
renaming, the residual stream and the pick records equal; a recoverable panic is the same
panic. Exhaustive over `SyncOp`; the excluded operators are exactly those `SyncOp.frameFree`
rejects (`Once.Do`'s begin, and a TRY head with a result target). -/
theorem applySyncOp_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (ch : Choices) (env : LocalEnv) (k : Cont) (op : SyncOp) (hop : op.frameFree = true) :
    Sim (fun r r' => SyncCfgRel π r.1 r'.1 ∧ Store.Rel π r.2.1 r'.2.1 ∧ r'.2.2.1 = r.2.2.1
        ∧ r'.2.2.2.1 = r.2.2.2.1)
      (applySyncOp ctx s ch op vs env k) (applySyncOp ctx s' ch op vs' env k) := by
  have hcore : op.tryTargets? = none →
      Sim (fun r r' => SyncCfgRel π r.1 r'.1 ∧ Store.Rel π r.2.1 r'.2.1 ∧ r'.2.2.1 = r.2.2.1
          ∧ r'.2.2.2.1 = r.2.2.2.1)
        (applySyncOp ctx s ch op vs env k) (applySyncOp ctx s' ch op vs' env k) := by
    intro hnone
    unfold applySyncOp
    simp only [hnone]
    exact Sim.bind (applySyncOpCore_sim hπ h hvs env k op hop) fun r r' hr _ =>
      Sim.pure ⟨hr.1, hr.2, rfl, rfl⟩
  have htry : ∀ ts, op.tryTargets? = some ts → ts = [] →
      Sim (fun r r' => SyncCfgRel π r.1 r'.1 ∧ Store.Rel π r.2.1 r'.2.1 ∧ r'.2.2.1 = r.2.2.1
          ∧ r'.2.2.2.1 = r.2.2.2.1)
        (applySyncOp ctx s ch op vs env k) (applySyncOp ctx s' ch op vs' env k) := by
    intro ts hts hnil
    subst hnil
    unfold applySyncOp
    simp only [hts]
    rcases vs with _ | ⟨av, _ | ⟨x, rest⟩⟩
    · cases renameList_nil_inv hvs
      exact Sim.of_stuck
    · obtain ⟨av', r1, rfl, hav, h1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv h1
      refine Sim.bind (valueAsLoc_sim hav) fun loc loc' hloc _ => ?_
      refine Sim.bind (syncCell_sim h hloc) fun pre pre' hpre _ => ?_
      subst hpre
      exact Sim.bind (applyTryLock_sim hπ h hloc op pre _ env k) fun r r' hr _ =>
        Sim.pure ⟨hr.1, hr.2, rfl, rfl⟩
    · exact Sim.of_stuck
  cases op with
  | tryLock ts => exact htry ts rfl (by simpa [SyncOp.frameFree] using hop)
  | tryRLock ts => exact htry ts rfl (by simpa [SyncOp.frameFree] using hop)
  | tryWLock ts => exact htry ts rfl (by simpa [SyncOp.frameFree] using hop)
  | lock => exact hcore rfl
  | unlock => exact hcore rfl
  | rlock => exact hcore rfl
  | runlock => exact hcore rfl
  | wlock => exact hcore rfl
  | wunlock => exact hcore rfl
  | wgAdd => exact hcore rfl
  | wgWait => exact hcore rfl
  | onceBegin ts => exact hcore rfl
  | onceComplete => exact hcore rfl

end GoLean.GoCore.Machine
