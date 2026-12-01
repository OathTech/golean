import GoLean.GoCore.DeadCell

/-!
# One machine step preserves well-formedness

[AGENT lane core/symbolic-customer-1201], 2026-12-01 (the raft-proofs session's request).
`stepFn_wf`: a successful `stepFn` step from a well-formed store (`StateWf`: no location in the
heap at or beyond the allocator bound, the heap normal) and a configuration bounded by that
store's allocator (`ConfigWf`) ends in a well-formed store and a configuration bounded by the new
allocator, and the allocator never moves down. `stepFn_machineWf` is the bundled form,
`ExecutionStatement.Prefix.machineWf` the run-level corollary; the fuel drivers
(`runConfig_wf`, `execStmtLoop_wf`, `stepFnIter_wf`, `runInitConfig_wf`), the package
initialiser (`runPkgInitM_wf`) and the global seeding (`seedGlobals_wf`,
`seedGlobals_wf_empty`) follow.

The theorem is the retired `step_preserves_wf_loc` (tag `relational/last-main-2026-10-20`,
stated there over the inductive step relation), re-proved over the executable step: `stepFn`
is swept one `Config` constructor at a time (`stepFn_wf_exec`, `_evalE`, `_retV`, `_next`,
`_signal`, `_panicking`, the four blocked forms), its helper functions each by their own lemma
(`stepFrameExit_wf`, `stepUnseqEnter_wf`, `stepUnseqNext_wf`, `stepUnseqValue_wf`,
`stepPanicStop_wf`, `stepRetOther_wf`, `stepNextOther_wf`), composing `StateWf.lean`'s
per-operation preservation lemmas. Every arm of `stepFn` is covered; nothing is assumed.

Method: the walker `wfw` splits an `Except Stop` program down to its `pure` leaves, keeping
each bind's equation in the context (`Post.bind_eq`); a delivery (`deliverS`/`deliverV`) is
split into its value side, with the composed apply's equation, and its panic side
(`deliverS_post`, `deliverV_post`, `deliverV_enter_post`). A leaf whose step leaves the store
alone is arithmetic over the `locSup` definitions (`wf_same`); a leaf whose step ran an
operator first takes that operator's `_wf` lemma. Program text holds no location
(`Stmt.locSup_eq_zero`, `Expr.locSup_eq_zero`), so the statement and expression parts of every
bound simplify to zero. The tactics are proof search only: every theorem they close is checked
by the kernel as usual.
-/

namespace GoLean.GoCore

open GoLean

/-- A bind, keeping the first computation's equation. -/
theorem Post.bind_eq {α β : Type} {x : Except Stop α} {k : α → Except Stop β} {R : β → Prop}
    (hk : ∀ a, x = .ok a → Post (k a) R) : Post (x >>= k) R := by
  intro b hb
  cases x with
  | error e => cases hb
  | ok a => exact hk a rfl b hb

namespace Machine

variable {ctx : ProgramCtx}

/-! ## Program text holds no location: the list forms the step's bounds mention -/

theorem stmtListSup_eq_zero (l : List Stmt) : stmtListSup l = 0 := Stmt.locSup_eq_zero_all.2.2.2 l
theorem optStmtSup_eq_zero (o : Option Stmt) : optStmtSup o = 0 := Stmt.locSup_eq_zero_all.2.1 o
theorem selectClausesSup_eq_zero (l : List (SelectClauseHead × Stmt)) : selectClausesSup l = 0 :=
  Stmt.locSup_eq_zero_all.2.2.1 l

theorem targetPlansSup_eq_zero : ∀ l : List (TargetShape × List Expr), targetPlansSup l = 0
  | [] => rfl
  | (_, ops) :: rest => by
    simp only [targetPlansSup, exprListSup_eq_zero, targetPlansSup_eq_zero rest, Nat.max_self]

theorem chanStOpSup_eq_zero (op : ChanStOp) : chanStOpSup op = 0 := by
  cases op <;> simp only [chanStOpSup, assigneeListSup_eq_zero]

theorem syncOpSup_eq_zero (op : SyncOp) : syncOpSup op = 0 := by
  cases op <;> simp only [syncOpSup, assigneeListSup_eq_zero]

theorem atomicOpSup_eq_zero (op : AtomicOp) : atomicOpSup op = 0 := assigneeListSup_eq_zero _

theorem unseqTargetsSup_append : ∀ {a b : List (VarId × TargetRef)},
    unseqTargetsSup (a ++ b) = max (unseqTargetsSup a) (unseqTargetsSup b)
  | [], b => by simp only [List.nil_append, unseqTargetsSup, Nat.zero_max]
  | (_, r) :: a, b => by
    simp only [List.cons_append, unseqTargetsSup, unseqTargetsSup_append (a := a) (b := b),
      Nat.max_assoc]

/-! ## The step's postcondition and the deliveries -/

variable (ctx) in
/-- What `stepFn_wf` says of a step's result, as a postcondition on the tuple `stepFn` returns. -/
abbrev WfPost (s : Store) (r : Config × Store × Choices × StepLabel) : Prop :=
  StateWf ctx r.2.1 ∧ ConfigWf r.2.1.nextAddr r.1 ∧ s.nextAddr ≤ r.2.1.nextAddr

/-- A `deliverS` of a classified apply: the value side with the apply's equation, or the panic
delivered over the untouched store. -/
theorem deliverS_post {α : Type} {x : Except Stop α} {r : Result α} {s : Store} {k : Cont}
    {ch : Choices} {next : α → Config × Store × Choices × StepLabel} {chain : List PanicEntry}
    {P : Config × Store × Choices × StepLabel → Prop}
    (hr : toResult x = .ok r)
    (hok : ∀ a, x = .ok a → Post (pure (next a)) P)
    (hpanic : ∀ msg, P (.panicking (chain ++ [panicEntry msg]) k, s, ch, ⟨[], [], []⟩)) :
    P (deliverS s k ch next r chain) := by
  rcases toResult_cases hr with ⟨a, rfl, hx⟩ | ⟨msg, rfl, -⟩
  · exact hok a hx _ rfl
  · exact hpanic msg

/-- A `deliverV` of a classified validate phase: the value side with the COMPOSED apply's
equation (plan, then the commit on the store), or the panic over the untouched store. -/
theorem deliverV_post {α : Type} {plan : Except Stop (Commit α)} {r : Result (Commit α)}
    {s : Store} {k : Cont} {ch : Choices} {next : α → Config × Store × Choices × StepLabel}
    {chain : List PanicEntry} {ps : List PickRecord}
    {P : Config × Store × Choices × StepLabel → Prop}
    (hr : toResult plan = .ok r)
    (hok : ∀ a, (do let c ← plan; c s) = .ok a → Post (pure (next a)) P)
    (hpanic : ∀ msg, P (.panicking (chain ++ [panicEntry msg]) k, s, ch, ⟨[], ps, []⟩)) :
    Post (deliverV s k ch next r chain ps) P := by
  rcases toResult_cases hr with ⟨c, rfl, hx⟩ | ⟨msg, rfl, -⟩
  · intro out hout
    obtain ⟨a, hcs, rfl⟩ := deliverV_ok_inv hout
    exact hok a (bind_eq_ok.mpr ⟨c, hx, hcs⟩) _ rfl
  · intro out hout
    cases hout
    exact hpanic msg

/-- A `deliverV` of the frame-entry funnel: the entry's equation, or the entry panic. -/
theorem deliverV_enter_post {s : Store} {fid : FuncId} {args : List GoValue} {ch : Choices}
    {rc : Result (Commit (Entry × Store × AccessTrace)) × Choices × List PickRecord} {k : Cont}
    {next : Entry × Store × AccessTrace → Config × Store × Choices × StepLabel}
    {chain : List PanicEntry} {P : Config × Store × Choices × StepLabel → Prop}
    (hr : enterFramePickV ctx s fid args ch = .ok rc)
    (hok : ∀ a, enterFrame ctx s fid args = .ok a → Post (pure (next a)) P)
    (hpanic : ∀ msg, P (.panicking (chain ++ [panicEntry msg]) k, s, rc.2.1, ⟨[], rc.2.2, []⟩)) :
    Post (deliverV s k rc.2.1 next rc.1 chain rc.2.2) P := by
  obtain ⟨r, ch', ps⟩ := rc
  rcases enterFramePickV_cases hr with ⟨c, rfl, hx, -, -⟩ | ⟨msg, rfl, -, -, -⟩
  · intro out hout
    obtain ⟨a, hcs, rfl⟩ := deliverV_ok_inv hout
    exact hok a (by unfold enterFrame; exact bind_eq_ok.mpr ⟨c, hx, hcs⟩) _ rfl
  · intro out hout
    cases hout
    exact hpanic _

/-! ## The tactics -/

/-- One step of the walker. -/
syntax "wfw_step" : tactic
/-- The walker: split an `Except Stop` program down to its `pure` leaves, keeping every bind's
equation in the context; a delivery is split into its value side and its panic side. -/
syntax "wfw" : tactic
macro_rules
  | `(tactic| wfw_step) => `(tactic| first
      | exact Post.error
      | exact Post.throw
      | exact Post.stuck
      | exact Post.panic
      | exact Post.unsupported
      | (refine Post.pure (deliverS_post ‹toResult _ = .ok _› ?_ ?_) <;> intro _ <;> try intro _)
      | (refine deliverV_post ‹toResult _ = .ok _› ?_ ?_ <;> intro _ <;> try intro _)
      | (refine deliverV_enter_post ‹enterFramePickV _ _ _ _ _ = .ok _› ?_ ?_ <;> intro _ <;>
          try intro _)
      | refine Post.pure ?_
      | refine Post.ok ?_
      | (refine Post.bind_eq ?_; intro _ _)
      | (show Post _ _; dsimp only)
      | (show Post _ _; split))
macro_rules
  | `(tactic| wfw) => `(tactic| repeat' wfw_step)

/-- Unfold the `locSup` bounds at the given locations (program text's parts to zero). -/
macro "wf_simp" " at " loc:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [ConfigWf, Config.locSup, Cont.locSup,
      Stmt.locSup_eq_zero, Expr.locSup_eq_zero, exprListSup_eq_zero, optExprSup_eq_zero,
      assigneeListSup_eq_zero, UnseqGraph.locSup_eq_zero, stmtListSup_eq_zero,
      optStmtSup_eq_zero, selectClausesSup_eq_zero, targetPlansSup_eq_zero, chanStOpSup_eq_zero,
      syncOpSup_eq_zero, atomicOpSup_eq_zero,
      GoValue.locSup, optLocSup, panicChainSup, goValueListSup, locListSup, deferListSup,
      evClausesSup, unseqTargetsSup, unseqTargetsSup_append,
      goValueListSup_append, locListSup_append, panicChainSup_append, goValueListSup_reverse,
      panicChainSup_preprintDrop, targetRefListSup, targetRefListSup_append,
      LocalEnv.locSup, Scope.locSup, LocalEnv.pushScope_locSup,
      runtimeErrorValue_locSup, panicEntry_locSup, panicEntryOf,
      Nat.max_le, Nat.zero_max, Nat.max_zero, Nat.zero_le, true_and, and_true] at $loc)

/-- Close an arithmetic goal from the configuration's bound `hc` and the context. -/
macro "wf_arith " hc:ident : tactic =>
  `(tactic| (wf_simp at $hc:ident ⊢ <;> (intros; omega)))

/-- The bounds the walk's equations give, pushed into the goal as antecedents. -/
macro "wf_facts" : tactic => `(tactic| (
  try (have hf := LocalEnv.lookup_locSup ‹LocalEnv.lookup _ _ = some _›; revert hf)
  try (have hf := loadLoc_locSup (Mem.loadFor_eq (loadBindingFor_ok _ ‹Mem.loadBindingFor _ _ _ _ = .ok _›)).1; revert hf)
  try (have hf := loadLoc_locSup (Mem.load_eq (loadBinding_ok _ ‹Mem.loadBinding _ _ _ = .ok _›)).1; revert hf)
  try (have hf := pushDefer_locSup ‹pushDefer _ _ = some _›; revert hf)
  try (have hf := panicPassthrough_locSup ‹panicPassthrough _ = some _›; revert hf)
  try (have hf := completeTargetRef_locSup ‹completeTargetRef _ _ = some _›; revert hf)
  try (have hf := mapRangeStartSets_locSup ‹mapRangeStartSets _ _ = .ok _›; revert hf)
  try (have hf := loadResults_locSup ‹loadResults _ _ _ = .ok _›; revert hf)
  try (have hf := signalStep_locSup ‹signalStep _ _ = some _›; revert hf)
  try (have hf := applyRhsOp_locSup ‹applyRhsOp _ _ _ _ = .ok _›; revert hf)
  try (have hf := preprintDispatch_locSup ‹preprintDispatch _ _ _ = .ok _›; revert hf)))

/-- A leaf whose step leaves the store alone. -/
macro "wf_same " hs:ident hc:ident : tactic => `(tactic| (
  refine ⟨$hs, ?_, Nat.le_refl _⟩
  wf_facts
  wf_arith $hc))

/-- A leaf whose step ran an operator: `w1` is the new store's well-formedness, `w2` the
allocator's growth. -/
macro "wf_op " w1:ident w2:ident hc:ident : tactic => `(tactic| (
  refine ⟨$w1, ?_, $w2⟩
  wf_facts
  wf_arith $hc))

/-! ## The frame-entry leaves -/

/-- A CALL position's entry: the frame entered, the configuration `Entry.callConfig`. -/
theorem enter_call_leaf {s : Store} {fid : FuncId} {args : List GoValue}
    {a : Entry × Store × AccessTrace} {plans : List (TargetShape × List Expr)} {env : LocalEnv}
    {k : Cont} {ch' : Choices} {l : StepLabel}
    (hs : StateWf ctx s) (h : enterFrame ctx s fid args = .ok a)
    (hargs : goValueListSup args ≤ s.nextAddr) (henv : LocalEnv.locSup env ≤ s.nextAddr)
    (hk : Cont.locSup k ≤ s.nextAddr) :
    WfPost ctx s (a.1.callConfig plans env k, a.2.1, ch', l) := by
  obtain ⟨w1, w2, w3⟩ := enterFrame_wf hs hargs h
  refine ⟨w1, ?_, w2⟩
  exact Entry.callConfig_bounded w3 (by rw [targetPlansSup_eq_zero]; exact Nat.zero_le _)
    (Nat.le_trans henv w2) (Nat.le_trans hk w2)

/-- A DRAIN position's entry: the frame entered on the barrier, or the call re-queued. -/
theorem enter_drain_leaf {s : Store} {fid : FuncId} {args : List GoValue}
    {a : Entry × Store × AccessTrace} {barrier : Cont} {requeue : GoValue → Config}
    {ch' : Choices} {l : StepLabel}
    (hs : StateWf ctx s) (h : enterFrame ctx s fid args = .ok a)
    (hargs : goValueListSup args ≤ s.nextAddr) (hb : Cont.locSup barrier ≤ s.nextAddr)
    (hreq : ∀ n, s.nextAddr ≤ n → ∀ cv, GoValue.locSup cv ≤ n → Config.locSup (requeue cv) ≤ n) :
    WfPost ctx s (a.1.drainConfig barrier requeue, a.2.1, ch', l) := by
  obtain ⟨w1, w2, w3⟩ := enterFrame_wf hs hargs h
  refine ⟨w1, ?_, w2⟩
  exact Entry.drainConfig_bounded w3 (Nat.le_trans hb w2) (hreq _ w2)

/-! ## The helper functions -/

theorem stepFrameExit_wf {s : Store} {ch : Choices} {targets : List (TargetShape × List Expr)}
    {tenv : LocalEnv} {results : List Loc} {ds : List (GoValue × List GoValue)} {k' : Cont}
    {fr : FuncId} (hs : StateWf ctx s)
    (hc : ConfigWf s.nextAddr (.next (.frame targets tenv results ds k' fr))) :
    Post (stepFrameExit ctx s targets tenv results ds k' fr ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepFrameExit
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  have he := ‹enterFrame _ _ _ _ = .ok _›
  refine enter_drain_leaf hs he (by wf_arith hc) (by wf_arith hc) ?_
  intro n hn cv hcv
  wf_arith hc

theorem stepUnseqEnter_wf {s : Store} {ch : Choices} {g : UnseqGraph} {thenB : Stmt}
    {env : LocalEnv} {k : Cont} (hs : StateWf ctx s)
    (hc : ConfigWf s.nextAddr (.exec (.unseq g thenB) env k)) :
    Post (stepUnseqEnter ctx s g thenB env k ch) (WfPost ctx s) := by
  unfold stepUnseqEnter
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  obtain ⟨w1, w2, w3⟩ := allocDecls_wf ‹allocDecls _ _ _ _ = .ok _› hs
    (by rw [LocalEnv.pushScope_locSup]; wf_arith hc)
  subst ‹_ = env›
  wf_op w1 w2 hc

theorem stepUnseqNext_wf {s : Store} {ch : Choices} {g : UnseqGraph} {thenB : Stmt}
    {st : List UnseqStatus} {tg : List (VarId × TargetRef)} {env : LocalEnv} {ph : UnseqPhase}
    {k : Cont} (hs : StateWf ctx s)
    (hc : ConfigWf s.nextAddr (.next (.unseqK g thenB st tg env ph k))) :
    Post (stepUnseqNext ctx s g thenB st tg env ph k ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepUnseqNext
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- the completion: the phase-2 store plan
    obtain ⟨p1, p2⟩ := unseqStorePlan_locSup ‹unseqStorePlan _ _ _ _ _ = .ok _›
    wf_same hs hc
  · -- a checked load into its binder cell
    have he := ‹_ >>= _ = Except.ok _›
    obtain ⟨⟨w1, w2⟩, -⟩ := unseqLoad_pres hs (by wf_arith hc) he
    wf_op w1 w2 hc
  · -- a target plan frozen into the table
    have hr := unseqTargetPlan_locSup ‹unseqTargetPlan _ _ _ _ = .ok _›
    wf_same hs hc
  · -- a guard
    have he := ‹unseqGuard _ _ _ _ _ _ _ _ _ = .ok _›
    obtain ⟨⟨w1, w2⟩, -⟩ := unseqGuard_pres hs (by wf_arith hc) he
    wf_op w1 w2 hc

theorem stepUnseqValue_wf {s : Store} {ch : Choices} {v : GoValue} {g : UnseqGraph}
    {thenB : Stmt} {st : List UnseqStatus} {tg : List (VarId × TargetRef)} {env : LocalEnv}
    {ph : UnseqPhase} {k : Cont} (hs : StateWf ctx s)
    (hc : ConfigWf s.nextAddr (.retV v (.unseqK g thenB st tg env ph k))) :
    Post (stepUnseqValue ctx s v g thenB st tg env ph k ch) (WfPost ctx s) := by
  unfold stepUnseqValue
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  have hl := unseqCellLoc_locSup ‹unseqCellLoc _ _ = .ok _›
  have he := ‹Mem.store _ _ _ _ = .ok _›
  obtain ⟨w1, w2⟩ := Mem.store_pres hs (by wf_arith hc) (by wf_arith hc) he
  wf_op w1 w2 hc

theorem stepPanicStop_wf {s : Store} {ch : Choices} {first : PanicEntry} {rest : List PanicEntry}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.panicking (first :: rest) .stop)) :
    Post (stepPanicStop ctx s first rest ch) (WfPost ctx s) := by
  unfold stepPanicStop
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- the decision: the entry re-marked in place
    have hsplit := splitNewestUnsettled?_eq ‹splitNewestUnsettled? _ = some _›
    rw [hsplit] at hc
    wf_same hs hc
  · -- the collision draw: the chain collapsed, or the preprint frame built
    have hsplit := splitNewestUnsettled?_eq ‹splitNewestUnsettled? _ = some _›
    rw [hsplit] at hc
    refine ⟨hs, ?_, Nat.le_refl _⟩
    dsimp only
    split <;> wf_arith hc

theorem stepRetOther_wf {s : Store} {ch : Choices} {v : GoValue} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.retV v k)) :
    Post (stepRetOther s v k ch) (WfPost ctx s) := by
  unfold stepRetOther
  wfw
  all_goals first | (wf_same hs hc; done) | skip

theorem stepNextOther_wf {s : Store} {ch : Choices} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.next k)) :
    Post (stepNextOther ctx s k ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepNextOther
  wfw
  all_goals first | (wf_same hs hc; done) | skip

/-! ## `stepFn`, one `Config` constructor at a time -/

theorem stepFn_wf_evalE {s : Store} {ch : Choices} {e : Expr} {env : LocalEnv} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.evalE e env k)) :
    Post (stepFn ctx s (.evalE e env k) ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- a global's address: the cell exists, so its index is below the allocator
    refine ⟨hs, ?_, Nat.le_refl _⟩
    have hna : s.nextAddr = s.heap.size := rfl
    simp only [ConfigWf, Config.locSup, GoValue.locSup, Loc.locSup, Loc.rootBase,
      Nat.max_le] at hc ⊢
    omega
  · -- `recover()`
    obtain ⟨r1, r2⟩ := recoverResult_locSup (k := k) (v := (recoverResult k).1)
      (k' := (recoverResult k).2) rfl
    wf_same hs hc
  · -- a nullary strict operator
    obtain ⟨w1, w2, w3⟩ := applyStrictOp_wf hs (Nat.zero_le _)
      ‹applyStrictOp _ _ _ _ _ = .ok _›
    wf_op w1 w2 hc

theorem stepFn_wf_signal {s : Store} {ch : Choices} {sg : Signal} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.signal sg k)) :
    Post (stepFn ctx s (.signal sg k) ch) (WfPost ctx s) := by
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  exact stepFrameExit_wf hs hc

theorem stepFn_wf_panicking {s : Store} {ch : Choices} {chain : List PanicEntry} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.panicking chain k)) :
    Post (stepFn ctx s (.panicking chain k) ch) (WfPost ctx s) := by
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- a deferred call drained on the panic path
    have he := ‹enterFrame _ _ _ _ = .ok _›
    refine enter_drain_leaf hs he (by wf_arith hc) (by wf_arith hc) ?_
    intro n hn cv hcv
    wf_arith hc
  · -- the probe's draw: defer, or raise
    refine ⟨hs, ?_, Nat.le_refl _⟩
    dsimp only
    split <;> wf_arith hc
  · exact stepPanicStop_wf hs hc

theorem stepFn_wf_exec {s : Store} {ch : Choices} {stmt : Stmt} {env : LocalEnv} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.exec stmt env k)) :
    Post (stepFn ctx s (.exec stmt env k) ch) (WfPost ctx s) := by
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- a statement sequence
    refine ⟨hs, Nat.le_trans seqCont_locSup ?_, Nat.le_refl _⟩
    wf_arith hc
  · -- a block: its declarations' cells
    obtain ⟨w1, w2, w3⟩ := allocDecls_wf ‹allocDecls _ _ _ _ = .ok _› hs
      (by rw [LocalEnv.pushScope_locSup]; wf_arith hc)
    wf_op w1 w2 hc
  · -- a call with no arguments: the frame entered
    have he := ‹enterFrame _ _ _ _ = .ok _›
    exact enter_call_leaf hs he (Nat.zero_le _) (by wf_arith hc) (by wf_arith hc)
  · exact stepUnseqEnter_wf hs hc

theorem stepFn_wf_retV {s : Store} {ch : Choices} {v : GoValue} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.retV v k)) :
    Post (stepFn ctx s (.retV v k) ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · -- a strict operator applied
    have he := ‹applyStrictOpPick _ _ _ _ _ _ = .ok _›
    obtain ⟨w1, w2, w3⟩ := applyStrictOpPick_wf hs (by wf_arith hc) he
    wf_op w1 w2 hc
  · -- a call's last argument: the frame entered
    have he := ‹enterFrame _ _ _ _ = .ok _›
    exact enter_call_leaf hs he (by wf_arith hc) (by wf_arith hc) (by wf_arith hc)
  · -- a wide statement operator applied
    have he := ‹_ >>= _ = Except.ok _›
    obtain ⟨w1, w2⟩ := applyStmtOp_wf hs (by wf_arith hc) he
    wf_op w1 w2 hc
  · -- a value call with no arguments
    have he := ‹enterFrame _ _ _ _ = .ok _›
    exact enter_call_leaf hs he (by wf_arith hc) (by wf_arith hc) (by wf_arith hc)
  · -- a value call's last argument
    have he := ‹enterFrame _ _ _ _ = .ok _›
    exact enter_call_leaf hs he (by wf_arith hc) (by wf_arith hc) (by wf_arith hc)
  · -- the raise
    have hp := panicPayload_locSup (v := v)
    wf_same hs hc
  · -- a channel operation
    have he := ‹applyChanOp _ _ _ _ _ _ = .ok _›
    exact applyChanOp_wf hs (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) he
  · -- a select
    have he := ‹applySelect _ _ _ _ _ _ _ _ = .ok _›
    exact applySelect_wf hs (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) (by wf_arith hc)
      (by wf_arith hc) he
  · -- a sync operation
    have he := ‹applySyncOp _ _ _ _ _ _ _ = .ok _›
    exact applySyncOp_wf hs (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) he
  · -- an atomic operation
    have he := ‹applyAtomicOp _ _ _ _ _ _ = .ok _›
    exact applyAtomicOp_wf hs (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) (by wf_arith hc) he
  · exact stepUnseqValue_wf hs hc
  · exact stepRetOther_wf hs hc

theorem stepFn_wf_next {s : Store} {ch : Choices} {k : Cont}
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr (.next k)) :
    Post (stepFn ctx s (.next k) ch) (WfPost ctx s) := by
  have hheap := hs.heap_le
  unfold stepFn
  wfw
  all_goals first | (wf_same hs hc; done) | skip
  · exact stepFrameExit_wf hs hc
  · -- a map iteration: the picked entry bound to the loop variables
    have hentb := Nat.le_trans
      (mapIterCandidates_locSup ‹mapIterCandidates _ _ _ _ _ _ = .ok _›) hheap
    have hkb := Nat.le_trans (goValueEntriesSup_mem (List.mem_of_getElem?
      (by rw [Array.getElem?_toList]; assumption))) hentb
    simp only [Nat.max_le] at hkb
    have he := ‹bindIterVars _ _ _ _ _ _ _ _ _ = .ok _›
    obtain ⟨w1, w2, w3⟩ := bindIterVars_wf hs
      (by rw [LocalEnv.pushScope_locSup]; wf_arith hc) hkb.1 hkb.2 he
    wf_op w1 w2 hc
  · -- one phase-2 store
    have he := ‹_ >>= _ = Except.ok _›
    obtain ⟨w1, w2⟩ := storeTarget_pres hs (by wf_arith hc) (by wf_arith hc) he
    wf_op w1 w2 hc
  · exact stepUnseqNext_wf hs hc
  · exact stepNextOther_wf hs hc

theorem stepFn_wf_blockedSend {s : Store} {ch : Choices} {c : Option Loc} {v : GoValue}
    {k : Cont} : Post (stepFn ctx s (.blockedSend c v k) ch) (WfPost ctx s) := by
  unfold stepFn; wfw

theorem stepFn_wf_blockedRecv {s : Store} {ch : Choices} {c : Option Loc}
    {targets : List Assignee} {elem : Ty} {env : LocalEnv} {k : Cont} :
    Post (stepFn ctx s (.blockedRecv c targets elem env k) ch) (WfPost ctx s) := by
  unfold stepFn; wfw

theorem stepFn_wf_blockedSelect {s : Store} {ch : Choices} {clauses : List EvClause}
    {env : LocalEnv} {k : Cont} :
    Post (stepFn ctx s (.blockedSelect clauses env k) ch) (WfPost ctx s) := by
  unfold stepFn; wfw

theorem stepFn_wf_blockedSync {s : Store} {ch : Choices} {op : SyncOp} {loc : Loc}
    {env : LocalEnv} {k : Cont} :
    Post (stepFn ctx s (.blockedSync op loc env k) ch) (WfPost ctx s) := by
  unfold stepFn; wfw

/-- `stepFn_wf` as a postcondition. -/
theorem stepFn_wf_post {s : Store} {c : Config} {ch : Choices} (hs : StateWf ctx s)
    (hc : ConfigWf s.nextAddr c) : Post (stepFn ctx s c ch) (WfPost ctx s) := by
  cases c with
  | exec => exact stepFn_wf_exec hs hc
  | evalE => exact stepFn_wf_evalE hs hc
  | retV => exact stepFn_wf_retV hs hc
  | next => exact stepFn_wf_next hs hc
  | signal => exact stepFn_wf_signal hs hc
  | panicking => exact stepFn_wf_panicking hs hc
  | blockedSend => exact stepFn_wf_blockedSend
  | blockedRecv => exact stepFn_wf_blockedRecv
  | blockedSelect => exact stepFn_wf_blockedSelect
  | blockedSync => exact stepFn_wf_blockedSync

/-- One machine step keeps the store and the configuration location-bounded and the heap normal,
and never lowers the allocator bound. -/
theorem stepFn_wf {s : Store} {c : Config} {ch : Choices} {c' : Config} {s' : Store}
    {ch' : Choices} {l : StepLabel} (h : stepFn ctx s c ch = .ok (c', s', ch', l))
    (hs : StateWf ctx s) (hc : ConfigWf s.nextAddr c) :
    StateWf ctx s' ∧ ConfigWf s'.nextAddr c' ∧ s.nextAddr ≤ s'.nextAddr :=
  stepFn_wf_post hs hc _ h

/-- One machine step preserves the bundled invariant. -/
theorem stepFn_machineWf {s : Store} {c : Config} {ch : Choices} {c' : Config} {s' : Store}
    {ch' : Choices} {l : StepLabel} (h : stepFn ctx s c ch = .ok (c', s', ch', l))
    (hwf : MachineWf ctx s c) : MachineWf ctx s' c' :=
  let ⟨w1, w2, _⟩ := stepFn_wf h hwf.1 hwf.2
  ⟨w1, w2⟩

/-! ## The drivers, the package initialiser and the global seeding

`stepFn_wf` lifted to the fuel drivers (`runConfig`, `execStmtLoop`, `stepFnIter`,
`runInitConfig`), the package initialiser (`runPkgInitM`, whose entry configuration holds no
location) and the global seeding (`seedGlobals`: each global's zero value holds no location).
From a well-formed store — and, where a configuration is an argument, one bounded by that
store's allocator — the returned store is well-formed and its allocator is no lower. -/

theorem runConfig_wf : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    StateWf ctx s → ConfigWf s.nextAddr c →
    Post (runConfig ctx fuel s c ch) fun r => StateWf ctx r.1 ∧ s.nextAddr ≤ r.1.nextAddr
  | fuel, s, c, ch, hs, hc => by
    unfold runConfig
    split
    · exact Post.pure ⟨hs, Nat.le_refl _⟩
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · rename_i fuel'
        refine Post.bind (stepFn_wf_post hs hc) fun a ha => ?_
        exact Post.mono (runConfig_wf (fuel := fuel') ha.1 ha.2.1) fun r hr =>
          ⟨hr.1, Nat.le_trans ha.2.2 hr.2⟩

theorem execStmtLoop_wf : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    StateWf ctx s → ConfigWf s.nextAddr c →
    Post (execStmtLoop ctx fuel s c ch) fun r => StateWf ctx r.1 ∧ s.nextAddr ≤ r.1.nextAddr
  | fuel, s, c, ch, hs, hc => by
    unfold execStmtLoop
    split
    · exact Post.pure ⟨hs, Nat.le_refl _⟩
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · rename_i fuel'
        refine Post.bind (stepFn_wf_post hs hc) fun a ha => ?_
        exact Post.mono (execStmtLoop_wf (fuel := fuel') ha.1 ha.2.1) fun r hr =>
          ⟨hr.1, Nat.le_trans ha.2.2 hr.2⟩

theorem stepFnIter_wf : ∀ {n : Nat} {s : Store} {c : Config} {ch : Choices},
    StateWf ctx s → ConfigWf s.nextAddr c →
    Post (stepFnIter ctx n s c ch) fun r =>
      StateWf ctx r.2.1 ∧ ConfigWf r.2.1.nextAddr r.1 ∧ s.nextAddr ≤ r.2.1.nextAddr
  | 0, s, c, ch, hs, hc => by unfold stepFnIter; exact Post.ok ⟨hs, hc, Nat.le_refl _⟩
  | n + 1, s, c, ch, hs, hc => by
    unfold stepFnIter
    refine Post.bind (stepFn_wf_post hs hc) fun a ha => ?_
    exact Post.mono (stepFnIter_wf (n := n) ha.1 ha.2.1) fun r hr =>
      ⟨hr.1, hr.2.1, Nat.le_trans ha.2.2 hr.2.2⟩

theorem runInitConfig_wf : ∀ {fuel : Nat} {s : Store} {c : Config} {ch : Choices},
    StateWf ctx s → ConfigWf s.nextAddr c →
    Post (runInitConfig ctx fuel s c ch) fun r => StateWf ctx r.1 ∧ s.nextAddr ≤ r.1.nextAddr
  | fuel, s, c, ch, hs, hc => by
    unfold runInitConfig
    split
    · exact Post.pure ⟨hs, Nat.le_refl _⟩
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · split
      · exact Post.throw
      · split
        · exact Post.throw
        · rename_i fuel'
          refine Post.bind (stepFn_wf_post hs hc) fun a ha => ?_
          exact Post.mono (runInitConfig_wf (fuel := fuel') ha.1 ha.2.1) fun r hr =>
            ⟨hr.1, Nat.le_trans ha.2.2 hr.2⟩

theorem runPkgInitM_wf {fuel : Nat} {s : Store} {ch : Choices} (hs : StateWf ctx s) :
    Post (runPkgInitM ctx fuel s ch) fun r => StateWf ctx r.1 ∧ s.nextAddr ≤ r.1.nextAddr := by
  unfold runPkgInitM
  split
  · exact Post.pure ⟨hs, Nat.le_refl _⟩
  · dsimp only
    split
    · exact Post.error
    · split
      · rename_i r heq
        refine Post.pure (runInitConfig_wf hs ?_ _ heq)
        simp only [ConfigWf, Config.locSup, Cont.locSup, Stmt.locSup_eq_zero, LocalEnv.locSup,
          targetPlansSup, locListSup, deferListSup, Nat.max_self, Nat.zero_le]
      · exact Post.throw

/-- The empty store is well-formed. -/
theorem StateWf.empty : StateWf ctx ({} : Store) := by
  refine ⟨?_, ?_⟩
  · simp [Store.locSup, Heap.locSup, heapCellsSup, Store.nextAddr]
  · simp [HeapNormal, Heap.normalB]

/-- Seeding the globals keeps the store well-formed. (`seedGlobals` refuses any store but a
fresh one, so the hypothesis is met at `StateWf.empty`: `seedGlobals_wf_empty`.) -/
theorem seedGlobals_wf {s : Store} {globals : Array GlobalDef} (hs : StateWf ctx s) :
    Post (seedGlobals ctx s globals) (StateWf ctx) := by
  unfold seedGlobals
  split
  · exact Post.error
  · refine Post.bind (Q := fun st => StateWf ctx st.1) (Post.forIn_array hs ?_)
      fun st hst => Post.pure hst
    intro g st hst
    wfw
    all_goals first
      | exact hst
      | (have hv := defaultValue_locSup ‹defaultValue _ _ = .ok _›
         have ha := ‹Store.alloc _ _ _ _ = .ok _›
         exact (alloc_wf hst (by rw [hv]; exact Nat.zero_le _) ha).1)

/-- The store the global seeding returns from the empty store is well-formed. -/
theorem seedGlobals_wf_empty {globals : Array GlobalDef} :
    Post (seedGlobals ctx {} globals) (StateWf ctx) :=
  seedGlobals_wf StateWf.empty

end Machine

/-- **Every run preserves well-formedness**: `MachineWf` holds at the end of every labelled
prefix that starts in it. -/
theorem ExecutionStatement.Prefix.machineWf {ctx : ProgramCtx} {n : Nat} {s sf : Store}
    {c cf : Machine.Config} {ch chf : Choices} {ls : List StepLabel}
    (hp : ExecutionStatement.Prefix ctx n s c ch ls sf cf chf) :
    Machine.MachineWf ctx s c → Machine.MachineWf ctx sf cf := by
  induction hp with
  | done => exact id
  | step hs _ ih => exact fun h => ih (Machine.stepFn_machineWf hs h)

end GoLean.GoCore
