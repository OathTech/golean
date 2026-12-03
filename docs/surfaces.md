# What GoLean offers beyond the interpreter, who uses each part, and why it is kept

A living document. Written 2026-12-01 ([AGENT] lane `gate/coherence-1201`; the owner asked that
every surface beyond the interpreter and its differential corpus be either documented with its
consumer or retired, and delegated the pass — backlog row 68). Edit it in place when a consumer
appears, moves its pin or stops using something; when a surface is retired, move its row to §6
and add the entry to `docs/ARCHIVE.md`.

The product is the interpreter (`GoLean/GoCore/` — `stepFn` and its drivers), the native
frontend lowering, and the differential corpus that validates them (`CLAUDE.md`, «The trusted
surface»). Everything below is offered ON TOP of that. None of it is run by the machine, except
where a row says «executable».

## 1. The evidence, and its limits

- **raft-proofs** (a separate repository on this box; the main customer). As of 2026-12-01 it
  consumes GoLean ONLY on its lifting line: branch `lift/clean-rung1-1126`, package
  `packages/raft-dataflow-check`, pinned at GoLean `df455ba4` and moving to
  `f7f68288`/`be8601c7`. Its `main` has had no GoLean dependency since 2026-11-12, when its
  Go-simulation package — the one that asked for G9–G19 — was archived
  (`archive/go-simulation-1112`, pin `91cd6c92`).
- **What «used» means below**: named in that line's own audit of what it imports and cites,
  made 2026-12-01 and relayed to this lane by its session. It is a consumer's report, not an
  owner decision, and it was not re-derived here by reading the customer's tree. «Not named»
  means absent from that report; for a family the report describes only in general terms the
  row says so.
- **golean-logic** (pins the tag `logic-offer/2026-10-03`) and **gc-verified** are NOT on this
  box. A surface whose only named consumer is one of them is marked UNVERIFIED CONSUMER: the
  claim in the module's header or in a dated record is all there is, as of 2026-12-01.
- **GoLean's own** means: a gate, the CLI, or a proof that is itself kept rests on it. The
  import facts were read from the tree at `be8601c7` minus the four retirements of §6.

Status values: **USED BY CUSTOMER** · **GOLEAN'S OWN** · **UNVERIFIED CONSUMER** ·
**NO CONSUMER — KEPT BECAUSE …** · **RETIRED 2026-12-01**.

## 2. Proof surfaces over the interpreter

### 2.1 Runs of the step

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `Prefix`, `ZeroCost`, `Blocked` (`ExecutionStatement.lean`); `prefix_comp`, `prefix_split`, `stepFn_error_cases`, `stepFn_zeroCost_not_ok`, `stepFn_abort` (`Prefix.lean`) | the counted, choice-threaded prefix closure over `stepFn`, its composition and splitting laws, and the step's error classification | raft-proofs `lift/clean-rung1-1126` (audit 2026-12-01): the `Prefix` constructors and each of these names | USED BY CUSTOMER |
| `Finish`, `FinishOutcome`, `LRun`, `NoRefusal`, the fuel bridges `run_ok_iff` / `run_panic_iff` / `run_deadlock_iff` / `run_fuelOut_iff`, `replays` / `replay_coverage`, `single_embedding`, `program_bridge` (`ExecutionStatement.lean`, `Prefix.lean`) | the finishing classification with its five endings, the bridge from a fuelled driver result to a prefix, choice replay by record | not used by the lifting line (audit 2026-12-01: `Finish`, `LRun`, `NoRefusal`, `run_ok_iff`, `run_panic_iff`, the fuel drivers `stepFnIter` / `execStmtLoop` / `runConfig`). GoLean's own: `TableMonotonicity.lean` states `finish_aborted_mono` over `Finish` and proves `execStmtLoop_ok_mono` / `_panic_mono` through `run_ok_iff` / `run_panic_iff`; contract family `prefix` freezes `run_ok_iff`, `run_panic_iff`, `replay_coverage`; `docs/semantics-overview.md` §4 presents them as the execution statement | NO CONSUMER — KEPT BECAUSE they share two modules with the used `Prefix` laws and `TableMonotonicity` rests on them. Open (§7) |
| `PrefixFacts.lean` | the per-arm label and abort lemmas beneath `Prefix.lean` and `StepErrors.lean` | not used directly by the lifting line (audit 2026-12-01). GoLean's own: imported by `Prefix.lean` and `StepErrors.lean`, whose used theorems are proved from it | GOLEAN'S OWN (support closure of a used surface) |
| `Trace.lean` (`Semantics.Trace`, `Trace.run`) | the counted trace of the sequential driver, a proof carrier | not used by the lifting line (audit 2026-12-01: `Trace.run`). GoLean's own: imported by `ExecutionStatement.lean`; `Tests/GoCoreContract.lean` §A states regressions over it | NO CONSUMER — KEPT BECAUSE `ExecutionStatement.lean` imports it. Open (§7) |
| `StepErrors.lean` | which stops a step can return, arm by arm (`stepFn_error_cases` is proved from it) | reached through `stepFn_error_cases`, which the lifting line names; imported by `Prefix.lean` and `WideValueFacts.lean` | GOLEAN'S OWN (support closure of a used surface) |
| `StepFnFacts.lean` | what was kept of the retired `MachineSound.lean`: the `NoPanic` / `PlanNoPanic` discipline, apply inversions, the consumption theorem, the drivers' one-step unfoldings | no theorem named directly by the lifting line; reached through the `Prefix` laws, the equations and `NoPanic` (in which `applyStrictOp_nil_noPanic` and `Mem.storeThrough_noPanic` are stated). Imported by nine kept modules (`Equations`, `PrefixFacts`, `Trace`, `PoolFacts`, `DeadCell`, `WideValue`, `RenamePanic`, `StrictNullary`, the Solution) | GOLEAN'S OWN (support closure) |

### 2.2 The equation library

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `Equations.lean`: the theorems, by name | one proved equation per `stepFn` arm, with helper laws: 317 public theorems | raft-proofs `lift/clean-rung1-1126` (audit 2026-12-01) cites INDIVIDUALLY NAMED equations: the `exec_*`, `evalE_*`, `retV_*`, `next_*`, `frameExit_*`, `panicking_*` and signal families, and `unseqEnter`, `unseqRun_eval`, `unseqWait_invoke`, `allocDecls_nil`, `applyRhsOp_vals`, `storeLoc_root`, `phaseMark_string`; beside them, from `StepFn.lean`, `deliverS_ok` / `deliverS_panic` and the definitions `stepFrameExit`, `stepUnseqNext`, `stepUnseqValue` | USED BY CUSTOMER (named equations only) |
| the `stepFn_eqns` SIMP SET (`EquationsAttr.lean` and the attribute on its members in `Equations.lean`; 236 members on 2026-12-01, the COUNT line of `scripts/gen-contract --check`) | the equations as one rewrite set | NO consumer as of 2026-12-01: the lifting line deleted, that day, the 42 files that used its `gostep` tactic over this set. GoLean's own: `scripts/contract-names.lean` reads the set and requires every member to be a theorem of `Equations.lean`; `Tests/EquationClient.lean` proves its facts with it | NO CONSUMER — KEPT BECAUSE the library is GoLean's own arm-by-arm specification of `stepFn` and the contract generator checks the family through the attribute. Open (§7) |
| the client check: `scripts/check-equations`, `Tests/EquationClient.lean` (317 pins + 12 facts; the default target `EquationTests`) | a toy client that proves facts from the equations alone, enrols every equation, and never unfolds `stepFn` | NO consumer as of 2026-12-01 (it stood in for a client of the simp set). It is a `scripts/ci` gate step | NO CONSUMER — KEPT BECAUSE removing a gate step is the owner's decision. Open (§7) |

### 2.3 The pool

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `PoolFacts.lean` | the relation-free single-goroutine bridge (`execProgLoop_single`, `stepMulti_single`, `execProgLoop_aborted`), the driver trace and observation vocabulary (`Pool.Run`, `run_iff`, `program_run_iff`, `observation_iff`), the output fold's accumulator law (`execProgLoopOut_acc`, `_eq_execProgLoop`) | the bridge theorems: not used by the lifting line (audit 2026-12-01: `execProgLoop_single`, `program_run_iff`, `observation_iff`, `execProgLoopOut*`; the module is in its import closure only through `ExecutionStatement`). GoLean's own: `ExecutionStatement.lean` imports it (`single_embedding`, `program_bridge` are stated over its vocabulary) and `EnumDedupStreams.lean` imports it (the proof of the dedup certificate theorem, a trust-surface theorem) | NO CONSUMER for the bridge theorems — KEPT BECAUSE two kept modules import it. Open (§7) |
| `PoolProjection.lean` | the sequential-to-pool projections of output and terminals | none | RETIRED 2026-12-01 → `docs/ARCHIVE.md` |

### 2.4 Invariants of the state

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `StateWf.lean` (`StateWf`, `HeapNormal`, `ConfigWf`, the per-operation `_wf` lemmas, `isNormalForTy_*`) | the machine state's well-formedness and its preservation by every operation | raft-proofs `lift/clean-rung1-1126` (audit 2026-12-01): `StateWf` and `HeapNormal` as predicates, with some normal-form lemmas the report does not name; `ConfigWf` not used. GoLean's own: imported by `StepFn.lean`, `StepFnFacts.lean`, `Seed.lean` (`seedCells_wf`), `Rename.lean`, `WideValue.lean` | USED BY CUSTOMER (the predicates); the lemma mass is GoLean's own |
| `StepWf.lean` | one step preserves well-formedness (`stepFn_wf`, `stepFn_machineWf`), over runs (`Prefix.machineWf`), the fuel and init drivers (`runConfig_wf`, `runInitConfig_wf`, `runPkgInitM_wf`), seeding (`seedGlobals_wf`, `seedGlobals_wf_empty`), frame entry (`bindParams_wf`, `allocDecls_wf`) | raft-proofs lifting line (audit 2026-12-01): `stepFn_wf`, `seedGlobals_wf_empty`, `bindParams_wf`, `allocDecls_wf`. NOT used: `Prefix.machineWf` and the init-driver `_wf` facts. Requested by its session and agreed by the owner 2026-12-01 | USED BY CUSTOMER (partly); the unused driver forms are listed in §7 |
| `HeapSize.lean` | the heap never shrinks (`Store.SizeGe`, `stepFn_sizeGe`, `stepFn_heap_size_le`, `seedGlobals_size`, the `_sizeGe` forms) | raft-proofs lifting line (audit 2026-12-01): `stepFn_sizeGe`, `seedGlobals_size`, the `_sizeGe` forms of `bindParams` / `allocDecls`. Requested and agreed 2026-12-01 | USED BY CUSTOMER |
| `DeadCell.lean` | the dead cell: refusal at a dead root, the `markDead` frame, `Store.NoDead` preserved by the step, the drivers, setup and the pool | raft-proofs lifting line (audit 2026-12-01): `Store.NoDead`, `stepFn_noDead`, `seedGlobals_noDead`, `bindParams_noDead`, `allocDecls_noDead`, the `Post.*` combinators, and the refusal lemmas `storeLoc_dead`, `loadLoc_dead`, `mapPayload?_dead`, `chanPayload?_dead`, `Mem.storeThrough_dead`, `storeMapPayload_dead`. Imported by `WideValueFacts`, `RenameStrict`, `HeapSize`, `StepWf` | USED BY CUSTOMER |
| `StrictNullary.lean` | a strict operator applied to no operand never panics (`applyStrictOp_nil_noPanic`) | raft-proofs lifting line (audit 2026-12-01): `applyStrictOp_nil_noPanic`. Requested 2026-12-01 | USED BY CUSTOMER |
| `UnseqForced.lean` | forced `unseq` graphs: the scheduler's reachable statuses (`UnseqGraph.Reach`, `guardSkip`, `unseqGuard_status`), a computable `forced` and its soundness `forced_ready` (at most one occurrence ready at every reachable status, so no draw); with `UnseqForcedFast.lean` (2026-12-03): the linear check `forcedFast` with the same soundness (`forcedFast_ready`), its path and resume index (`path`, `resume?`), and the simulation relation `Below` with `reach_below` — `forced` is exponential in the number of guards and stays as the specification | raft-proofs lifting line: asked for as the ONE shared definition of «forced» (its session's answers of 2026-12-02, relayed; scope in `docs/2026-12-02_unseq-sequentialization-design.md` §7). Landed 2026-12-02; not yet at the customer's pin, so use is expected, not observed | USED BY CUSTOMER (expected; confirm at its next re-pin) |
| `TableMonotonicity.lean` (251 theorems; 13 contracted) | a step under a slice of the function / method / promotion tables is the step under the whole, lifted to `Prefix` (raft-proofs G16) | used only by the customer's ARCHIVED Go-simulation package (`archive/go-simulation-1112`); not by the lifting line (audit 2026-12-01). GoLean's own: `WideValueFacts.lean` imports it, and three of its theorems (`TableMono.applyStmtOpValue_plan_eq`, `applyStmtOpValue_eq`, `storeValue_eq`) are in contract family `widevalue` | NO CONSUMER (archived consumer only) — KEPT BECAUSE `WideValueFacts` imports it. Open (§7) |

### 2.5 The wide operators' value forms

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `WideValue.lean` | the value-form DEFINITIONS (`applyStmtOpValue`, `.plan`, `.planWith`, `applyStmtOpValueCore…`, `storeValue(Into)`, `storeValueCore(Into)`, `StmtOp.hasValueForm`) and the equation `applyStmtOp_eq_value`; since 2026-11-28 the machine's own wide arms are defined through these texts (backlog row 66), so the definitions are executable | raft-proofs lifting line (audit 2026-12-01): those definitions and `applyStmtOp_eq_value` | USED BY CUSTOMER |
| `WideValueFacts.lean` (64 theorems) | what holds of the value forms standing alone: strictness, no panic in a commit, `NoDead`, the effect statement and its clauses, frame laws, stream statements, the four step equations at the apply position | the audit of 2026-12-01 reports nothing of this module used (its one used value-form lemma, `applyStmtOp_eq_value`, is in `WideValue.lean`); the brief for this pass counted 61 of the 64 as unused and the difference was not reconciled — read it as: at most three theorems used, none identified. GoLean's own: `RenameStmt.lean` imports it; `Tests/GoCoreEval.lean` imports it | NO CONSUMER for at least 61 of 64 theorems — KEPT BECAUSE `RenameStmt` (used) imports it and 38 of its statements are contracted (family `widevalue`). Open (§7) |

### 2.6 Renaming addresses (symbolic memory)

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| the 24 modules `Rename.lean`, `RenameMem`, `RenameNorm`, `RenameStore`, `RenameRun`, `RenameBuild`, `RenameWide`, `RenamePanic`, `RenameThrough`, `RenameStrict`, `RenameEq`, `RenameStrictMore`, `RenameConv`, `RenameAssert`, `RenameMap`, `RenameArrayLit`, `RenameStrictAll`, `RenameTarget`, `RenameRhs`, `RenameSync`, `RenameDispatch`, `RenameStmt`, `RenameIter`, `RenamePick`, `RenameBase` | every machine operator commutes with an injective renaming of addresses; the base case; small facts added on request | raft-proofs lifting line, at OPERATOR level. The consumed list by name is `docs/2026-11-28_symbolic-memory-design.md` §8; since then also `Store.Rel.idBelow`, `Mem.storeThrough_single_rename`, `storeLoc_single_rename`, `valueAsBool_sim`, `loadRoot_sim`, `Store.Rel.allocCell_right`, `unseqReadTarget_sim`, `unseqEntryCheck?_congr`, `pinResultLocs_ok_iff`, `GoValue.eqb_rename`, `GoValue.rename_injective`, `Mem.store_of_storeLoc` (audit 2026-12-01). Not used, per §8: the `_inv` corollaries of the value forms, the plan-level panic lemmas, `isNormalForTy_rename`. Nothing is contracted | USED BY CUSTOMER |
| `RenameEnv.lean` | the renaming on environments, growth by k cells, frame entry (`LocalEnv.rename`, `Grows`, `enterFrame_sim`) | none: groundwork for a step-level theorem paused 2026-11-30 | RETIRED 2026-12-01 → `docs/ARCHIVE.md` |

### 2.7 Structural equality, choice-site shapes, locals, the seed

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `StateEqb.lean`, `SyntaxEqb.lean`, `MachineEqb.lean` | executable structural equality over values, syntax and machine state, with one-directional soundness (`eqb a b = true → a = b`) | GoLean's own: the dedup certificate checker (`EnumDedupCheck`, `GoLean/EnumDedup.lean`) compares nodes with it and `checkCert_slowObs` needs its soundness; `TableMonotonicity` imports `StateEqb`; `Tests/MethodIdentity.lean` imports `SyntaxEqb`. Also raft-proofs lifting line (audit 2026-12-01): `Ty.eqb_refl`, `GoValue.eqb_sound`, `HeapCell.eqb_sound` | GOLEAN'S OWN (executable; trust surface through the dedup engine) and USED BY CUSTOMER (three lemmas) |
| `Consumes.lean` | executable predicates naming the configurations at which a step may consume the choice tape | GoLean's own: `EnumDedupCheck`, `EnumDedupStreams`, `StepFnFacts`; the CLI enumerator branches or refuses on them | GOLEAN'S OWN (executable) |
| `Locals.lean` | the name table's checked predicate `Func.localsOk` and the `LocalEnv` lookup laws | GoLean's own: `NativeToIR.lean` runs `Func.localsOk` as the decoder's final check (executable). The lemmas (`Func.localsOk_covers`, `bindParams_lookup`, `enterFrame_lookup_arg` …) were written at the logic team's request 3 of 2026-09-28 (the module's header); claimed for golean-logic, not verifiable from this box as of 2026-12-01 | GOLEAN'S OWN (the check) · UNVERIFIED CONSUMER (the lemmas) |
| `Seed.lean`, `SeedPool.lean`, `GoLean/SeedFile.lean` | the seeded-heap entry: a function-level run over a pre-built heap (`runProgramSetupSeededM`, the pool twin, the seed file format), with `seedCells_wf` | GoLean's own: `golean native-json-run --seed` (`docs/cli.md` §2.1.1), the wire-boundary gate's seed fixtures; `DeadCell.lean` states `NoDead` through it. Built for gc-verified's request a2 (the module's header, 2026-10-12); claimed for gc-verified, not verifiable from this box as of 2026-12-01 | GOLEAN'S OWN (executable, gated) · UNVERIFIED CONSUMER |
| `InitDriverFacts.lean` | the initialiser's driver against `execStmtLoop` and `Prefix` (G11) | none (the archived Go-simulation package asked for it) | RETIRED 2026-12-01 → `docs/ARCHIVE.md` |
| `Admission.lean`, `AdmissionPolicy.lean`, `AdmissionIndices.lean` | an experimental Boolean-entry admission checker | none | RETIRED 2026-12-01 → `docs/ARCHIVE.md` |

### 2.8 The dedup certificate theorems

| surface (modules) | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `EnumDedupCheck.lean`, `EnumDedupStreams.lean`, `EnumDedupSound.lean` (`checkCert_slowObs`, `checkCertM_slowObs`) | an accepted dedup certificate's observation set equals the slow enumeration's | NOT a customer surface: it is part of the TRUSTED SURFACE (`CLAUDE.md`, «The trusted surface» item 2) — the membership rows of the differential corpus are produced by the dedup engine, and this theorem is why its certificates are believed. No external consumer is known or needed | GOLEAN'S OWN (trust surface) |

## 3. The contract apparatus

`Contract/Challenge.lean` (the kept statements frozen as text with `sorry` holes),
`GoLean/Contract/Solution.lean` and `comparator.json` (generated by `scripts/gen-contract` from
`scripts/contract-names.lean`), `GoLean/Contract/StmtOf.lean`, `scripts/check-comparator`,
`scripts/contract-challenge-draft` with `scripts/contract-draft.lean`, `scripts/contract-export`;
the build-time twin is `Tests/GoCoreContract.lean` §D with the required-name lists of
`Tests/GoCoreAudit.lean`.

**What it is today: an in-repo statement freeze.** `lake comparator` judges GoLean's theorems
against GoLean's own frozen text, so an edit to a kept statement is a mismatch that names the
theorem and must be accepted deliberately, with a changelog row. That is its whole effect as of
2026-12-01. The route that would make it a contract WITH a consumer — a consumer holding a
pinned export running `lake comparator --challenge-from-export` (`scripts/contract-export`),
which also catches a drift entering through a definition's signature — is documented
(`docs/semantics-overview.md` §9, `docs/changelog/20d3946d-WINDOW.md`) and **has never been run
by a consumer**, as far as any record in this repository or the customer's report shows.

Status: **GOLEAN'S OWN** (a `--diff`-tier speedbump and a claim-point check; [USER]-ruled
2026-10-23, backlog row 43). The families, after this pass (506 statements; the authoritative
count is `scripts/gen-contract --check`'s summary line):

| family | frozen statements | named by the customer's live line (audit 2026-12-01) |
|---|---|---|
| `eqns` (every public theorem of `Equations.lean`) | 317 | partly — individually named equations (§2.2); the audit does not say how many of the 317 |
| `deadcell` | 90 | partly — `stepFn_noDead`, `seedGlobals_noDead`, `bindParams_noDead`, `allocDecls_noDead`, `storeLoc_dead`, `loadLoc_dead`, `mapPayload?_dead`, `chanPayload?_dead`, `Mem.storeThrough_dead`, `storeMapPayload_dead`, `Ty.eqb_refl`; the other statements not named |
| `widevalue` | 47 | partly — one statement, `applyStmtOp_eq_value` (the definitions the family reaches are used, but definitions are shared, not frozen) |
| `consumeAt` | 14 | not named |
| `g16` (table monotonicity) | 13 | no — the archived Go-simulation package only |
| `widemachine` | 12 | no |
| `prefix` | 5 | partly — `prefix_comp`, `prefix_split`; `run_ok_iff`, `run_panic_iff` reported unused; `replay_coverage` not named |
| `pool` (the output-fold bridge) | 3 (was 6) | no — `execProgLoopOut*` reported unused |
| `dedup` | 2 | no — trust surface, not a customer surface (§2.8) |
| `enterFrame` (`enterFrame_declared`) | 1 | not named |
| `recover` (`recoverAtDeferred_none`) | 1 | not named (asked for by the customer 2026-11-10, G23) |
| `iface` (`isNormalForTy_interface`) | 1 | not named (the audit mentions some normal-form lemmas without naming them; asked for 2026-11-25, G23) |
| `g11` (the init driver) | 0 (was 27) | no — RETIRED 2026-12-01 |

## 4. The executable offer: CLI, wire, frontend, raft subject

| surface | what it is | who uses it, and the evidence | status |
|---|---|---|---|
| `golean` subcommands `native-json-run`, `observation-eq`, `coverage-observations`, `choice-trace` (`Main.lean`, `GoLean/CLI.lean`, `GoLean/ChoiceTrace.lean`, `GoLean/EnumDedup.lean`; `docs/cli.md` §2) | run one function of a lowered program, compare two observations, enumerate an observation set, trace choice consumption | GoLean's own: the differential runners and gate steps call the first three; `choice-trace` is called by `scripts/check-wire-boundary` (a gate step) and by the lane tooling of §5. No external caller of the binary is recorded | GOLEAN'S OWN (trust surface: the differential apparatus) |
| the wire `golean-native-v3` and the observation format `golean-observation-v1` (`docs/cli.md` §3, §4); the decoder `GoLean/NativeToIR.lean`, `GoLean/StrictJson*.lean` | the typed JSON a lowered program travels in, and the observation record | GoLean's own: every corpus row. Also raft-proofs lifting line (audit 2026-12-01): its tools call `NativeToIR.decodeProgram`, `findFunctionIn?`, `PickRecord`, `GoLean.StrictJson.parseBytes` | GOLEAN'S OWN (trusted) and USED BY CUSTOMER (the decoder as a library) |
| the frontend `tools/nativefrontend` (`docs/cli.md` §1) | type-checks a Go package and lowers it to the wire; trusted, no correctness theorem | GoLean's own: every corpus row. Also raft-proofs lifting line (audit 2026-12-01): its tools run it | GOLEAN'S OWN (trusted) and USED BY CUSTOMER |
| `raftsubject/`, `raftharness/`, `tools/raftsubject/derive.py`, `scripts/check-frontend-pins` | the raft subject (derived from etcd-io/raft), its scenario harness, the derivation script, the pin on the subject's lowering | GoLean's own: the subject's lowering is pinned by a gate step and, since 2026-12-03, its machine twin's deterministic schedules are run under go and under the machine at every merge (`scripts/check-raft-twin`); the subject is NOT a corpus row, and `raftharness/` never reaches the machine (this row said «part of the differential corpus» until then, which overstated it). Also raft-proofs lifting line (audit 2026-12-01): its tools run `tools/raftsubject/derive.py` | GOLEAN'S OWN (test suite) and USED BY CUSTOMER |
| `GoLean/NativeDeclaration.lean`, `GoLean/DeclarationUnicode.lean`, `GoLean/GoCore/Declaration.lean`, `Tests/Declaration*.lean`, `Tests/StrictJsonParse.lean` | the I1 declaration schema: a separate strict wire for declarations | GoLean's own: `scripts/check-declarations` (a gate step); `NativeToIR.lean` and `Syntax.lean` import the core part. Landed for the typed-consumer sprint (2026-09-07), whose profile family is parked; no external consumer recorded | GOLEAN'S OWN (gated). Not examined further in this pass — listed in §7 |

## 5. Scripts outside the gate

The read-only audit behind this pass (2026-12-01) found ten scripts that no gate step runs and no
living document mentioned. `scripts/check-admission` was one and is retired (§6); the other nine
are below. (Other scripts outside the gate, such as the self-tests `scripts/test-*`, were not flagged by
that audit and are not listed here.)

| script | what it is for (from its header) | living use found |
|---|---|---|
| `choice-trace-corpus` | runs `golean choice-trace` over the whole executable corpus, read-only: consumption counts per row and stream, menu-invariant violations. Lane tooling of the membership-depth lane, 2026-09-01 | cited as the evidence instrument in dated design records up to 2026-09-24 (the unseq stage E6 design); `docs/BUGS.md` names it once. No living use since |
| `choice-trace-summarize` | aggregates `choice-trace --batch` TSVs into the tables of that lane's report | called by `choice-trace-corpus` only |
| `membership-sampling` | draws extra `go run` samples for membership rows and reports how many distinct observations the oracle shows against the enumerated set — the evidence for a sampling-budget rule. Lane tooling, 2026-09-01 | none since `docs/2026-09-07_land-gate-tooling.md` |
| `membership-sampling-sweep` | the budget-rule table over `membership-sampling` artifacts | none; reads the previous script's output only |
| `oracle-386-static` | builds every corpus case at `GOARCH=386` and `amd64`, build-only, and reports the cases the two classify differently (width-sensitive static semantics). The 386 static oracle leg, 2026-09-01 | `docs/operational-lessons.md` records a lesson from it; not rerun in any record since 2026-09-05 |
| `extract-spec-examples` | inventories every `<pre>` block of the pinned Go spec with an anchor and a class → `docs/spec-archaeology/spec-examples-inventory.tsv` (tracked, regenerable) | the tracked TSV is its output; regenerated only at an oracle re-pin |
| `extract-spec-sections` | the section census of the pinned spec and memory model → `docs/spec-archaeology/section-census.tsv`, the denominator of `docs/language-coverage-ledger.md` | the ledger (a living document) rests on its output; regenerated only at an oracle re-pin |
| `semantic-edges-challenge-smoke` | a smoke run over `Corpus/challenges/semantic-edges` (no header comment states its purpose; read from its body) | no living use found; last named in `docs/2026-07-20_repo-structure-audit.md` |
| `contract-draft.lean` | prints a draft of the challenge's statements from the built environment, each checked to re-elaborate to the kept type | run through `scripts/contract-challenge-draft` when a kept statement is added or changed (§3); documented in `Contract/Challenge.lean` |

## 6. Retired 2026-12-01

Four surfaces, each an [AGENT] proposal of this pass for the owner's confirmation at the merge
ask; entries, reasons and how to revive: `docs/ARCHIVE.md`, «Retired 2026-12-01»; tag
`coherence/last-main-2026-12-01` (= main `be8601c7`).

| surface | with it |
|---|---|
| `GoLean/GoCore/InitDriverFacts.lean` (G11) | contract family `g11` (27 statements), its §D pins and required names |
| `GoLean/GoCore/PoolProjection.lean` | three statements of contract family `pool`, 36 required names |
| `GoLean/GoCore/Admission.lean`, `AdmissionPolicy.lean`, `AdmissionIndices.lean` | `Tests/GoCoreAdmission*.lean`, `Tests/admission-fixture/`, the lake target `AdmissionTests`, `scripts/check-admission`, `tools/admission-check.py`, `tools/check-admission-artifact.lean` |
| `GoLean/GoCore/RenameEnv.lean` | nothing (not contracted, no test) |

## 7. Open for the owner

Surfaces with no consumer as of 2026-12-01 that this pass did NOT retire, with what retiring
each would involve. None is urgent: each builds, is gated and costs only its build time and its
share of every reader's attention.

1. **The `stepFn_eqns` simp attribute and the equation client check** (`EquationsAttr.lean`, the
   attribute on `Equations.lean`'s members, `Tests/EquationClient.lean`, `scripts/check-equations`,
   the `EquationTests` target). Retiring: a GATE CHANGE — drop the `scripts/ci` step and the
   default target, delete the client (about 2,600 lines), strip the attribute, and change
   `scripts/contract-names.lean` to stop reading the simp set (the `eqns` family itself is the
   module's theorems and would stay). The equations stay either way.
2. **`Finish`, `LRun`, `NoRefusal`, the fuel bridges, `replays`, `single_embedding`,
   `program_bridge`** (`ExecutionStatement.lean`, `Prefix.lean`). Retiring: split the two modules
   so `Prefix` and its laws stand alone; drop `run_ok_iff`, `run_panic_iff`, `replay_coverage`
   from contract family `prefix` (5 → 2); restate or drop the three G16 lifts that rest on them
   (`finish_aborted_mono`, `execStmtLoop_ok_mono`, `_panic_mono`); rewrite
   `docs/semantics-overview.md` §4 and the charter's «What stays on main» sentence, which the
   owner's wording of 2026-09-28 (D2) is part of.
3. **`Trace.lean`.** Retiring: remove its import from `ExecutionStatement.lean` (check what of
   `Semantics.Trace` the statements name) and the §A regressions of `Tests/GoCoreContract.lean`
   stated over it. Goes naturally with item 2.
4. **`PoolFacts.lean`'s bridge theorems** (`execProgLoop_single`, `program_run_iff`,
   `observation_iff`, the `Pool.Run` vocabulary). Retiring: find what `EnumDedupStreams.lean`
   (trust-surface proof) and `ExecutionStatement.lean` actually use, keep that, delete the rest;
   contract family `pool` (3) goes or shrinks with `execProgLoopOut_acc` / `_eq_execProgLoop`;
   `docs/semantics-overview.md` §5 and §10 shrink.
5. **`TableMonotonicity.lean`** (2,300 lines; archived consumer only). Retiring: find what
   `WideValueFacts.lean` uses from it and keep or move that; its three `TableMono.*` value-form
   statements in contract family `widevalue` go with it or with item 6; drop contract family
   `g16` (13) and its §D pins; `StateEqb` loses one importer.
6. **`WideValueFacts.lean`** (at least 61 of 64 theorems unused). Retiring in full is not
   possible while `RenameStmt.lean` (used) imports it: first find which lemmas `RenameStmt` and
   `Tests/GoCoreEval.lean` use, keep those, then drop the rest with their statements in contract
   family `widevalue` (38 of its 47 are this module's). This surface was directed
   by the owner on 2026-11-27 as a principled set others might target, so the question is
   whether that intent still holds with one statement used.
7. **Contract families no statement of which the customer's audit names**: `consumeAt` (14),
   `widemachine` (12), `enterFrame` (1), `recover` (1), `iface` (1). Retiring from the contract
   is cheap (delete the family in `scripts/contract-names.lean` and its challenge entries,
   regenerate); the theorems themselves are used by GoLean's own proofs and stay. Before doing
   so, ask the customer for a by-name list: the audit's summary may simply not have enumerated
   them.
8. **The contract apparatus as a whole**, given that its cross-pin route has never been run by a
   consumer. Options: keep it as the in-repo statement freeze it is; ask raft-proofs to run
   `--challenge-from-export` once at its next re-pin, which would make it a contract with a
   consumer; or retire it and keep the §D pins as the build-time witness. A gate change.
9. **The unused driver forms of `StepWf.lean` and `HeapSize.lean`** (`Prefix.machineWf`, the
   `runConfig` / `execStmtLoop` / `stepFnIter` / `runInitConfig` / `runPkgInitM` `_wf` forms, and
   the corresponding `_sizeGe` driver forms; the `_noDead` driver forms of `DeadCell.lean` are the
   same shape and are in contract family `deadcell`). Landed 2026-12-01 at the customer's request, of which it used the step and
   frame-entry forms. Retiring: delete the driver corollaries; trivial, but they are one day old
   and the customer's start-state theorem is in progress — suggest leaving them one re-pin.
10. **`Locals.lean`'s lemmas and the seeded-heap entry's consumer** (golean-logic, gc-verified):
    not a retirement but a question — someone with access to those repositories should confirm
    they still pin and use them; both are executable and gated in GoLean regardless.
11. **The I1 declaration schema** (`NativeDeclaration.lean`, `DeclarationUnicode.lean`,
    `Tests/Declaration*.lean`, `scripts/check-declarations`): gated, but its consumer was the
    parked typed-profile family. Not examined in this pass beyond its imports; retiring would
    remove a gate step, so it is the owner's.
12. **The out-of-gate lane scripts** of §5 with no living use: `choice-trace-corpus`,
    `choice-trace-summarize`, `membership-sampling`, `membership-sampling-sweep`,
    `oracle-386-static`, `semantic-edges-challenge-smoke`. Retiring: delete the files; nothing
    imports them. The two `extract-spec-*` scripts and `contract-draft.lean` have a use and stay.
