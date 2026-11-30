# The GoLean semantics — an overview for someone who will reason against it

Living document, written 2026-10-12 ([AGENT], lane `docs/release-docs-1012`; release-readiness
item 11). It summarises the semantics and points at the Lean name or file that makes each claim
true. The Lean source is authoritative. Amended 2026-10-20 ([AGENT], lane
`core/retire-relation-1020`): the relational layer this page described — the step relation and
its coherence proofs, the pool relation, the pinned statement set `BridgeSet.lean` — was retired
from the build by the [USER] ruling of 2026-10-20; the last main carrying it is the tag
`relational/last-main-2026-10-20`, and the archive-library entry is in `docs/ARCHIVE.md`. The
design records this page summarises are `docs/2026-09-24_execution-statement.md` and
`docs/2026-09-28_step-label.md` (`docs/2026-10-04_pool-relation-spec.md` describes the retired
pool half). All Lean files are under `GoLean/GoCore/` unless the path says otherwise. The scope statement is `CLAUDE.md`, «What this repo provides, and does not».

## 1. GoCore, the language

GoCore is a small, typed, imperative core language with goroutines, channels, `select`, the
`sync` primitives, maps, slices, interfaces, `defer`/`panic`/`recover`, and Go's runtime panics
(`Syntax.lean`: `Expr`, `Stmt`, `Func`, `Program`). Calls are statements, not expressions. Locals
are numbered per function (`VarId`, with a checked name table `Func.locals`). Types live in a
dependency-ordered table indexed by `Ty.defined` (`TypeEnv`, accepted only if
`TypeEnv.WellFounded`). A Go program reaches GoCore through the native frontend and the decoder
`GoLean/NativeToIR.lean` (wire format: `docs/cli.md` §3). **That lowering has no correctness
theorem.** It is validated differentially, and whoever consumes a GoCore program inherits this
trust assumption. A run's static context (the program's tables) is a `ProgramCtx`
(`ProgramCtx.lean`), and every step function below is parametrised by it.

## 2. The machine and the executable step

**State.** A configuration (`Config`, `Machine.lean`) is the control state of one goroutine.
`exec stmt env k` runs a statement, `evalE e env k` evaluates an expression, and `retV v k`
delivers a value. `next k` moves to the next frame and `signal sg k` carries
`break`/`continue`/`return` outward. `panicking chain k` is unwinding, and four `blocked…`
forms represent a goroutine waiting on a channel, a `select` or a sync primitive. The
continuation is a list of frames (`Cont := List Frame`). Memory is a `Store` (`Store.lean`):
a heap of cells addressed by `Loc`, allocated by `Store.alloc`. The stack holds no hidden state.
Each step is at memory-operation granularity.

**The executable.** `stepFn ctx s c ch` (`StepFn.lean`) takes one step from configuration `c`
with store `s` and choice tape `ch`. It returns either
`.ok (c', s', ch', label)` or `.error stop`. It is total: there is no `partial` anywhere in
`GoLean/GoCore/`, and the gate's escape-hatch scan in `scripts/ci` enforces this.

**The relation — retired.** A fuel-free, choice-free step relation `Step ctx c s c' s' l`
(`Machine.lean`), proved equivalent to `stepFn` per step in both directions (`stepFn_sound`,
`step_complete`, `MachineSound.lean`), with well-formedness preservation along it, lived here
until 2026-10-20, when the [USER] ruled the relational layer retired from the build: the last
main carrying it is the tag `relational/last-main-2026-10-20`, and `docs/ARCHIVE.md` has the
archive-library entry. What remains of its support is `StepFnFacts.lean`, the kept part of
`MachineSound.lean` (unchanged): the `NoPanic` discipline of the write path, the apply
inversions, and the stream lemmas — the consumption projection `seqConsumption`
(`Machine.lean`) names the site and bound of every tape consultation a step makes, and the
`stepFn_consumption_*` theorems tie it to the executable. The executable predicates naming the
consuming shapes (`consumesSelect`, `consumesAppendSlice`, …) are in `Consumes.lean`.

**Well-formedness.** `StateWf` (`StateWf.lean`) states the store invariants: every heap
location below the allocator bound, and the heap normal (`HeapNormal`, `Ops.lean`) — every
value cell self-normalized at its declared type, every box met in it — at the top, in an array element, in a
struct field — holding a payload whose HEAD agrees with the box's dynamic type
(`GoValue.boxesNormal`, one level: nothing below a payload's head is checked; raft-proofs' G23,
2026-11-25; `isNormalForTy_interface` states the interface arm), and every map
payload's entry stamps distinct and below the payload's counter (`mapPayloadWf`; raft-proofs'
G22, 2026-10-26); the setup path
decides it (`StepFn.lean`), and `MachineWf` / `MultiWf` (`Multi.lean`) are built on it.

**The dead cell.** `HeapCell.dead` (`State.lean`; raft-proofs' rung-2 request, 2026-11-24) is a
fourth, payload-free cell: an occupied address that holds nothing. No machine operation creates
one — `Store.markDead` (`Store.lean`) is the only producer and nothing in the machine calls it
— and `DeadCell.lean` states what a consumer relies on: every reader and writer refuses at a
dead root with `stuck` (`loadLoc_dead`, `storeLoc_dead`, the payload readers and writers, the
`Mem.*` operations and the strict/sync heads above them — a statement per operation, not per
step); `Store.NoDead` holds of the empty store and is preserved by the step and its runs
(`stepFn_noDead`, `Prefix.noDead`, the fuel drivers), by setup and the seeded entry
(`runProgramSetupM_noDead`), by the pool (`stepMulti_noDead`, `execProgLoop_noDead`) and by the
frame-entry and wide operations; marking a cell changes neither the heap's size nor any load
or store rooted elsewhere (`Store.markDead_size`, `loadLoc_markDead_ne`,
`storeLoc_markDead_ne`). `HeapNormal` and `StateWf` ADMIT a dead cell (`StateWf.markDead`);
`NoDead` is the predicate that excludes it.

**The value-level surface, by operator family.** Where an operator computes a value, there is
an entry point that returns it instead of storing it:

| family | value-level entry point | where a store follows |
|---|---|---|
| strict operators (arithmetic, loads, conversions, `len`/`cap`, …) | `applyStrictOp` / `applyStrictOpPick` return the value | none: the value goes to the continuation |
| right-hand sides of comma-ok forms (map lookup, type assertion) | `applyRhsOp` returns the values | the `tgtOpK` spine stores them (`storeTarget`) |
| assignment targets, call results, receives, select, try-lock, atomics | the value is explicit in the configuration | `storeTarget`, `enterRecvTargets` |
| wide statement operators with a target (`allocNew`, `makeSlice`, `makeMap`, `makeChan`, `copySlice`, `appendSlice`, `randIntn`) | `applyStmtOpValue` (`Machine.lean`; 2026-11-27, the machine's own text since 2026-11-28) | `storeValue`; the machine's `applyStmtOp` is the two composed (`applyStmtOp_eq_value`) |
| wide statement operators without one (`mapAssign`, `mapDelete`, `clearMap`, `clearSlice`, `sortSlice`, `print`) | none: they compute no value | — |
| declarations, parameters and results at frame entry, map-range variables | the value is an operand (a default, an argument, the produced key or element) | a FRESH cell: `allocDecls`, `bindParams`, `bindIterVars` — no value-level form, the cell is the point |

The last-but-one row is the newest: the machine's wide operators take their target as an
address and store into it, and each is also stated without that store —
`applyStmtOpValue.plan`, on the operands minus the target. `WideValue.lean` proves the machine's
operator at an address target equal to the value form followed by the store
(`applyStmtOp_plan_eq_value`), and untargeted `randIntn` equal to the value form with the value
dropped. Since 2026-11-28 there is ONE text per operator and the machine runs it
(`applyStmtOpValueCore.planWith`, `applyStmtOpValue.planWith`, in `Machine.lean`): the value form
is that text with no target check, the machine's arm is that text with the target's check at the
arm's own position, then the store. `WideValueFacts.lean` states of the value forms themselves what a consumer without a target
cell cannot get through the equations (its header lists what is and is not stated):
the success characterisation (`applyStmtOp_plan_ok_iff_value`), no-panic commits and
strictness, `NoDead`, the effect on the store (`applyStmtOpValue_effect` and its clauses: the
value's shape, the frame over the memory frame laws, well-formedness with the value bounded),
which forms draw from the stream, agreement under table slices, and the step equations at the
apply position (`retV_stmtOpK_apply_value` and its twins).

**Addresses as symbols (a goal, partly proved, 2026-11-30).** The aim is a theorem that the
machine's behaviour does not depend on which number an address is, stated level by level as
commutation with a renaming of addresses — a partial injection between the live cells of two
stores that may differ in size (`Renaming`, `Store.Rel`; `GoLean/GoCore/Rename*.lean`). PROVED so
far, in one direction with inversion lemmas for the other, for successes and for panics (the
same text on both sides): loads, the normalizer, stores (`Mem.store`, `Mem.storeThrough`),
allocation, element runs, pointer equality, the seven targeted wide operators' value forms
(`applyStmtOpValue_rename`, `applyStmtOpValue_rename_panic`; the choice stream and pick records
equal on both sides), and EVERY strict operator (`applyStrictOp_sim`, one statement over the
operator: Go's `==`, conversions, indexing, slicing, map lookup, type assertion and the rest).
Also proved: assignment targets (`storeTarget_sim`), the comma-ok sources (`applyRhsOp_sim`) and
the sync operators at a fixed environment and continuation (`applySyncOp_sim`); every wide
statement operator with its target (`applyStmtOp_sim`), call resolution (`dynamicDispatch?_sim`),
the reads of a map `range` (`mapIterCandidates_sim`) and the strict apply with the choice stream
(`applyStrictOpPick_sim`), and frame entry (`enterFrame_sim`, over renamed environments). NOT
proved, and paused 2026-11-30 with a written proposal (the design note's §7): the step itself and
what it needs — continuations, channels, select, atomics — and the refusal and fatal cases. Known places where a number IS used,
which the statements exclude or will exclude by decision: a global's address (it is in the
program text), the race detector's state (its shadow is sorted by address), the observation
JSON and the seeded readout (they print or subtract address numbers), and the bounds checks
against the heap's size.
`docs/2026-11-28_symbolic-memory-design.md` has the statement, the
inventory of where an address number is used, and what is not yet stated.

## 3. The labelled step

Every step carries a label `StepLabel := { trace, picks, out }` (`Ops.lean`):

- `trace : AccessTrace` lists the memory accesses the step performed, emitted by the memory
  module's operations (`Mem.load`, `Mem.store`, …).
- `picks : List PickRecord` lists every tape consultation of bound > 1 that the step kept, as
  `⟨site, bound, pick⟩` records (`PickRecord`, `Choices.consumeAtE`, `State.lean`).
- `out : List GoString` lists the bytes a `print`/`println` step wrote to fd 2.

A pure step's label is `⟨[], [], []⟩`. A run's observation of its labels is the per-field fold
`StepLabel.fold`, and pure steps contribute nothing to it (`StepLabel.fold_silent`). A step has
no interleaving between channels. This is a documented limitation, not an invented order.

## 4. The sequential driver: prefixes and the five endings

The sequential driver is `execStmtLoop ctx fuel s c ch` (`StepFn.lean`). It iterates `stepFn`
until the configuration is terminal, the goroutine blocks, a stop occurs, or the fuel runs out.
Its proof-level counterpart (statements in `ExecutionStatement.lean`, proofs in `Prefix.lean`;
kept on main as a supported surface for the raft-proofs repository) has the following parts:

- **`Prefix ctx n s c ch ls sf cf chf`** is the counted, choice-threaded prefix closure: `n`
  executable steps, one label per step, threading the tape exactly as `stepFn` does. It holds
  for arbitrary endpoints and is independent of termination. Its algebra is `prefix_refl`,
  `prefix_comp`, `prefix_split`, `prefix_erase_trace` (to the counted `Trace`, `Trace.lean`) and
  `prefix_iter` (exact agreement with `stepFnIter`).
- **`Finish`** is how the driver classifies an endpoint. It has five constructors, and these are
  the **five endings**:
  - `normal` at `.next .stop`
  - `blocked`, the sequential deadlock (`Blocked`)
  - `aborted`, an unrecovered panic reaching `.stop` (`Config.abort?`), rendered by `abortMsg`
  - `abortRefused`, where the renderer refuses
  - `fatal`, an unrecoverable runtime throw

  Each ending carries its finishing cost (0 or 1) and the residual tape (`FinishOutcome`).
- **`LRun`** is a completed labelled run, derived from `Prefix` + `Finish`.
- **The classification.** `classification` says every run of `execStmtLoop` is exactly one of
  `ClassOk`, `ClassTerminal`, `ClassFuelOut` and `ClassRefusal`, with no premise.
  `classification_wf` says that under `StateWf` and the domain premise `NoRefusal`, only the
  first three remain.
- **Fuel bridges.** `run_ok_iff`, `run_panic_iff`, `run_deadlock_iff` and `run_fuelOut_iff`
  relate a fuelled result to a prefix within that fuel.
- **Replay by record.** `replays` re-draws a label's `picks` on a fresh tape through the same
  `Choices.consumeAtE` (`finish_replay`, `replay_coverage`).
- **`NoRefusal`** is the domain premise: no reachable non-zero-cost configuration refuses, and no
  reachable abort's renderer refuses.

Whole-program setup (seeding globals, the package initializer, binding the entry's arguments)
is `runProgramSetupM` / `seedGlobals` (`StepFn.lean`); its no-globals, no-initializer case is the
equation `runProgramSetup_noInit` (`Equations.lean`). The general setup equations and the
seeded-heap statements (`SetupStatement.lean`/`SetupSound.lean`) were retired with the
relational layer. The package initialiser's own driver `runInitConfig` (the loop with the init-phase
print guard `initPrintRefusal?`) is related to this surface by `GoLean/GoCore/InitDriverFacts.lean`
(2026-10-21, raft-proofs G11): `runInitConfig_cases` says, with no premise, that the init loop either
equals `execStmtLoop` (no configuration reachable within the fuel is a print position) or refuses by
name at a reachable print position, so a successful initialisation is a `Prefix` of `$pkginit`'s body
to `.next .stop` (`runInitConfig_ok_prefix`, `runPkgInitM_ok_cases`); under the no-print premise the
G-R4 family of 2026-10-05 holds as then stated (`runInitConfig_eq_execStmtLoop`, the four
`runInitConfig_*_iff`, `runPkgInitM_some`/`_ok_iff`). The converse from one witnessed run is
`runPkgInitM_ok_of_prefix_silent`: a `Prefix` of `$pkginit`'s body to `.next .stop` within the fuel
whose labels all have `out = []` is a successful `runPkgInitM` (through `stepFn_out_of_printOut?` —
a successful step at a print position carries its bytes on the label — and `stepFn`'s functionality;
the `Prefix` determinism laws `prefix_det`/`prefix_det_le` ship beside it for the customer and are
not used by it). Scope: the converse delivers `runPkgInitM … = .ok (s₁, ch₁)`; the customer's
`Seeded` is over `runProgramSetupSeededM`, which after `runPkgInitM` continues with `seedCells`,
`resolveSeedArgs`, `bindParams`, `allocDecls` and `pinResultLocs` and has no equation on main — G11
as asked is met, and the remaining distance to `Seeded` is their R8 symbolic work as their design
prices it. Stated gap: the opposite direction, from a successful init run to silent labels,
would need the off-apply emptiness lemma `printOut? c = none → stepFn ctx s c ch = .ok (c', s', ch', l)
→ l.out = []`, a whole-`stepFn` case analysis that is not on main; what a successful run gives is the
config-form `runInitConfig_ok_noPrint`.

## 5. The goroutine pool

Goroutines run on a pool (`MultiConfig`, `Multi.lean`). One pool step, `stepMulti`, returns a
`StepEvent := { who, action, label }`: which goroutine stepped, what kind of step the pool took
(including spawns and channel pairings), and the full `StepLabel`. The whole-program drivers are
`execProgLoop` / `execProgLoopOut`, and `runProgramPoolOutM` is the one `golean native-json-run`
calls. The relational half — the labelled pool relation `StepML`, its 48 frozen statements and
their proofs — was retired with the relational layer on 2026-10-20 (tag
`relational/last-main-2026-10-20`, `docs/ARCHIVE.md`); no relation-level pool theorem is in the
build. What IS in the build, relation-free and over the executable driver only (restored
2026-10-21, fix round F1): the **single-goroutine bridge** — `execProgLoop_single` and
`single_embedding` (a one-goroutine pool run of `execProgLoop` is the sequential run at fuel plus
`seqOpCount`), `stepMulti_single`/`stepThread_single`, `execProgLoop_aborted` (`PoolFacts.lean`);
the sequential-to-pool **projections** carrying output and terminals across
(`execProgLoopOut_single_wide`/`_prefix`/`_terminal`, `pool_run_single_prefix`, `seqOut_of_prefix`;
`PoolProjection.lean`); and the driver trace and **observation vocabulary** (`Pool.Run`,
`run_iff`, `ProgramRun`, `program_run_iff`, `Observation`, `observation_iff`,
`refusal_is_not_observation`, `fuel_is_not_observation`; `PoolFacts.lean`). The chain
`Prefix → execStmtLoop (run_ok_iff) → execProgLoop (single_embedding) → runProgramPoolOutM
(program_bridge)` therefore holds end to end for one goroutine. The bridge from `execProgLoop` to
the CLI's output-folding driver `execProgLoopOut` (raft-proofs G9) is `execProgLoopOut_snd`
(`Multi.lean`): the outcome component of `execProgLoopOut` IS `execProgLoop`; the output content on
one goroutine is `execProgLoopOut_single_prefix` (the `Prefix` labels' fold). `execProgLoopOut_snd`
(on main since 2026-09-05, commit `6a73d02d`) is pinned and required since 2026-10-21;
`execProgLoopOut_single_prefix`, `execProgLoopOut_single` and `seqOut_of_prefix` are required by the
core audit (by name, not pinned — their statements live in the kept module `PoolProjection.lean`). An accumulator law was added beside them: `execProgLoopOut_acc`
(`PoolFacts.lean`: the output component is the accumulator followed by the run's own fold from the
empty string — the fold only appends; the CLI always starts from `GoString.empty`) and its pair form
`execProgLoopOut_eq_execProgLoop`.

## 6. The choice tape

Where Go permits several behaviours, the machine consults a **choice site**. The census is
the datatype `ChoiceSite` (`State.lean`): map iteration, append and conversion capacity, the
scheduler at boundaries, post-op and back-edge preemption, the main-exit window, `select`
clause and waiter picks, `TryLock`'s spurious failure, unsequenced panic order, the `unseq`
scheduler, a panic-text pair, the re-panic marker, and `rand.Intn`. Every consultation goes
through **one** combinator, `Choices.consumeAt site bound`. It pops the tape only when
`bound ≥ 2`; a bound-≤-1 consult is inert (`Choices.consumeAt_le_one`). The tape is a plain
`List Nat` (`Choices`), and it is threaded outside the `Store`.

- **Slot 0 is the canonical member** (`ChoiceSite.canonicalSlot0`, one documented row per
  site). The empty or exhausted tape therefore gives the machine's default behaviour, usually
  gc's realized point.
- **Replay is by record.** A label's `picks` can be re-drawn exactly (`replays`, §4).
- **What the tape does not cover.** The tape covers only points classified (a) ENVELOPED in the
  latitude inventory (`docs/2026-08-11_latitude-inventory.md`). Points classified (b) PINNED
  or (b-n) NARROWED are fixed to one behaviour; some are known to differ from gc (E3, E7, R19).
  Points classified (d) UNKNOWN are not analysed. Allocation is deterministic, so location ids
  are not a choice. The platform is fixed (§9). The tape's raw pop wraps out-of-range entries
  and ignores leftovers (`docs/cli.md` §6.1).

## 7. The observation and the differential

A run returns a `Readout` (`State.lean`: the result values and the program's fd-2 output), or
a `Stop` with the output printed so far. The CLI renders this as `golean-observation-v1`
(`docs/cli.md` §4). The differential runs each corpus row under `go run` at go1.26.5 and under
the interpreter, then compares the two observations with `golean observation-eq`. A row runs
in one of four lanes (`docs/coverage-suite-structure.md`). **Strict** compares one Go run with
the default-tape run, checking invariance across several tapes. **Membership** requires every
Go sample to be a member of the enumerated set (`golean coverage-observations`).
**Confluent** certifies that the set has one member, then compares strictly. **Racy**
certifies that every enumerated path ends in the race refusal (`--expect-status race`). In proof vocabulary, an observation is `Obs`/`SlowObs` (`EnumSpec.lean`); refusals and
fuel-out are not observations (`Stop.status`, §8). The evidence
relation is observed ⊆ modeled ⊆ permitted. The differential tests the left inclusion. The
right inclusion is argued in the latitude inventory, row by row, at the rule sites (§11 of the
inventory).

## 8. Stops: Go behaviour versus apparatus

`Stop` (`Value.lean`) is one of three things: `refusal`, `terminal` or `fuelOut`. Its status
words come from `Stop.status`.

| class | constructor | status | is it Go behaviour? |
|---|---|---|---|
| terminal | `Terminal.panic` | `panic` | yes: an unrecovered run-time panic |
| terminal | `Terminal.fatal` | `fatal` | yes: an unrecoverable throw (sync misuse) |
| terminal | `Terminal.deadlock` | `deadlock` | yes: gc's detector (latitude C9, pinned) |
| terminal | `Terminal.raceDetected` | `race` | the program is racy; refused per run by doctrine, oracle `go run -race` |
| refusal | `Refusal.unsupported` | `unsupported` | no: the named frontier of the model |
| refusal | `Refusal.stuck` | `stuck` | no: the program is outside the lowering contract (a frontend bug) |
| refusal | `Refusal.internal` | `error` | no: a machine invariant broke (a machine bug) |
| — | `Stop.fuelOut` | `fuel-out` | no: the bounded run ended first (a model artifact) |

A refusal has no successor (`Finish.abortRefused`, `ClassRefusal`), so the `Prefix` theorems are
partial-correctness statements across a refusal. A refusal is never counted as a pass.

## 9. The customer surface and the re-pin offer

The pinned statement set `BridgeSet.lean` (one `example` per pinned statement, 605 `example`s at the
end) left the build with the relational layer on 2026-10-20 (tag
`relational/last-main-2026-10-20`, `docs/ARCHIVE.md`). The surface kept on main is
`Prefix`/`Finish` (§4) and the `stepFn_eqns` equation library (`Equations.lean`,
`EquationsAttr.lean`), gated by `scripts/check-equations`: the client `Tests/EquationClient.lean`
proves its facts from the equations alone, every equation is enrolled, and `stepFn` is never
unfolded. Two additions for the raft-proofs customer (backlog row 47, 2026-10-21), each pinned
verbatim in `Tests/GoCoreContract.lean` §D and required by the core audit: `runInitConfig_cases`
(`InitDriverFacts.lean`) relates the initialiser's driver to `execStmtLoop` and `Prefix` up to the
init-phase print refusal, with no premise, so the seeded entry's initialisation is a `Prefix`
(G11), with `runPkgInitM_ok_of_prefix_silent` as the converse from one witnessed silent run;
`execProgLoopOut_snd` (`Multi.lean`) is the G9 bridge — the outcome of the CLI's output-folding driver
is `execProgLoop` — now pinned, with `execProgLoopOut_acc`/`execProgLoopOut_eq_execProgLoop`
(`PoolFacts.lean`) as an accumulator law beside it. A third addition (backlog row 48, 2026-10-23,
raft-proofs G16): `GoLean/GoCore/TableMonotonicity.lean` — the sub-table relation
`ProgramCtx.SubTables` (the same `typeDefs`, `globals` and `typeDisplays`; `funcs`, `methods`,
`methodSets` and `promotions` sublists of the whole's; the whole's key discipline `TablesKeyed`,
which the decoder enforces; the slice's PER-KEY closure `SliceClosed`: a kept method-set record's
carrier keeps every method and promotion the whole states for it, each with its `Func`, and a kept
`Func` keeps its `MethodInfo` — exactly what the customer's `extract_wire.py` already produces;
the first cut's `Error`/`String`/interface-requirement/per-receiver closures and whole `methodSets`
are gone since the raise stopped deciding the rendering mark, below) and `stepFn_mono`,
`prefix_mono`, `finish_aborted_mono`, `execStmtLoop_ok_mono`, `execStmtLoop_panic_mono`: a
successful step, a labelled run, an abort's finish and the sequential driver's completion or
panic under a slice of the tables are the same under the whole — pinned in
`Tests/GoCoreContract.lean` §D and frozen in the comparator contract (family `g16`, thirteen
statements — these five, the seven first-match lookups `findFunctionIn?_mono`,
`methodInfoByFuncId?_mono`, `methodDecl?_mono`, `promotion?_mono`, `methodSetCoverage?_mono`,
`resolveMethod?_mono`, `callee?_mono`, and `enterFramePickV_mono` — since 2026-10-25 — lane `gate/contract-pins-1025`, on the [USER] ruling that the per-key
relation of train 17 is final; they sat in a §E Provisional outside the contract while the relation
was redesigned) with the lookups and the frame-entry funnel it rests on, required by the core audit. Refusals are not claimed (a slice refuses where the whole
dispatches; a slice without the carrier's record refuses where the whole decides from it).

The change that made the per-key relation provable ([USER]-ruled 2026-10-23, backlog row 48,
option 1; lane `core/g16-raise-mark-1023`): the raise of a boxed payload no longer decides its
preprint rewrite mark. `panicEntryOf` is table-free (no context argument): a boxed payload is
marked `Rewrite.raised` (the `runtime.Error` twin and unboxed values `.none`, as before), and
the preprint phase's walk at `.stop` DECIDES it in one extra machine step
(`phaseMark`, the `.stop` arm's decision step — `panicking_stop_raised`; no draw, trace or
output), in gc's order: `Error() string` first → `.pending Error` (a found `Error()` is a definite
answer whatever the record says); else the method-set record is required — its absence is a
refusal by name (BUG-053) — then `String() string` → `.pending String`, else `.none`; the phase step then runs as before on a
`.pending` entry (`panicking_stop_pending`, now with the mark as a premise), and a settled chain
aborts (`panicking_stop_settled`, over `splitNewestUnsettled?` — the cursor is the newest
`.raised` or `.pending` entry). Observations are unchanged (the differential corpus and the
eval tests are the check); a `Prefix` over an abort of a boxed payload is one step longer per such
entry, with the entry's mark `.raised` until that step. The reach on SLICED or hand-built wires
(never on a decoded whole wire, where every carrier has a record) shrinks in two places, both
deliberate: a payload whose type has `String()` but no `Error()` with its record dropped refuses
by name where the raise-time mark answered, and a non-head entry of an unrecorded carrier refuses
where it was fail-open (`docs/2026-10-03_panic-preprint-audit.md` F3). For the symbolic route,
`phaseMark_string` and `phaseMark_nonCarrier` (`Equations.lean`, §D pins, the contract) discharge
the decision step's premise for a `string` or any non-carrier payload.

A fourth addition (backlog row 50, [USER]-ruled 2026-10-25, option 1; raft-proofs G19; lane
`frontend/g19-sort-intercept-1025`): the `sortSlice` machine op — `slices.Sort(s)` at an INTEGER
element kind, which the frontend lowers to `Stmt.sortSlice` again (a deliberate partial reversal,
for integer kinds only, of the 2026-09-04 ruling that retired the intercept; every other shape —
a non-integer element kind, `defer`/`go` of the function value — stays gc's generic) — and its
SPECIFICATION in `Equations.lean`, pinned in `Tests/GoCoreContract.lean` §D, required by the core
audit and in the comparator contract: `exec_sortSlice` (the plan arm), `applyStmtOp_sortSlice` and
`retV_stmtOpK_sortSlice` (the apply and the apply step written out over the memory primitives —
`valueAsSlice`, `Mem.loadSlice`, `intElems`, `Mem.storeRun` from visible index 0 of the run
`sortLe` sorted by value — the tape untouched, no pick, the label the reads then the writes), and
their inversions `applyStmtOp_sortSlice_spec` / `retV_stmtOpK_sortSlice_spec`: after a successful
apply (or a step from the apply position to `.next k'`) the run written back is a `List.Perm` of
the run read, `List.Pairwise (· ≤ ·)` by integer value — the sorted permutation of the window, in
place; elements beyond `len` and every other cell are untouched by construction of `storeRun`.
The sort laws they rest on (`insertLe_perm`, `sortLe_perm`, `insertLe_pairwise`,
`sortLe_pairwise`, the integer instance `sortLe_int_perm` / `sortLe_int_pairwise`) and the
operand check's read-back (`intElems_map_int`, `intElems_ok_eq`) are theorems of the same module.
One observation class the op adds (BUG-132, a red pin pending the owner's ruling; review fix round F1,
2026-10-25): the op records every element of the window as read AND written — a conservative access set —
so the race detector refuses `race` on a read concurrent with the sort of an already-ordered window where
gc's pdqsort writes nothing and `go run -race` is green; the verdict is a differential observation (row
`race/sort-op/sorted-window-concurrent-read`, expected `ok`). The write set is not narrowed, because pdqsort
may write an element it leaves in place and a dropped write would be a false `ok`. raft's sorts are on local
temporaries, unaffected.

Since 2026-10-23 (release-readiness row 43, [USER]-ruled) that kept surface is a COMPARATOR
CONTRACT: `Contract/Challenge.lean` restates every one of its theorems (the count by family is
`scripts/gen-contract --check`'s summary line, which this page does not copy: the shake review
of 2026-10-26 caught the copied figure stale within the train that introduced it) — every theorem of
`Equations.lean` (the `signalStep_*` rows,
`runProgramSetup_noInit`, the `allocDecls_*`/`bindParams_*`/`setup_*` facts and the rest are plain
theorems of the module), the 27 public theorems of `InitDriverFacts.lean` (G11), the five
`Prefix`/`Finish` laws above, the six output-fold statements, `enterFrame_declared`, the fourteen
`Choices.consumeAt*` laws and, since 2026-10-25, the thirteen G16 table-monotonicity statements above
(the list, read from the built environment: `scripts/contract-names.lean`)
— as frozen text with `sorry` holes, under alias names `GoLean.Contract.<rest>`; the generated
`GoLean/Contract/Solution.lean` presents GoLean's own theorems under the same names with their own
types; and `lake comparator` (`comparator.json` at the root; the `--diff`-tier speedbump
`scripts/check-comparator`, the claim-point run of `docs/release.md` §3) judges that each statement
is syntactically what the challenge says (Lake's comparison of the two exports; binder names and
binder annotations ignored), on standard axioms, with the solution replayed through the kernel. An
edit to a kept theorem's statement is a mismatch naming the theorem; the challenge is updated
deliberately, with a changelog row. The limit: in-repo the frozen text is re-elaborated against the
LIVE definitions, so a drift that enters through a definition's signature (an inserted implicit or
default argument, an `abbrev`) moves both sides and is caught only across a pin, by the consumer's
`--challenge-from-export` route (`scripts/contract-export`); definitions (`Prefix`, `Finish`,
`replays`, `stepFn`) are shared by both sides in-repo, not frozen. The §D pins of
`Tests/GoCoreContract.lean` stay as the build-time text witness of the same set.

The logic repository pins a commit, currently the tag `logic-offer/2026-10-03`. Each change that
affects a consumer-visible behaviour or the kept surface is a line in the post-offer changelog
(`docs/changelog/20d3946d-WINDOW.md`), including this retirement; a re-pin past it must drop
the relational imports. The last offer is `docs/2026-10-03_offer-to-logic-team.md`.

## 10. Stated limits

- **Setup is a premise.** Whole-program setup is not derived from the step; its no-globals,
  no-initializer case is the equation `runProgramSetup_noInit`, and the general setup
  equations were retired with the relational layer.
- **Printing during package initialization is refused** (`initPrintRefusal?`, `Machine.lean`).
- **`NoRefusal` and the sequential classification apply to the sequential driver only.** A `go`
  statement leaves that domain. No relation-level pool statement is in the build; the pool
  statements that are (§5: the single-goroutine bridge and projections, the driver's run and
  observation vocabulary — `PoolFacts.lean`, `PoolProjection.lean`) are stated over the executable
  pool driver alone, and `NoRefusal` and the sequential classification do not extend to a run with
  a `go` statement.
- **Concurrency granularity.** The machine steps at its own granularity. Some wide operations
  are single steps (latitude inventory U-5). Reducing this to Go's access granularity is an
  explicit open obligation, not a theorem (the `NPDRF.lean` statement of the registry-point
  reduction left with the relational layer; the 2026-10-03 offer already listed it as unusable,
  its limit 9).
- **Fixed platform.** The one instance is `Platform.gcAmd64` (`Platform.lean`): gc on
  linux/amd64, with 64-bit `int`, gc's layout, and per-op float rounding. Portability is a
  separate contract (latitude inventory §11).
- **The lowering carries no correctness theorem** (§1).
- The full limit list given to the consumer is in `docs/2026-10-03_offer-to-logic-team.md` §4,
  as amended by the post-offer changelog. Open fidelity bugs are in `docs/BUGS.md`.
