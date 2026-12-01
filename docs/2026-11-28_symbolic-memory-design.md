# Memory is symbolic: design note

2026-11-28, [AGENT] lane `design/symbolic-memory-1128`. Written as a proposal for the owner.
**Decided 2026-11-28 ([USER]): the six recommendations of §4 are agreed as written** — the
partial injection with closure as the premise; the identity on globals; stop below the pool for
now; refusals by constructor with free text; the readout as an exclusion; nothing frozen in the
contract until the customer has used the first statements once. What is built is §6.

The direction is the [USER]'s (2026-11-27, restated 2026-11-28): the semantics should not let a
program's behaviour depend on WHICH address a cell happened to get, and that should be a theorem.
The owner also asked that the customer be asked which form is useful to it. The raft-proofs
session answered on 2026-11-28; its answer is that session's recommendation, relayed, not an
owner decision, and §2 follows it where it is specific.

## 1. Why the customer wants it

raft-proofs lifts programs through layers. In its current layer a local whose address is never
taken stays in the store as a `HeapCell.dead` hole, so the addresses of the layer above equal the
machine's. The next layer removes the holes. The two stores then have different sizes, and the
live cells of one sit at different numbers in the other, with the holes interleaved. To relate
runs across that step the customer needs the machine's operations to commute with a renaming of
addresses.

## 2. The statement proposed

**The renaming.** A partial injection `π : Addr → Option Addr` between the LIVE cells of two
stores. It is not a bijection of one address space, not a shift, and not required to preserve
order. It acts on a location by renaming the base address and keeping the path, and through that
on values, heap cells, environments, continuations, configurations, access traces and step
labels.

**The relation.** Two states are related under `π` when every address in the domain of `π` holds
a cell whose image under `π` is the cell at the image address, and the two configurations are
each other's image. Cells outside `π` (dead cells, on either side) are not constrained.

**The premise is closure, not `NoDead`.** Every address that occurs in the related values, cells,
frames and continuation is in the domain of `π`. The customer's stores have dead cells by
construction, so a `NoDead` premise would make the theorem unusable for it. Closure replaces the
bound `locSup ≤ nextAddr` of `StateWf` in this role.

**The conclusion, per operation.** For related, closed inputs:

- the left side returns a result exactly when the right side does, and then there is `π' ⊇ π`
  under which the results are related and closed. `π'` extends `π` only by the addresses the
  operation allocated: the fresh address on the left is related to the fresh address on the
  right, and these are different numbers (each is its own store's size);
- the choice stream consumed, the stream left and the pick records are EQUAL on the two sides.
  A `PickRecord` is a site, a bound and a pick and holds no address;
- a panic on one side is the same panic, with the same text, on the other;
- a refusal (`stuck`, `unsupported`, `internal`) on one side is a refusal on the other. The
  proposal is to state the same constructor and leave the text free, because about 130 refusal
  texts print a location with `repr` (§3, E).

**Levels, in order.** (1) The memory primitives: `Mem.load`, `Mem.store`, `Mem.storeElems`,
`Mem.storeRun`, `Store.alloc`, `Store.allocCell`, the map and channel payload accessors.
(2) The operators: the wide operators and their value forms, `applyStrictOp`, the resolution half
of `enterFrame`, the map-iteration and unsequenced helpers, the channel, sync and atomic
operators. (3) One `stepFn` step. (4) `Prefix`. (5) The pool step, with the race detector's state.
The customer needs (1) and (2): its layers are their own monads and call these functions
directly, so a statement about `stepFn` cannot be applied to them. (3) and (4) are the headline
for GoLean and follow from (2).

## 3. Where an address number is used today

Read from the code on `main` (d103936c). "Equality only" means the renaming commutes with it
because `π` is injective.

**A. Real dependences. Each needs a decision in §4.**

1. **Globals are absolute addresses in the program text.** `Expr.global gid` evaluates to
   `.addr (.base ⟨gid⟩)` (`StepFn.lean`, the `.global` arm), after a check `gid < heap.size`. The
   rest of the program text holds no address (`Expr.locSup_eq_zero_all`). So the renaming cannot
   move a global unless it also acts on the program.
2. **The race detector keeps its shadow sorted by address.** `shadowSet` (`Race.lean`) inserts by
   `compare` on `ShadowKey`, through `Ord` instances derived for `Addr` and `Loc` (`Ops.lean`).
   The order is there so that the dedup engine's structural equality merges states that differ
   only in the order keys were first touched. The verdict itself uses equality and path overlap
   only, and the refusal text is fixed. Under a renaming that does not preserve order, the two
   shadows are permutations of each other, not images.
3. **The observation prints address numbers.** `locJson` (`CLI.lean`) writes the address `id` of
   every pointer, slice, map and channel base into the observation JSON that `observation-eq`
   and the enumerators compare. The seeded readout (`seedRelative?`, `Seed.lean`) uses order and
   subtraction on addresses.

**B. Setup only.** `seedGlobals` requires an empty heap and checks that the i-th global lands at
address i. The seed loader computes addresses as base plus offset. A theorem about steps starts
after setup and does not meet these.

**C. Bounds, which a closed renaming never trips.** `Store.updateCell` and `Heap.lookup` test an
address against the heap's size; a dead cell is `stuck`. Under closure every address used is
live on both sides, so both sides pass.

**D. Equality only.** Pointer `==` compares canonical locations. Channel `==` compares bases.
Map keys are found by a linear scan with `valueEq`, entries are kept in insertion order, and the
candidates of a map iteration are the cell's order filtered by entry stamps, which are insertion
counters and not addresses. The consult widths that compare values (`repanicCollapseWidth`,
`preprintCollide`) use structural equality. Waiters are matched by location equality and ordered
by goroutine index. The race state's channel, sync and atomic tables are association lists in
insertion order.

**E. Refusal text.** About 130 `stuck` / `unsupported` / `internal` messages render a location or
a value with `repr`. A pointer as an uncaught panic payload has no rendering and ends in such a
refusal, with the address in its text. None of this is Go-observable.

**F. No dependence found.** A location is an address plus a path; there is no address
arithmetic, and a slice's backing is one cell with an index offset. The `print` builtins refuse
pointer, interface, slice, map, channel and function operands by name. There is no
pointer-to-integer conversion (`uintptr` is an integer kind only), no `unsafe`, no `%p`. No panic
text interpolates an address. No address is hashed in the semantics (the dedup engine hashes
`nextAddr` for speed; its equality is structural).

The customer listed five places it expected a leak. Printing a pointer: refused by name (F).
Pointer to integer: does not exist (F). Pointers as map keys: equality only, insertion order (D).
Blocks addressed by arithmetic: none, a location is an address plus a path (F). `nextAddr` in a
value or a bound: it is the fresh address at allocation, the bounds of C, and the `StateWf`
bound that closure replaces.

## 4. Decisions for the owner (all six agreed as recommended, [USER] 2026-11-28)

1. **The form.** A partial injection between live cells with closure as the premise, as in §2.
   Recommended, on the customer's input. A total bijection or a shift would be easier to prove
   and would not serve the customer.
2. **Globals (A1).** Either the theorem requires `π` to be the identity on the globals' addresses,
   or the renaming also acts on the program. Recommended: the identity premise. The customer's
   hole removal does not move globals, and the other option makes the program part of the
   relation everywhere.
3. **The race shadow's order (A2).** Three options. (a) Stop below the pool: levels 1 to 4 do not
   touch the detector, and the customer asked for 1 and 2. (b) Relate the two detectors' shadows
   as images up to permutation, which is true today and keeps the code as it is. (c) Change the
   shadow to a representation with no order on addresses, which edits the trusted detector and
   the dedup engine's merging. Recommended: (a) now, (b) when level 5 is taken; (c) is a
   trust-surface change and is not proposed.
4. **Refusals.** Same constructor, free text, as in §2. The weaker "refuses if and only if
   refuses" is what the customer says it needs; the stronger form costs little once the proofs
   exist.
5. **The readout (A3).** State it as an exclusion: the final observation is equal up to `π`, and
   the JSON, which prints numbers, is not claimed equal. No change to the observation format is
   proposed.
6. **What is frozen in the contract.** Proposed: nothing until levels 1 and 2 have been used by
   the customer once, then those statements.

## 5. Cost and order of work

The definitions come first: the renaming's action on values, cells, environments and
continuations (large mutual inductives), the relation, closure, and the extension order on
renamings. Then the levels of §2 in order. Levels 1 and 2 for the seven wide operators' value
forms are the smallest piece that unblocks the customer, and they are a good test of the
definitions: allocation, a multi-cell write, a stream consult and a normalizing store all occur
there. `applyStrictOp` is the largest single piece. All of it is proof beside the machine; none
of it edits the trusted interpreter under the recommendations above.

If a proof at any level needs the renaming to preserve order, or needs a number, that is a
dependence this inventory missed. It gets named here as a finding rather than assumed away.

## 6. What is proved so far (2026-11-30)

On branch `design/symbolic-memory-1128`, in the build, not contracted. Each statement is in one
direction (the left side answers ⇒ the right side answers, renamed); the converse is the same
statement at the inverse renaming (`Renaming.IsInv`, `Store.Rel.inv`). From `RenamePanic.lean` on,
a statement has two clauses (`Sim`): successes related, and a recoverable panic the same panic.

| module | statements |
|---|---|
| `GoLean/GoCore/Rename.lean` | the definitions (`Renaming`, `Loc.rename`, `GoValue.rename`, `HeapCell.rename`, `Store.Rel`), monotonicity in extension, `Store.Rel.allocCell`, inversion (`Renaming.IsInv`, the computable `Renaming.invBelow`, `…rename_inv`, `Store.Rel.inv`) |
| `GoLean/GoCore/RenameMem.lean` | loads: `loadLoc_rename`, `Mem.load_rename` |
| `GoLean/GoCore/RenameNorm.lean` | the normalizer: `normalizeValueForTy_renameComm`; the box walk `GoValue.boxesNormal_rename` |
| `GoLean/GoCore/RenameStore.lean` | writes and allocation: `writeAt_rename`, `storeLoc_rename`, `Mem.store_rename` (the same renaming before and after), `Store.alloc_rename` (the renaming extended by the two fresh addresses) |
| `GoLean/GoCore/RenameRun.lean` | element runs and slices: `Mem.loadElems_rename`, `Mem.storeElems_rename`, `Mem.loadRun_rename`, `Mem.storeRun_rename`, `Mem.loadSlice_rename`; `SliceValue.Renamed` |
| `GoLean/GoCore/RenameBuild.lean` | a value with no location in it is its own image (`GoValue.rename_of_locSup_zero`); related loops end related (`forIn_list_rel`); `buildAppendBackingValue_rename` |
| `GoLean/GoCore/RenameWide.lean` | the seven targeted wide operators: `applyStmtOpValueCore_planWith_rename`, `applyStmtOpValue_planWith_rename` (at any target check), `applyStmtOpValue_rename`; the outcome relation `WideRel` — the value renamed and the stores related under `π`, or under `π` extended by the two stores' next addresses; the residual choice stream and the pick records EQUAL, and which renaming it is determined by whether the heaps grew; the right-to-left corollaries `Store.alloc_rename_inv`, `applyStmtOpValue_rename_inv` |

| `GoLean/GoCore/RenamePanic.lean` | the panic clause (`PanicSim`: the left side's panic is the right side's, same text): `loadLoc_panicSim`, `Mem.load_panicSim`, `Mem.loadElems_panicSim`, `Mem.loadRun_panicSim`, `Mem.loadSlice_panicSim`, the plans' `applyStmtOpValue_planWith_panicSim`, and `applyStmtOpValue_rename_panic`. Stores, allocation and the normalizer never panic, so they have no clause |
| `GoLean/GoCore/RenameThrough.lean` | pointer equality under an injective renaming (`Loc.canon_rename`, `Loc.canon_beq_rename`); the declared leaf type and the retag decision (`cellLeafTy_rename`, `cellRetag?_rename`); `Mem.storeThrough_rename` |
| `GoLean/GoCore/RenameStrict.lean`, `RenameEq.lean`, `RenameStrictMore.lean`, `RenameConv.lean`, `RenameAssert.lean`, `RenameMap.lean`, `RenameArrayLit.lean`, `RenameStrictAll.lean` | **every strict operator**: `applyStrictOp_sim`, ONE statement quantified over the operator and proved by an exhaustive match — under `π.Injective`, `Store.Rel π s s'` and renamed operands, `Sim (StrictRel π s s') (applyStrictOp ctx s leafOf op vs) (applyStrictOp ctx s' leafOf' op vs')`: a success is a success with the value renamed and each side's store unchanged, a panic is the same panic (`Sim`, `StrictRel`). `leafOf` is arbitrary on each side (traces are not related); no premise about globals; no operator excluded (`bytesFromString` / `runesFromString` are refused by `applyStrictOp` itself and belong to `applyStrictOpPick`). Beneath it: Go's `==` (`valueEq_sim`), conversions (`convertValueToTy_sim`), type assertion with its panic text (`typeAssertPanicMessage_payload`), map lookup (`mapEntryIndex?_sim`), slicing, indexing, `len`/`cap`, literals, `min`/`max` |
| `GoLean/GoCore/RenameTarget.lean` | assignment targets: `storeTarget_sim` (a pointer, field, index or map-element store; the same renaming before and after), with `TargetRef.rename`, `completeTargetRef_rename`, `resolveChain_sim`, `mapAssignValue_plan_sim`, `Mem.mapWrite_rename`, `mapEntries_sim` |
| `GoLean/GoCore/RenameRhs.lean` | the comma-ok sources: `applyRhsOp_sim`, one statement over the source; `mapLookupValue_sim` |
| `GoLean/GoCore/RenameSync.lean` | the sync operators: `applySyncOp_sim`, one statement over the operator at the SAME environment and continuation on both sides (`SyncCfgRel`); excluded by name through `SyncOp.frameFree`: `Once.Do`'s begin and a TRY head with a result target, which deliver through the environment. The fatal throws are not stated (neither a success nor a recoverable panic) |
| `GoLean/GoCore/RenameDispatch.lean` | call resolution, the part of `enterFrame` that reads values: dynamic dispatch (`dynamicDispatch?_sim`, the resolved receiver renamed — `Dispatched.rename`), promoted method expressions (`promotedCallee_sim`) and the receiver walk (`receiverAt_sim`, `promotionWalk_sim`); the frame entry's nil-receiver panic text and its consult width are EQUAL on renamed arguments (`nilValueMethodText?_rename`, `nilValueMethodWidth_rename`, `entryPanicText_rename`) |
| `GoLean/GoCore/RenameStmt.lean` | **every wide statement operator**, target included: `applyStmtOp_sim`, ONE statement over `StmtOp` by an exhaustive match, no exclusion — `Sim (StmtRel π s s') (applyStmtOp ctx s ch op nt vs) (applyStmtOp ctx s' ch op nt vs')`. `StmtRel`: the same residual stream and pick records, the stores related under `π` or under `π` extended by the two stores' next addresses. The panic clause holds at ANY target (nil, or no address): the two sides' target checks agree (`targetCheck_pair`, `CheckPair`), and the plan panic lemmas of `RenamePanic.lean` are stated at two agreeing checks. `print` accepts only operands that hold no address (`renderPrint_rename`) |
| `GoLean/GoCore/RenameIter.lean` | map iteration: `mapRangeStartSets_sim` (the base renamed, the start ids the same), `mapIterLiveEntries_sim`, `mapIterCandidates_sim` (entries related one by one, in the same order, with the same ids), `mapIterMandatoryRemains_rename`; the self-normalization check does not see addresses (`isNormalForTy_rename`) |
| `GoLean/GoCore/RenamePick.lean` | the strict apply with the stream: `applyStrictOpPick_sim`, one statement over the operator (`PickRel`: stream and picks equal, value and stores as `WideRel` — the string conversions allocate their backing); the unsequenced scheduler's frozen-anchor check: `unseqUnfrozenPlan?_isSome`, an equation on `isSome` (its text prints a location) |

Not yet stated:

- the refusal clause of §2 (same constructor) — the customer does not need it (its session's
  comment of 2026-11-30, relayed), so it is deferred, not planned next;
- the access trace as a renamed object (`Mem.store_rename` gives the right side's trace
  explicitly; the other statements leave it existential);
- the left frame as part of these statements (cells outside the renaming untouched, a dead cell
  stays dead) — the existing frame laws (`storeLoc_frame`, `applyStmtOpValue_frame`) say it of
  each side separately;
- the globals premise as a named predicate (first needed where a global's address is produced,
  in the step's evaluation of `Expr.global`, not in any operator so far);
- the operators the customer listed (its session's request of 2026-11-30, relayed) are all
  stated as of this section's date. What remains is everything that needs an ENVIRONMENT or a
  CONTINUATION renamed — levels 3 to 5 of §2: `bindIterVars`, `enterFrame`'s frame building,
  `Once.Do`'s begin and a TRY head with a result target, the unsequenced scheduler's plans
  (`unseqTargetPlan`, `unseqStorePlan`), and the step itself, with the globals premise.

Observations made while proving the strict operators (none is a dependence there):

- channel `==` compares the raw base locations (the derived equality on `ChanValue`), where
  pointer `==` compares canonical locations; both are equality only;
- `dynamicTypeNameForMessage` renders a value that is neither `nil` nor an interface box with
  `repr`, which would print an address into a type-assertion panic text. In `typeAssert` that arm
  is unreachable (`typeAssertValue` refuses such an operand first). Its other callers have to be
  checked where they are reached (`applyRhsOp`'s comma-ok assertion never builds the text).
- `nilValueMethodText?` builds the nil-receiver panic text from a nil payload's dynamic type
  only: no address reaches it;
- `mapDelete` erases with the library's `Array.eraseIdx!`, which answers the EMPTY array out of
  bounds; the index is always one `mapEntryIndex?` returned, so that arm is not reached, and the
  renaming statement holds in it anyway;
- `print` refuses every operand that holds an address (pointer, slice, map, channel, interface,
  func), by name, so a successful `print` is on operands that are their own image.

## 7. Above the operators: environments, continuations, the step (PROPOSAL, 2026-11-30)

[AGENT] lane `design/symbolic-step-1130`. A proposal for the owner. **Decided 2026-11-30
([USER]): 7 (the order) and 8 (growth in the determined form) as recommended; 9 to 11 are open.**
Built so far (lane `core/symbolic-env-1130`, `GoLean/GoCore/RenameEnv.lean`): `LocalEnv.rename`
with its lookup / declare / pushScope laws, `Renaming.extendRange`, `Grows`, and frame entry
(`enterFrame_sim`).

CORRECTION to §7.1, 2026-11-30: the customer's session answered (relayed, not an owner decision)
that its layers do NOT call the environment-taking operators — they bind each variable
themselves, and at a frame entry their upper store grows by fewer cells than the lower, so a
both-sides-grow-by-k statement is not one they can apply. So nothing in §7 has a waiting
consumer; all of it is GoLean's own step and run theorems.

**RETIRED 2026-12-01 ([AGENT] proposal, lane `gate/coherence-1201`, for the owner's confirmation at
the merge ask):** the built part named above, `GoLean/GoCore/RenameEnv.lean`, left the build — §8
records that nothing of §7 has a consumer. It is revived from the tag
`coherence/last-main-2026-12-01` (`docs/ARCHIVE.md`, «Retired 2026-12-01»): restore the file and
its import in `GoLean.lean`; `RenameBase.lean` no longer imports it. The text below still names
its definitions (`LocalEnv.rename`, `Grows`, `enterFrame_sim`) as the proposal's vocabulary.

**PAUSED 2026-11-30 ([USER]):** no more of §7 is built until the customer has reported what it
consumed and what it needs. Decisions 9 to 11 stay open and need answers only if the step is taken up.

### 7.1 What is left, and for whom

Two different consumers.

**The customer (the rest of level 2).** Its layers call operators directly. The ones still
missing all take or return a `LocalEnv`, and need nothing else renamed:

- frame entry's commit: `enterFrame` / `enterFramePick` / `enterFramePickV` (`bindParams`,
  `allocDecls`, `pinResultLocs`; the resolution half is done, `RenameDispatch.lean`);
- `bindIterVars`;
- the deliveries into assignment targets that resolve through the environment: `tryDeliver`
  (a TRY head with a result target), `Once.Do`'s begin — the two exclusions of
  `applySyncOp_sim`;
- the unsequenced scheduler's helpers: `unseqAtom(s)`, `unseqCellLoc`, `unseqLoad`,
  `unseqTargetPlan`, `unseqGuard`, `unseqStorePlan`.

**GoLean's own headline (levels 3 and 4).** One `stepFn` step, then `Prefix`. This needs the
action on frames, continuations and configurations, and the operator families the customer did
not ask for: `applyChanOp`, `applySelect`, `applyAtomicOp`, and the panic machinery
(`recoverResult`, `markNewestRecovered`, the repanic and preprint consults, `signalStep`, the
delivery functions).

### 7.2 Definitions proposed

All in the style of §2: a PARTIAL function that answers exactly when every address that occurs
is in the renaming.

- `Scope.rename`, `LocalEnv.rename`: the locations renamed, the names and the scope structure
  kept. `LocalEnv.lookup`, `declare` and `pushScope` commute with it by equations.
- `Entry.rename` (a frame entry: the callee, the frame environment, the pinned result
  locations); `PanicEntry.rename` (the payload renamed, the flags and the rewrite kept — the
  relation the customer already uses on its side); `EvClause.rename`.
- `Frame.rename` over the 35 frame constructors, `Cont.rename` element-wise, `Config.rename`.
  The program text inside a frame is left as it is: it holds no address
  (`Expr.locSup_eq_zero_all`; a global is an index, §3 A1).
- `Renaming.extendRange π n n' k`: `π` extended by the `k` pairs `⟨n+i⟩ ↦ ⟨n'+i⟩`, with
  `extend` its `k = 1` case and a composition law (`k` then `j` is `k + j`).
- One outcome relation for anything that allocates, `Grows π s s' k π' s₁ s₁'`:
  `π' = π.extendRange s.heap.size s'.heap.size k`, both heaps grew by exactly `k`, and
  `Store.Rel π' s₁ s₁'`. `WideRel` and `StmtRel` are its `k ≤ 1` cases; they stay as stated,
  with a bridging lemma each.

### 7.3 Statements proposed

- **Frame entry.** `enterFrame_sim`: `Sim` with the entries related under `π'` and
  `Grows … k …`, where `k` is the callee's parameter count plus its result count for a `run`
  entry and `0` for a re-dispatch. The same stream and picks for the two `Pick` forms.
- **The other environment operators**, each in the same form at RENAMED environments; with
  them the two exclusions of `applySyncOp_sim` go away.
- **One step.** `stepFn_sim`: under `π.Injective`, `Store.Rel π s s'`,
  `Config.rename π c = some c'` and the globals premise of decision 9,
  when `stepFn ctx s c ch` answers `(c₁, s₁, ch₁, label)` the right side answers
  `(c₁', s₁', ch₁, label')` with `Grows π s s' k π' s₁ s₁'`, `Config.rename π' c₁ = some c₁'`,
  and the label's picks and output equal. A machine-level panic is a CONFIGURATION
  (`.panicking`), so it is covered by the success clause; this is where the operators' panic
  clauses get used. Proposed extra clause: `.deadlock` on the left is `.deadlock` on the right
  (a blocked configuration is blocked on both sides) — the run level needs it to relate endings.
- **Runs.** `Prefix` and `Finish` commute, by induction on the count, the renaming growing by
  `extendRange` along the run.

### 7.4 Decisions for the owner

7. **Order.** (A) the customer's environment operators; (B) the step; (C) runs. Recommended as
   listed: A is small (about the size of the targets landing) and is the only part anyone is
   waiting for. B is the largest piece of the whole programme — every arm of `stepFn`, 35 frame
   constructors, three operator families not yet touched. Whether to do B and C now, later or
   not at all is the owner's call; they are GoLean's headline, not a customer need.
8. **The shape of growth.** Determined (`extendRange` with the exact `k`) or existential
   (`∃ π' ⊇ π`). Recommended: determined. The customer asked for «k fresh pairs in order», and
   composing steps needs no search for a witness. Cost: each allocating lemma also states a
   count.
9. **The globals premise at the step** (decision 2 made concrete). FINDING: there is no
   predicate in the repository saying the program text's global indices are below the globals
   count; the bound is only the decoder's check, and the step's `gid < heap.size` test compares
   against heaps of DIFFERENT sizes on the two sides. Two options.
   (a) A premise on the configuration's head only: if `c` is evaluating `.global gid`, then
   `π ⟨gid⟩ = some ⟨gid⟩`. It is the weakest premise that makes the step statement true and
   costs nothing.
   (b) `π` is the identity below `n`, plus a new syntactic predicate «every global index in the
   configuration and in the program is below `n`», with a preservation theorem through every
   step.
   Recommended: (a) for the step. A run needs the premise at every configuration it passes;
   (b) is the way to discharge that, and is proposed only if and when level 4 is taken. A
   consumer with its own bound on the text can discharge (a) directly.
10. **How the step statement lands.** Either with a named exclusion that shrinks over landings
    (as `SyncOp.frameFree` did), or per-arm lemmas land as they are proved and the closing
    statement over `Config` lands once, with no exclusion. Recommended: the second. A step
    theorem with excluded arms is not the headline, and the per-arm lemmas are true statements
    on their own.
11. **Traces and labels.** Picks and output equal; the access trace NOT related, as in every
    statement so far. Consequence, accepted under decision 3: level 5 (the pool and the race
    detector) cannot be reached from these statements without going back to relate traces.
    Recommended: keep it so. If level 5 is ever wanted, relating traces is its first step and a
    large one.

Decision 6 stands: nothing is frozen in the contract until the customer has used the statements.

### 7.5 Risks seen in the reading

- **`==` on panic payloads.** `preprintCollide` and `repanicEqualNext` compare payloads with
  `GoValue.eqb` (the `BEq` instance). It is equality only, so it should commute with an
  injective renaming, but only its soundness is proved today (`GoValue.eqb_sound`); a
  commutation lemma is new work, of the kind `valueEq_sim` was.
- **What stays outside every statement:** refusals and fatal throws. An uncaught panic whose
  payload is a pointer ends in a refusal that prints the address; that is a refusal, so it is
  not claimed.
- **The `go` statement and the blocked configurations** are in `stepFn`'s text but their
  meaning is the pool's. They get checked when reached; if an arm cannot be stated below the
  pool it is named here, not assumed.
- If any arm turns out to need the renaming to preserve order, or a number, that is a
  dependence §3 missed and is recorded as a finding (§5's rule).

## 8. The customer's report, and what was added for it (2026-12-01)

The raft-proofs session reported on 2026-12-01 (relayed; its fast check, with its full check and
an independent review then running) that its symbolic-address layer is built across its whole
target on the statements of §6 at `6766c679`: no statement had the wrong shape, and no rule of
its own needed an environment or a continuation renamed. So §7 has no consumer and stays paused.

**Consumed, by name** (the list to freeze first, when anything is frozen under decision 6):
`applyStrictOp_sim`, `applyStrictOpPick_sim`, `applyStmtOp_sim`, `applyStmtOpValue_rename`,
`applyStmtOpValue_rename_panic`, `applyRhsOp_sim`, `applySyncOp_sim`, `storeTarget_sim`,
`completeTargetRef_rename`, `resolveChain_sim`, `dynamicDispatch?_sim`, `promotedCallee_sim`,
`nilValueMethodWidth_rename`, `entryPanicText_rename`, `mapRangeStartSets_sim`,
`mapIterCandidates_sim`, `mapIterMandatoryRemains_rename`, `unseqUnfrozenPlan?_isSome`,
`Store.alloc_rename`, `Mem.store_rename`, `Mem.storeThrough_rename`, `Mem.storeThrough_noPanic`,
`writeAt_rename`, `loadLoc_rename`, `Mem.load_sim`, `normalizeValueForTy_renameComm`,
`normalizeValueForTy_sim`, `defaultValue_rename`, `valueAsLoc_sim`, `valueAsMap_sim`,
`sliceIndexLoc_sim`, `mapLookupValue_sim`, `SliceValue.renamed_of_rename`, `Loc.rootPath_rename`,
`GoValue.rename_mono`, `Loc.rename_mono`, `renameList_mono`, `renameOptLoc_mono`,
`Store.Rel.bounds`, `Store.Rel.invBelow_isInv`, `GoValue.rename_inv`, `Loc.rename_inv`,
`HeapCell.rename_live`, `GoValue.rename_of_locSup_zero`, the `renameList` length / cons / nil
inversions, `renameEntries_length`, and the forms `Sim.bind`, `Sim.pure`, `Sim.of_stuck`,
`OptRel`. Not used: the `_inv` corollaries of the value forms, the plan-level panic lemmas,
`isNormalForTy_rename`, and everything of §7.

**Added on its wish-list** (`GoLean/GoCore/RenameBase.lean`, lane `core/symbolic-customer-1201`):

| asked | statement |
|---|---|
| the base case, the non-vacuity witness | `Store.Rel.idBelow`: a store with no dead cell and every location below its size is related to itself under `Renaming.idBelow s.heap.size`, which is injective (`Renaming.idBelow_injective`) and fixes every address below the size, so every global (`Renaming.idBelow_of_lt`). It was promised with the strict operators and had not been stated |
| `unseqReadTarget` | `unseqReadTarget_sim` |
| the one-cell store through an assignment target | `Mem.storeThrough_single_rename`, on `Store.single ty old` (one value cell at address 0), the cell's value and the stored value renamed, the cell's own address NOT in the renaming — so not an instance of `Mem.storeThrough_rename`. Premise: an inverse of the renaming (`Renaming.IsInv`), needed because the right side must refuse the strict store where the left does. Beneath it the equations `storeLoc_single`, `cellLeafTy_single` and `storeLoc_single_rename`, and `cellRetag?_rename_of_leafTy` (the retag decision from equal leaf types alone) |
| small facts | `valueAsBool_sim`, `deferrableCallee_rename`, `loadRoot_sim`, `TargetRef.rename_mono`, `Store.Rel.allocCell_right` / `_left` (a cell pushed on one side only) |
| functions that read only which names are bound | `pinResultLocs_ok_iff` (it answers exactly when every result name is bound, with the bound locations in order), `unseqEntryCheck?_congr` |
| the value forms as one statement | `applyStmtOpValue_sim` |

Observation: no function of the customer's 597-function target uses `Once.Do` or a `TryLock`
with a result target, so the exclusion in `applySyncOp_sim` costs it nothing today.

**Added after the customer's second message (2026-12-01):** `GoValue.rename_injective` and
`GoValue.eqb_rename` (with `GoValue.eqb_refl`, `GoValue.eqb_iff`), handed over by the customer's
session with its proofs — structural equality answers the same on values and on their images, the
lemma §7.5 named as missing for the panic-payload comparisons. And, outside the renaming
development but for the same start-state theorem of the customer's (its last standing
hypotheses): the heap never shrinks (`GoLean/GoCore/HeapSize.lean`: `stepFn_heap_size_le`,
`Store.SizeGe`, `seedGlobals_size`) and one step preserves well-formedness
(`GoLean/GoCore/StepWf.lean`: `stepFn_wf`, `Prefix.machineWf`, the init drivers,
`seedGlobals_wf`) — the step-level form of what the per-operation `_wf` lemmas of `StateWf.lean`
were written for, absent since the relational layer's retirement (2026-10-20). Agreed by the
[USER] 2026-12-01 as a statement about the model: its address handling is sane.

