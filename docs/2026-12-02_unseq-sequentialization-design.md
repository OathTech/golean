# Sequentializing an `unseq` sweep: design note (PROPOSAL)

2026-12-02, [AGENT] lane `design/unseq-forced-1202`. A proposal for the owner; nothing here is
built. The direction is the [USER]'s (relayed by the raft-proofs session 2026-12-01, and taken
up by the [USER] here 2026-12-02: design condition (A) ahead of the customer's measurement,
as a theorem worth offering either way).

**Scope agreed with the customer 2026-12-02** (its session's answers, relayed — a consumer's
statement of what it would use, at the [USER]'s request that the two sessions agree; §7): the
GRAPH-LEVEL part of §4 only. BUILT: `GoLean/GoCore/UnseqForced.lean` — `guardSkip`, `Reach`,
`next?`, `forced`, `forced_ready`, `unseqGuard_status`. NOT built, no consumer: statements 1 and
3 of §4, a run-level statement, and all of (B). Decisions D1 and D2 are settled by that scope as
recommended; D3 and D4 stand as recommended.

## 1. The question

An `unseq` sweep runs a graph of occurrences under a scheduler that, at each pick, consults the
choice stream at bound `|ready|` (`stepUnseqNext`, `StepFn.lean`; site `unseqNext`). When can a
sweep be replaced by a sequential program? Two conditions were proposed:

- **(A) forced**: at every scheduler status the sweep can reach, at most one occurrence is
  ready. Then the scheduler never draws (a consult at bound ≤ 1 pops nothing and records
  nothing: `Choices.consumeAtE_le_one`) and the order of occurrences is a function of the graph
  and of the guards' outcomes.
- **(B) independent**: several occurrences are ready but their effects commute. Then the result
  does not depend on the picks, but the stream IS consumed and the picks ARE recorded.

This note designs (A). §6 says what (B) would need and why (A) may not cover the customer's
graphs.

## 2. What the scheduler is, read from the code (`be8601c7`)

The sweep frame is `.unseqK g thenB st tg env ph k`: the graph, the completion statement, one
`UnseqStatus` per occurrence (`active` / `done` / `skipped`), the table of frozen target plans,
the sweep's environment, a phase (`pick` / `run i` / `wait i`) and the tail.

- **Enter** (`stepUnseqEnter`): static checks (`wellFormed?`, `unseqEntryCheck?`), then one cell
  per binder in a pushed scope; status all `active`, phase `pick`.
- **Pick** (`stepUnseqNext … .pick`): refuse an invalid join (`skippedDep?`); if nothing is
  active, check the completion's consumers (`unproducedConsumer?`) and hand the phase-2 stores
  to the ordinary store spine, then `thenB`; otherwise consult at bound `(g.ready st).length`
  and move to `run i` for the picked ready occurrence; refuse if nothing is ready.
- **Run / wait**: the body runs. A value head, an invocation, a receive, an allocation and a
  wide built-in run as ordinary machine code UNDER the frame and return to it; a load, a target
  plan and a guard are one step.
- **The status changes in exactly two ways.** An occurrence that completes becomes `done`
  (`st.set i .done`). A guard that decides against its region skips the region
  (`skipRegion`), marks the region's completion occurrence `done`, and becomes `done`
  (`unseqGuard`). No occurrence ever returns to `active`.
- A panic or a refusal inside an occurrence ends the sweep: the frame is unwound, not resumed.

So the STATUS is a small transition system of its own: from `st`, an occurrence `i ∈ g.ready st`
runs, and the next status is a pure function of `g`, `st`, `i` and — for a guard only — of which
way it decided. `ready`, `skipRegion`, `allSettled` and the rest are already total, computable
functions on lists (`Unseq.lean`). Nothing about stores or values is needed to talk about it.

## 3. Why a statement-level rewrite is NOT proposed

The customer's first wish was `linearize : UnseqGraph → Stmt → Option Stmt` with «the sweep
runs like this statement». Reading the bodies against the statement syntax, that is not
available today:

- **Frozen target plans have no statement form.** A `target` occurrence produces a `TargetRef`
  into the frame's table and a `load` reads through it; a phase-2 store writes through it. A
  `Stmt` resolves its targets inside one assignment, in that assignment's own order. Every
  sweep that assigns anything has `target` occurrences, so excluding them excludes the sweeps
  that matter. Giving plans a statement form means new syntax in the trusted interpreter.
- **A value head's store is not an assignment's store.** `stepUnseqValue` writes the binder
  cell with `Mem.store`; `Stmt.assign` goes through `storeTarget` and `Mem.storeThrough`, which
  retags. They agree on most values and not by construction.
- **A guard's region need not be contiguous** in the forced order, so `ifThenElse` over it is
  not always the same program.
- **Step counts and labels differ**, so «equal» would have to mean equal final configuration,
  store, stream, picks, output and concatenated trace — a relation between runs, with the
  refusal points (the static checks, `unproducedConsumer?`, the anchor freeze) excluded.

None of this is needed for the customer's use: its lifter works from the sweep's own step
functions and can emit sequential code itself once the ORDER is known to be a function. So the
proposal is at that level.

## 4. What is proposed

One new module beside the machine (`GoLean/GoCore/UnseqForced.lean`), proofs and pure
definitions only; nothing the machine runs changes.

**Definitions.**

- `UnseqGraph.guardSkip g st i out` — the status after guard `i` decides against its region:
  what `unseqGuard` computes, as a function (with an equation tying it to `unseqGuard`).
- `UnseqGraph.Reach g : List UnseqStatus → Prop` — the statuses the scheduler can reach: the
  initial one; from a reachable `st` and `i ∈ g.ready st`, `st.set i .done`; and, when `i` is a
  guard with completion binder `out`, also `g.guardSkip st i out`.
- `UnseqGraph.next? g st := (g.ready st)[0]?` — the occurrence a forced scheduler runs.
- `UnseqGraph.forced g : Bool` — computed: walk from the initial status, require
  `(g.ready st).length ≤ 1` at each status, follow the one ready occurrence, branch both ways
  at a guard; fuel = the number of occurrences (each step retires at least one `active`
  occurrence, none comes back). At most `2^(number of guards)` paths.

**Statements.**

1. **No draw at one status** (needs no `forced`): if `(g.ready st).length ≤ 1`, the pick step is
   an equation with the stream returned UNTOUCHED and NO pick record — it goes to `run i` for
   `g.next? st = some i`, to phase 2 when settled, or to the named refusals. A consumer that
   can evaluate `ready` at its concrete statuses can use this alone.
2. **`forced` is sound**: `g.forced = true → g.Reach st → (g.ready st).length ≤ 1`.
3. **The machine stays in `Reach`**: an invariant on the frame's own data,
   `SweepInv g st ph` (`Reach g st`, and in phase `run i` / `wait i` the occurrence `i` is ready
   at `st`), preserved by each of the three step functions — stated on their results: whenever
   `stepUnseqNext` or `stepUnseqValue` answers a configuration that is this sweep's frame, the
   new status and phase satisfy it. `stepUnseqEnter` establishes it.
4. **The corollary a lifter uses**: for a forced graph, at every pick of the sweep the step is
   statement 1's equation — no draw, and the occurrence is `g.next? st`.

These are the «equation at the level of the sweep's own step functions» the customer named as
sufficient. With them a sweep over a forced graph is, step by step, a deterministic sequence
that branches only at guards.

**Not proposed now: the run-level statement** («along any `Prefix` from the sweep's entry, no
step at this frame draws»). It needs the machine's stack discipline as a theorem — that code
running under a frame leaves the frame as it is until control returns to it or unwinds past it
— which does not exist as a named fact today. It also has to be about THIS frame: an invoked
function may run a sweep of its own that does draw. See D3.

## 5. Decisions for the owner

- **D1. Level.** Sweep-level, as in §4 (recommended), or a statement-level `linearize`. The
  second needs new statement syntax for frozen plans — an edit to the trusted interpreter and
  the frontend's wire — or a restriction that excludes every sweep with an assignment.
- **D2. What `forced` quantifies over.** Both outcomes of every guard, as the customer asked
  (recommended: it is decidable from the graph alone and errs on the safe side; a guard outcome
  that cannot happen for value reasons may make a graph read as not forced). Statement 1 is
  there for a consumer that knows more.
- **D3. The run-level statement.** Not now (recommended): no consumer has asked for it, and it
  costs a stack-discipline theorem. If wanted later it is built on statements 1 to 3.
- **D4. Contract.** Nothing frozen until a consumer has used the statements once (the rule
  already followed for the renaming development).

## 6. Expectation, and (B)

A caution before the customer's measurement arrives. Go leaves the order of operand evaluation
unspecified among non-call operands, so in `a.x == b.x && …` the two reads of each comparison
are both ready at once: the ready set has two members and the graph is NOT forced, although the
result plainly does not depend on the order. The three functions the customer named
(`isHardStateEqual`, `MustSync`, `ConfState.UnmarshalMessage`) look like that shape. If so, (A)
is a true and cheap theorem that does not reach them, and (B) is the one they need.

What (B) would take, for scoping later:

- a notion of what an occurrence touches. The access trace is the natural carrier; the
  statements so far do not relate traces, and the binder cells are private to the sweep, which
  helps;
- a commutation lemma for two ready occurrences with disjoint footprints (a diamond), and from
  it «every schedule reaches the same final status, store and values» for SUCCESSFUL sweeps;
- an account of the stream: the same number of draws at the same bounds on every schedule is
  NOT automatic (the ready-set sizes along two schedules of the same graph can differ), so the
  honest statement gives the draws as a function of the schedule taken, or restricts to graphs
  where the sizes agree;
- panics: with two occurrences that can both panic, which panic is raised depends on the
  schedule. The exact statement is for successes; for panics it is «some occurrence's panic».

A first useful special case of (B) is narrower and much cheaper: ready occurrences that are all
LOADS or pure value heads of cells no ready occurrence writes — reads commute with reads.

## 7. The customer's measurement and answers (2026-12-02, relayed)

**Measurement.** Of the 24 sweeps in its lowered program, two are forced — `isHardStateEqual`
and `MustSync`, both `&&` / `||` chains over METHOD CALLS: the calls are ordered by `after`
edges and each right-hand side is a guard's region. (§6's expectation was wrong for these two:
it assumed bare field reads.) The third sweep of its target, `*x.AutoLeave = decodeBool(v)`, is
not forced: a call and the store target's operand evaluation are ready together. The other 21
are not forced either: two to six field-read value heads ready at once beside ordered calls. No
sweep in the subject has a `load`, a receive or a `wide`.

**What it would use.** Its first rung's sweep rule is already proved against the three step
functions and yields its own lifted loop, which consults the stream with the machine's own
`consumeAtE` at `(g.ready st).length`. So linearization is, for it, an equation between its own
lifted programs, proved by induction along the forced order. From GoLean it wants ONE definition
of forced: `guardSkip` with the equation tying it to `unseqGuard`, `Reach`, `next?`, a `forced`
that reduces on a closed graph (structural recursion on fuel; `false` on a malformed path), and
its soundness. It would not use an equation at `stepUnseqNext`, a frame invariant, or a
run-level statement.

**On (B).** It would not apply it in its lifter at all: commutation of two occurrence bodies is a
fact about a callee or about aliasing, and the lifter uses schematic facts only, so an unforced
sweep stays in scheduler form. Independence would be argued above the lift, per function, and
that layer is not started. If it is: the status-level diamond and the pure scheduler replay
(§6) are the parts wanted from GoLean, with guard outcomes as a function of the occurrence
index; the commutation theorem is better stated over its lifted loop. The pairs that actually
occur as ready together are value-head against value-head and value-head against call, so the
one-step read bodies a machine-side lemma could discharge cheaply cover almost nothing real;
and successes alone would not be enough in the end (a field read through a nil pointer beside a
call is the realistic panic).


## 8. The linear check (2026-12-03)

**The defect.** `forcedFrom` recurses into BOTH outcomes of every guard, so a chain of `k`
guards costs about `2^k`. The raft-proofs session measured it on its copy (relayed): 2 guards
0.23 s, 5 guards 3.0 s, 7 guards 28.9 s, 8 guards a timeout.

**Why no walk over reachable statuses is linear.** The reachable set is itself that large: a
region that closed stays `done` or `skipped` for the rest of the sweep, so `k` independent
guards give about `2^k` distinct reachable statuses. Memoising `forcedFrom` would not help; the
check has to be sound by an argument, not by visiting the skipped sides.

**The criterion** (`GoLean/GoCore/UnseqForcedFast.lean`, [AGENT] lane `core/unseq-fast-1203`;
the shape agreed with the customer, relayed). Walk ONE path, the one on which every guard
decides FOR its region: `pathFrom` / `path` (the statuses met while exactly one occurrence is
ready, ending settled). At each guard on it, compute the status the guard leaves when it decides
AGAINST its region (`guardSkip`) and require that this status (i) is `clean` — no active
occurrence sits in the region of a `skipped` guard; (ii) has no skipped value dependency
(`skippedDep?`, the machine's own refusal); (iii) read with `skipped` as `done` (`norm`), is a
status of the same path. `resume?` answers the index of that status, so a guard's region is the
path segment between the guard and its resume index; `forcedFast` is the conjunction over the
path. Cost: one path of at most `occs.length + 1` statuses and one `skipRegion` per guard —
polynomial in the graph, no dependence on the number of guard outcomes. A six-guard chain
(19 occurrences) checks by `decide` in under two seconds; ten guards in about twelve.

**The named relation.** `Below st Y`: the same length, the same ACTIVE occurrences, what is
`done` in `st` is `done` in `Y`, and `Y` has no `skipped` entry. The ready set reads the status
only through «active», «the guard is done», «the prerequisite is settled» and «the producer is
done»; under `Below` the first and third agree outright, and the second and fourth agree once
`st` is `clean` and has no skipped value dependency. So `ready_eq_of_below : Below st Y →
g.clean st → g.skippedDep? st = none → g.ready st = g.ready Y` (and `ready_subset_of_below`
from `Below` alone). The invariant `reach_below`: every reachable status is `Below` a path
status, `clean`, with no skipped value dependency. Its skip step is `guardSkip_below`: from two
statuses related by `Below`, `skipRegion` marks the same active occurrences (an induction over
its fold of `skipOnce`, carrying «same active set; for an active occurrence, its guard is
`skipped` on one side iff on the other»). The corollaries mirror `forced`'s: `forcedFast_ready`,
`forcedFast_ready_eq`, `forcedFast_settled_of_ready_nil`. Beside them: `reach_length`, and
`skippedBy` / `reach_skipped` (a reachable status has `skipped` entries only at occurrences
some guard on the path can skip — what `Below` does not preserve).

**`forced` stays.** `forcedFrom` / `forced` and their theorems are unchanged and remain the
specification of «forced». No equivalence between `forcedFast` and `forced` is stated or proved
(the customer does not want one): both are sound for the same conclusion about `Reach`, which is
what a consumer uses. The plan of the proof held as written; nothing had to be added to
`forcedFast` beyond the three checks above.

**The completion's consumers** (the customer's second request, relayed, 2026-12-03). At a
settled status the machine also requires `unproducedConsumer? st thenB = none`: every binder a
phase-2 store reads and every cell the completion statement mentions has a producer that is
`done`, not `skipped`. That reads exactly what `Below` forgets, and checking it at every end of
the order tree is exponential again. The linear sufficient condition: (a) `skippedBy g p`, the
occurrences ANY guard on the path can skip (for each path status with a ready guard, the
`skipped` entries of its `guardSkip`); (b) `reach_skipped`: under `forcedFast`, a reachable
status has `skipped` entries only inside `skippedBy` — the skip step of the simulation already
shows that an entry `skipped` in the real result was skipped before or is skipped on the path
side; (c) `consumersSafe g thenB`: every consumed binder (the value binders of `g.stores` and
`thenB.names.filter g.isCell`, the set `unproducedConsumer?` blames) has a producer outside
`skippedBy`; (d) `forcedFast_consumers : g.forcedFast → g.consumersSafe thenB → g.Reach st →
g.allSettled st → g.unproducedConsumer? st thenB = none` — such a producer is not active
(settled), not `skipped` (b), and is in range, so it is `done`. Sufficient, not necessary: a
binder whose producer some guard can skip is refused even if every path that skips it also
fails earlier.
