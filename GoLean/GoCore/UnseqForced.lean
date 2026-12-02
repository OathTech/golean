import GoLean.GoCore.StateWf

/-!
# Forced `unseq` graphs: a sweep whose scheduler never has a choice

[AGENT lane design/unseq-forced-1202], 2026-12-02
(`docs/2026-12-02_unseq-sequentialization-design.md`; the scope agreed with the raft-proofs
session the same day, relayed: the GRAPH-LEVEL part only, so that there is one definition of
«forced» and not one per consumer).

The scheduler's status is a transition system of its own. From a status `st`, a ready occurrence
`i` runs and becomes `done` (`st.set i .done`); a guard that decides AGAINST its region instead
skips the region, marks the region's completion occurrence `done`, and becomes `done`
(`UnseqGraph.guardSkip`, which is what the machine's `unseqGuard` computes:
`unseqGuard_status`). `UnseqGraph.Reach` is the set of statuses reachable that way from the
initial one, over BOTH outcomes of every guard.

A graph is FORCED when at every such status at most one occurrence is ready
(`UnseqGraph.forced`, a `Bool` by structural recursion on fuel, so it reduces on a closed
graph). Then the scheduler's consult is at bound ≤ 1 everywhere, which pops nothing and records
nothing (`Choices.consumeAtE_le_one`, `State.lean`), and the occurrence run next is
`UnseqGraph.next?`. The soundness statement is `UnseqGraph.forced_ready`.

`forced` answers `false` on a malformed path: unsettled work with nothing ready, a guard whose
completion binder has no producer, a ready index outside the graph. It walks with fuel
`occs.length`; that this fuel always suffices (each step retires an active occurrence) is NOT
proved here — soundness does not need it, and a graph on which `forced` reduces to `true` is
forced whatever the fuel.

Not here, by agreement: no statement about `stepUnseqNext` beyond the guard's status, no
run-level statement, nothing about occurrences that are ready together (the «independent»
condition of the design note, §6).
-/

namespace GoLean.GoCore

open GoLean

namespace UnseqGraph

/-- The status after guard `i` decides AGAINST its region, `out` its completion binder: the
region skipped, the completion occurrence `done`, the guard `done`. `none` when `out` has no
producer (the machine refuses there). -/
def guardSkip (g : UnseqGraph) (st : List UnseqStatus) (i : Nat) (out : VarId) :
    Option (List UnseqStatus) :=
  (g.producer? out).map fun ci => ((g.skipRegion st i).set ci .done).set i .done

/-- The statuses the scheduler can reach: the initial one; a ready occurrence completes; a
ready guard decides against its region. Both outcomes of every guard are followed. -/
inductive Reach (g : UnseqGraph) : List UnseqStatus → Prop
  | init : Reach g g.initStatus
  | done {st : List UnseqStatus} {i : Nat} : Reach g st → i ∈ g.ready st →
      Reach g (st.set i .done)
  | skip {st st' : List UnseqStatus} {i : Nat} {o : UnseqOcc} {test : VarId} {w : Bool}
      {out : VarId} : Reach g st → i ∈ g.ready st → g.occs[i]? = some o →
      o.body = .guard test w out → g.guardSkip st i out = some st' → Reach g st'

/-- The occurrence a scheduler with at most one ready occurrence runs. -/
def next? (g : UnseqGraph) (st : List UnseqStatus) : Option Nat := (g.ready st)[0]?

/-- `forced` from a status, with fuel: at most one occurrence ready here and at every status
that follows, over both outcomes of a guard. Out of fuel, or with nothing ready, the status must
be settled. -/
def forcedFrom (g : UnseqGraph) : Nat → List UnseqStatus → Bool
  | 0, st => g.allSettled st
  | fuel + 1, st =>
      match g.ready st with
      | [] => g.allSettled st
      | [i] =>
          match g.occs[i]? with
          | none => false
          | some o =>
              match o.body with
              | .guard _ _ out =>
                  forcedFrom g fuel (st.set i .done)
                    && (match g.guardSkip st i out with
                        | some st' => forcedFrom g fuel st'
                        | none => false)
              | _ => forcedFrom g fuel (st.set i .done)
      | _ :: _ :: _ => false

/-- **A forced graph**: from the initial status the scheduler never has two occurrences ready. -/
def forced (g : UnseqGraph) : Bool := g.forcedFrom g.occs.length g.initStatus

/-- At a status `forcedFrom` accepts, at most one occurrence is ready. -/
theorem forcedFrom_ready {g : UnseqGraph} {fuel : Nat} {st : List UnseqStatus}
    (h : g.forcedFrom fuel st = true) : (g.ready st).length ≤ 1 := by
  cases fuel with
  | zero =>
    simp only [forcedFrom] at h
    simp [ready_nil_of_allSettled h]
  | succ fuel =>
    simp only [forcedFrom] at h
    split at h
    · rename_i hr; simp [hr]
    · rename_i i hr; simp [hr]
    · cases h

/-- Every reachable status of a forced graph is accepted at some fuel. -/
theorem forcedFrom_of_reach {g : UnseqGraph} (hf : g.forced = true) {st : List UnseqStatus}
    (hr : g.Reach st) : ∃ fuel, g.forcedFrom fuel st = true := by
  induction hr with
  | init => exact ⟨_, hf⟩
  | @done st i _ hi ih =>
    obtain ⟨fuel, h⟩ := ih
    cases fuel with
    | zero =>
      simp only [forcedFrom] at h
      rw [ready_nil_of_allSettled h] at hi
      cases hi
    | succ fuel =>
      simp only [forcedFrom] at h
      split at h
      · rename_i hrd; rw [hrd] at hi; cases hi
      · rename_i i' hrd
        rw [hrd] at hi
        cases List.mem_singleton.mp hi
        split at h
        · cases h
        · split at h
          · rw [Bool.and_eq_true] at h
            exact ⟨fuel, h.1⟩
          · exact ⟨fuel, h⟩
      · cases h
  | @skip st st' i o test w out _ hi ho hb hs ih =>
    obtain ⟨fuel, h⟩ := ih
    cases fuel with
    | zero =>
      simp only [forcedFrom] at h
      rw [ready_nil_of_allSettled h] at hi
      cases hi
    | succ fuel =>
      simp only [forcedFrom] at h
      split at h
      · rename_i hrd; rw [hrd] at hi; cases hi
      · rename_i i' hrd
        rw [hrd] at hi
        cases List.mem_singleton.mp hi
        simp only [ho, hb, hs, Bool.and_eq_true] at h
        exact ⟨fuel, h.2⟩
      · cases h

/-- **`forced` is sound**: at every reachable status of a forced graph at most one occurrence is
ready. -/
theorem forced_ready {g : UnseqGraph} (hf : g.forced = true) {st : List UnseqStatus}
    (hr : g.Reach st) : (g.ready st).length ≤ 1 := by
  obtain ⟨fuel, h⟩ := forcedFrom_of_reach hf hr
  exact forcedFrom_ready h

/-- At a reachable status of a forced graph the ready set is empty or the one occurrence
`next?` names. -/
theorem forced_ready_eq {g : UnseqGraph} (hf : g.forced = true) {st : List UnseqStatus}
    (hr : g.Reach st) : g.ready st = [] ∨ ∃ i, g.ready st = [i] ∧ g.next? st = some i := by
  have h := forced_ready hf hr
  unfold next?
  match hrd : g.ready st with
  | [] => exact .inl rfl
  | [i] => exact .inr ⟨i, rfl, rfl⟩
  | _ :: _ :: _ => rw [hrd] at h; simp at h

/-- At a reachable status of a forced graph with nothing ready, nothing is active: the sweep is
at its completion, never at the «active work, nothing ready» refusal. -/
theorem forced_settled_of_ready_nil {g : UnseqGraph} (hf : g.forced = true)
    {st : List UnseqStatus} (hr : g.Reach st) (hn : g.ready st = []) : g.allSettled st = true := by
  obtain ⟨fuel, h⟩ := forcedFrom_of_reach hf hr
  cases fuel with
  | zero => simpa only [forcedFrom] using h
  | succ fuel => simpa only [forcedFrom, hn] using h

end UnseqGraph

namespace Machine

variable {ctx : ProgramCtx}

/-- **The status a guard leaves**: `done` when it decides for its region, `guardSkip` when it
decides against. -/
theorem unseqGuard_status {s s' : Store} {g : UnseqGraph} {env : LocalEnv}
    {st st' : List UnseqStatus} {i : Nat} {test out : VarId} {w : Bool} {tr : AccessTrace}
    (h : unseqGuard ctx s g env st i test w out = .ok (st', s', tr)) :
    st' = st.set i .done ∨ g.guardSkip st i out = some st' := by
  unfold unseqGuard at h
  simp only [bind_eq_ok] at h
  obtain ⟨loc, -, ⟨tv, t₁⟩, -, b, -, h⟩ := h
  split at h
  · cases h
    exact .inl rfl
  · simp only [bind_eq_ok] at h
    obtain ⟨loc', -, ⟨s₂, t₂⟩, -, h⟩ := h
    split at h
    · rename_i ci hci
      cases h
      exact .inr (by simp only [UnseqGraph.guardSkip, hci, Option.map_some])
    · cases h

end Machine

/-! ## Two closed graphs, by reduction

The shape of `a.f() == b.f() && a.g() == b.g()` (calls ordered by `after`, the right-hand side a
region of the guard): forced. A value head beside a call with no edge between them: not forced.
These guard the definition (and its fuel) against a silent `false`. -/

namespace UnseqForcedExamples

private def call (name : String) (bind : VarId) (after : List String := [])
    (region : Option String := none) : UnseqOcc :=
  { name, body := .invoke [bind] (.funcVal ⟨"f"⟩ #[]) [.var 0], after, region }

private def andChain : UnseqGraph :=
  { cells := [3, 4, 5, 6, 7, 8, 9].map fun i => ⟨i, .bool⟩
    occs := [
      call "call0" 3,
      call "call1" 4 ["call0"],
      { name := "op2", body := .eval 5 (.eqCmp .bool (.var 3) (.var 4)) },
      { name := "guard3", body := .guard 5 true 6, after := ["call1"] },
      call "call4" 7 [] (some "guard3"),
      call "call5" 8 ["call4"] (some "guard3"),
      { name := "op6", body := .eval 9 (.eqCmp .bool (.var 7) (.var 8)), region := some "guard3" },
      { name := "join7", body := .eval 6 (.var 9), region := some "guard3" }] }

example : andChain.forced = true := by decide

private def callBesideRead : UnseqGraph :=
  { cells := [50, 51].map fun i => ⟨i, .bool⟩
    occs := [
      call "call2" 51,
      { name := "field0", body := .eval 50 (.var 2) }] }

example : callBesideRead.forced = false := by decide

end UnseqForcedExamples

end GoLean.GoCore
