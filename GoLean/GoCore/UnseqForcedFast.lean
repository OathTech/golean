import GoLean.GoCore.UnseqForced

/-!
# A linear check that an `unseq` graph is forced

[AGENT lane core/unseq-fast-1203], 2026-12-03
(`docs/2026-12-02_unseq-sequentialization-design.md` §8; the defect reported by the raft-proofs
session and the criterion agreed with it, relayed).

`UnseqGraph.forced` (`UnseqForced.lean`) follows BOTH outcomes of every guard, so a chain of `k`
guards costs about `2^k`; and the set of reachable statuses is itself that large (a region that
closed stays `done` or `skipped` for the rest of the sweep), so no walk over reachable statuses
is linear. `forced` stays as the specification. This module adds `UnseqGraph.forcedFast`, which
walks ONE path — every guard deciding FOR its region (`UnseqGraph.path`) — and, at each guard on
it, checks that the status the guard leaves when it decides AGAINST its region (`guardSkip`)
is, once `skipped` is read as `done` (`norm`), a status further along the same path
(`UnseqGraph.resume?`, which answers where).

Soundness is a simulation, not a visit of the skipped sides: every reachable status `st` is
`Below` a path status `Y` (same active occurrences; `Y` has no `skipped` entry), and the ready
set reads only what `Below` preserves, given two side conditions that the check maintains: no
active occurrence sits in the region of a skipped guard (`clean`), and no active occurrence
value-depends on a skipped producer (`skippedDep?`, the machine's own refusal). So
`g.ready st = g.ready Y` (`ready_eq_of_below`), and the path has at most one ready occurrence
at each status by construction. The invariant is `reach_below`; the corollaries are
`forcedFast_ready`, `forcedFast_ready_eq`, `forcedFast_settled_of_ready_nil`.

`Below` does not preserve done-versus-skipped, which the completion's consumer check
(`unproducedConsumer?`) reads. For that: `skippedBy` lists every occurrence some guard on the
path can skip, `reach_skipped` says a reachable status has `skipped` entries only there, and
`consumersSafe` / `forcedFast_consumers` give the linear sufficient condition.

No equivalence between `forcedFast` and `forced` is stated or proved (by agreement).
Everything is structural recursion over lists, so the checks reduce on a closed graph.
-/

namespace GoLean.GoCore

open GoLean

namespace UnseqGraph

/-! ## The definitions -/

/-- A status with `skipped` read as `done`. -/
def norm (st : List UnseqStatus) : List UnseqStatus :=
  st.map fun s => match s with
    | .skipped => .done
    | s => s

/-- No ACTIVE occurrence sits in the region of a guard whose status is `skipped`. -/
def clean (g : UnseqGraph) (st : List UnseqStatus) : Bool :=
  (List.range g.occs.length).all fun j =>
    match g.occs[j]? with
    | some o =>
        !(st[j]? == some .active) ||
          (match o.region with
           | some gn => !(g.statusOf st gn == some .skipped)
           | none => true)
    | none => true

/-- The ENABLED-ONLY walk: from `st`, the statuses met when every ready occurrence completes
(`done`), a guard included, as long as exactly one is ready; it ends at a settled status. `none`
when two occurrences are ready together, or the walk stops (nothing ready, or out of fuel) at a
status that is not settled. -/
def pathFrom (g : UnseqGraph) : Nat → List UnseqStatus → Option (List (List UnseqStatus))
  | 0, st => if g.allSettled st then some [st] else none
  | fuel + 1, st =>
      match g.ready st with
      | [] => if g.allSettled st then some [st] else none
      | [i] => (pathFrom g fuel (st.set i .done)).map (st :: ·)
      | _ :: _ :: _ => none

/-- **The path** of a graph: the enabled-only walk from the initial status. -/
def path (g : UnseqGraph) : Option (List (List UnseqStatus)) :=
  g.pathFrom g.occs.length g.initStatus

/-- Where the walk resumes after guard `i`, ready at the path status `Y`, decides AGAINST its
region (`out` its completion binder): the index in the path `p` of the status the guard leaves,
with `skipped` read as `done`. `none` when the guard's completion has no producer, when the
status left is not `clean` or has a skipped value dependency, or when it is not on the path. -/
def resume? (g : UnseqGraph) (p : List (List UnseqStatus)) (Y : List UnseqStatus) (i : Nat)
    (out : VarId) : Option Nat :=
  match g.guardSkip Y i out with
  | some st₂ =>
      if g.clean st₂ && (g.skippedDep? st₂).isNone then p.idxOf? (norm st₂) else none
  | none => none

/-- The per-status check of `forcedFast`: a ready index is an occurrence of the graph, and a
ready guard has a resume point on the path. -/
def resumeOk (g : UnseqGraph) (p : List (List UnseqStatus)) (Y : List UnseqStatus) : Bool :=
  match g.ready Y with
  | [i] =>
      match g.occs[i]? with
      | some o =>
          match o.body with
          | .guard _ _ out => (g.resume? p Y i out).isSome
          | _ => true
      | none => false
  | _ => true

/-- **The linear check**: the path exists, and every guard on it has a resume point. -/
def forcedFast (g : UnseqGraph) : Bool :=
  match g.path with
  | some p => p.all (g.resumeOk p)
  | none => false

/-- **The simulation relation**: `st` and `Y` have the same ACTIVE occurrences, what is `done`
in `st` is `done` in `Y`, and `Y` has no `skipped` entry. -/
def Below (st Y : List UnseqStatus) : Prop :=
  st.length = Y.length ∧ (∀ j : Nat, st[j]? = some .active ↔ Y[j]? = some .active)
    ∧ (∀ j : Nat, st[j]? = some .done → Y[j]? = some .done) ∧ (∀ j : Nat, Y[j]? ≠ some .skipped)

/-- The occurrences guard-skipping from the path status `Y` marks `skipped` (none unless
exactly one occurrence is ready at `Y` and it is a guard). -/
def skippedAt (g : UnseqGraph) (Y : List UnseqStatus) : List Nat :=
  match g.ready Y with
  | [i] =>
      match g.occs[i]? with
      | some o =>
          match o.body with
          | .guard _ _ out =>
              match g.guardSkip Y i out with
              | some st₂ => (List.range g.occs.length).filter fun j => st₂[j]? == some .skipped
              | none => []
          | _ => []
      | none => []
  | _ => []

/-- The occurrences ANY guard on the path `p` can skip (duplicates allowed). -/
def skippedBy (g : UnseqGraph) (p : List (List UnseqStatus)) : List Nat :=
  p.flatMap g.skippedAt

/-- The binders the completion consumes — the value binder of every phase-2 store and every
binder cell the completion statement mentions (the set `unproducedConsumer?` blames) — are
each produced by an occurrence that no guard on the path can skip. -/
def consumersSafe (g : UnseqGraph) (thenB : Stmt) : Bool :=
  match g.path with
  | some p =>
      (g.stores.map (·.2) ++ thenB.names.filter g.isCell).all fun v =>
        match g.producer? v with
        | some pv => !(g.skippedBy p).contains pv
        | none => false
  | none => false

/-! ## Statuses pointwise -/

private theorem getElem?_set_ne_val {l : List UnseqStatus} {c j : Nat} {v s : UnseqStatus}
    (hs : s ≠ v) : (l.set c v)[j]? = some s ↔ j ≠ c ∧ l[j]? = some s := by
  rw [List.getElem?_set]
  by_cases h : c = j
  · subst h
    simp only [ite_true, ne_eq, not_true_eq_false, false_and, iff_false]
    split
    · intro hx; exact hs (Option.some.inj hx).symm
    · intro hx; cases hx
  · simp only [h, ↓reduceIte]
    exact ⟨fun hx => ⟨fun e => h e.symm, hx⟩, fun hx => hx.2⟩

private theorem getElem?_set₂_done {l : List UnseqStatus} {c i j : Nat} {s : UnseqStatus}
    (hs : s ≠ .done) :
    ((l.set c .done).set i .done)[j]? = some s ↔ j ≠ i ∧ j ≠ c ∧ l[j]? = some s := by
  rw [getElem?_set_ne_val hs, getElem?_set_ne_val hs]

private theorem getElem?_some_of_lt {l : List UnseqStatus} {j : Nat} (h : j < l.length) :
    ∃ s, l[j]? = some s := ⟨l[j], List.getElem?_eq_getElem h⟩

theorem length_norm (st : List UnseqStatus) : (norm st).length = st.length := by
  simp [norm]

theorem norm_active_iff {st : List UnseqStatus} {j : Nat} :
    (norm st)[j]? = some .active ↔ st[j]? = some .active := by
  simp only [norm, List.getElem?_map]
  cases st[j]? with
  | none => simp
  | some s => cases s <;> simp

theorem norm_ne_skipped (st : List UnseqStatus) (j : Nat) : (norm st)[j]? ≠ some .skipped := by
  simp only [norm, List.getElem?_map]
  cases st[j]? with
  | none => simp
  | some s => cases s <;> simp

/-! ## `Below` -/

/-- `Below` from its essential part: the same length, the same active occurrences, and no
`skipped` entry on the right (what is `done` on the left is then `done` on the right). -/
theorem below_of_active {st Y : List UnseqStatus} (hl : st.length = Y.length)
    (ha : ∀ j : Nat, st[j]? = some .active ↔ Y[j]? = some .active)
    (hs : ∀ j : Nat, Y[j]? ≠ some .skipped) : Below st Y := by
  refine ⟨hl, ha, fun j hj => ?_, hs⟩
  have hlt : j < Y.length := by
    rw [← hl]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨s, hY⟩ := getElem?_some_of_lt hlt
  cases s with
  | active => rw [(ha j).2 hY] at hj; cases hj
  | done => exact hY
  | skipped => exact absurd hY (hs j)

/-- Under `Below`, an occurrence is settled on the left exactly when it is `done` on the
right. -/
theorem Below.settled {st Y : List UnseqStatus} (h : Below st Y) {k : Nat} :
    (st[k]? = some .done ∨ st[k]? = some .skipped) ↔ Y[k]? = some .done := by
  obtain ⟨hl, ha, hd, hs⟩ := h
  constructor
  · rintro (hk | hk)
    · exact hd k hk
    · have hlt : k < Y.length := by
        rw [← hl]
        exact (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨s, hY⟩ := getElem?_some_of_lt hlt
      cases s with
      | active => rw [(ha k).2 hY] at hk; cases hk
      | done => exact hY
      | skipped => exact absurd hY (hs k)
  · intro hk
    have hlt : k < st.length := by
      rw [hl]
      exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨s, hS⟩ := getElem?_some_of_lt hlt
    cases s with
    | active => rw [(ha k).1 hS] at hk; cases hk
    | done => exact .inl hS
    | skipped => exact .inr hS

/-- `Below` is kept when the same occurrence completes on both sides. -/
theorem Below.set_done {st Y : List UnseqStatus} (h : Below st Y) (i : Nat) :
    Below (st.set i .done) (Y.set i .done) := by
  refine below_of_active (by simp [h.1]) (fun j => ?_) (fun j hj => ?_)
  · rw [getElem?_set_ne_val (by decide), getElem?_set_ne_val (by decide), h.2.1 j]
  · exact h.2.2.2 j ((getElem?_set_ne_val (by decide)).mp hj).2

/-! ## The checks as statements -/

/-- The index of the guard in whose region occurrence `j` sits. -/
def guardIdx? (g : UnseqGraph) (j : Nat) : Option Nat :=
  (g.occs[j]?).bind fun o => o.region.bind g.index?

theorem guardIdx?_eq_some {g : UnseqGraph} {j k : Nat} :
    g.guardIdx? j = some k ↔
      ∃ o gn, g.occs[j]? = some o ∧ o.region = some gn ∧ g.index? gn = some k := by
  simp [guardIdx?, Option.bind_eq_some_iff]

/-- `clean`, as a statement: no active occurrence's guard is `skipped`. -/
theorem clean_iff {g : UnseqGraph} {st : List UnseqStatus} :
    g.clean st = true ↔
      ∀ j k : Nat, st[j]? = some .active → g.guardIdx? j = some k → st[k]? ≠ some .skipped := by
  simp only [clean, List.all_eq_true, List.mem_range]
  constructor
  · intro h j k hj hk
    obtain ⟨o, gn, ho, hr, hx⟩ := guardIdx?_eq_some.mp hk
    have hlt : j < g.occs.length := (List.getElem?_eq_some_iff.mp ho).1
    have := h j hlt
    simpa [ho, hj, hr, statusOf, hx] using this
  · intro h j _
    cases ho : g.occs[j]? with
    | none => rfl
    | some o =>
      by_cases ha : st[j]? = some .active
      · cases hr : o.region with
        | none => simp [hr]
        | some gn =>
          cases hx : g.index? gn with
          | none => simp [hr, statusOf, hx]
          | some k =>
            have := h j k ha (guardIdx?_eq_some.mpr ⟨o, gn, ho, hr, hx⟩)
            simp [hr, statusOf, hx, this]
      · simp [ha]

/-- `skippedDep?` answering `none`, as a statement: no active occurrence value-depends on a
binder whose producer is `skipped`. -/
theorem skippedDep?_eq_none_iff {g : UnseqGraph} {st : List UnseqStatus} :
    g.skippedDep? st = none ↔
      ∀ (j : Nat) (o : UnseqOcc) (d : VarId) (pd : Nat), g.occs[j]? = some o → st[j]? = some .active → d ∈ g.deps o →
        g.producer? d = some pd → st[pd]? ≠ some .skipped := by
  simp only [skippedDep?, List.findSome?_eq_none_iff, List.mem_range]
  constructor
  · intro h j o d pd ho hj hd hpd hx
    have hlt : j < g.occs.length := (List.getElem?_eq_some_iff.mp ho).1
    have := h j hlt
    simp only [ho, hj, beq_self_eq_true, ite_true, List.findSome?_eq_none_iff] at this
    have := this d hd
    simp [hpd, hx] at this
  · intro h j _
    cases ho : g.occs[j]? with
    | none => rfl
    | some o =>
      by_cases ha : st[j]? = some .active
      · simp only [ha, beq_self_eq_true, ite_true, List.findSome?_eq_none_iff]
        intro d hd
        cases hpd : g.producer? d with
        | none => rfl
        | some pd =>
          have := h j o d pd ho ha hd hpd
          simp [this]
      · simp [ha]

/-! ## The ready set under `Below` -/

private theorem discharged_iff {g : UnseqGraph} {st : List UnseqStatus} {a : String} :
    g.discharged st a = true ↔
      ∃ k, g.index? a = some k ∧ (st[k]? = some .done ∨ st[k]? = some .skipped) := by
  unfold discharged statusOf
  cases g.index? a with
  | none => simp
  | some k =>
    cases h : st[k]? with
    | none => simp [h]
    | some s => cases s <;> simp [h]

private theorem produced_iff {g : UnseqGraph} {st : List UnseqStatus} {d : VarId} :
    g.produced st d = true ↔ ∃ pd, g.producer? d = some pd ∧ st[pd]? = some .done := by
  unfold produced
  cases g.producer? d <;> simp

private theorem readyAt_iff {g : UnseqGraph} {st : List UnseqStatus} {i : Nat} :
    g.readyAt st i = true ↔
      ∃ o, g.occs[i]? = some o ∧ st[i]? = some .active ∧ g.regionOk st o = true
        ∧ (∀ a ∈ o.after, g.discharged st a = true) ∧ (∀ d ∈ g.deps o, g.produced st d = true) := by
  unfold readyAt
  cases g.occs[i]? with
  | none => simp
  | some o => simp [and_assoc]

private theorem regionOk_iff {g : UnseqGraph} {st : List UnseqStatus} {o : UnseqOcc} :
    g.regionOk st o = true ↔
      ∀ gn, o.region = some gn → ∃ k, g.index? gn = some k ∧ st[k]? = some .done := by
  unfold regionOk statusOf
  cases o.region with
  | none => simp
  | some gn =>
    cases hx : g.index? gn <;> simp [hx]

/-- Ready on the left is ready on the right, under `Below` alone. -/
theorem readyAt_of_below {g : UnseqGraph} {st Y : List UnseqStatus} (hb : Below st Y) {i : Nat}
    (h : g.readyAt st i = true) : g.readyAt Y i = true := by
  rw [readyAt_iff] at h ⊢
  obtain ⟨o, ho, ha, hr, hafter, hdeps⟩ := h
  refine ⟨o, ho, (hb.2.1 i).1 ha, ?_, fun a hm => ?_, fun d hm => ?_⟩
  · rw [regionOk_iff] at hr ⊢
    intro gn hgn
    obtain ⟨k, hk, hd⟩ := hr gn hgn
    exact ⟨k, hk, hb.2.2.1 k hd⟩
  · have := hafter a hm
    rw [discharged_iff] at this ⊢
    obtain ⟨k, hk, hd⟩ := this
    exact ⟨k, hk, .inl (hb.settled.1 hd)⟩
  · have := hdeps d hm
    rw [produced_iff] at this ⊢
    obtain ⟨pd, hpd, hd⟩ := this
    exact ⟨pd, hpd, hb.2.2.1 pd hd⟩

/-- Ready on the right is ready on the left, when the left is `clean` and has no skipped value
dependency. -/
theorem readyAt_of_below_right {g : UnseqGraph} {st Y : List UnseqStatus} (hb : Below st Y)
    (hc : g.clean st = true) (hd : g.skippedDep? st = none) {i : Nat}
    (h : g.readyAt Y i = true) : g.readyAt st i = true := by
  rw [clean_iff] at hc
  rw [skippedDep?_eq_none_iff] at hd
  rw [readyAt_iff] at h ⊢
  obtain ⟨o, ho, ha, hr, hafter, hdeps⟩ := h
  have ha' : st[i]? = some .active := (hb.2.1 i).2 ha
  refine ⟨o, ho, ha', ?_, fun a hm => ?_, fun d hm => ?_⟩
  · rw [regionOk_iff] at hr ⊢
    intro gn hgn
    obtain ⟨k, hk, hdone⟩ := hr gn hgn
    refine ⟨k, hk, ?_⟩
    rcases hb.settled.2 hdone with h1 | h1
    · exact h1
    · exact absurd h1 (hc i k ha' (guardIdx?_eq_some.mpr ⟨o, gn, ho, hgn, hk⟩))
  · have := hafter a hm
    rw [discharged_iff] at this ⊢
    obtain ⟨k, hk, hdone | hsk⟩ := this
    · exact ⟨k, hk, hb.settled.2 hdone⟩
    · exact absurd hsk (hb.2.2.2 k)
  · have := hdeps d hm
    rw [produced_iff] at this ⊢
    obtain ⟨pd, hpd, hdone⟩ := this
    refine ⟨pd, hpd, ?_⟩
    rcases hb.settled.2 hdone with h1 | h1
    · exact h1
    · exact absurd h1 (hd i o d pd ho ha' hm hpd)

/-- The ready set only grows from the left to the right of `Below`. -/
theorem ready_subset_of_below {g : UnseqGraph} {st Y : List UnseqStatus} (hb : Below st Y) :
    ∀ i, i ∈ g.ready st → i ∈ g.ready Y := by
  intro i hi
  simp only [ready, List.mem_filter] at hi ⊢
  exact ⟨hi.1, readyAt_of_below hb hi.2⟩

/-- **The ready set is the same on both sides of `Below`**, when the left is `clean` and has no
skipped value dependency. -/
theorem ready_eq_of_below {g : UnseqGraph} {st Y : List UnseqStatus} (hb : Below st Y)
    (hc : g.clean st = true) (hd : g.skippedDep? st = none) : g.ready st = g.ready Y := by
  unfold ready
  apply List.filter_congr
  intro i _
  rw [Bool.eq_iff_iff]
  exact ⟨readyAt_of_below hb, readyAt_of_below_right hb hc hd⟩

/-! ## Skipping a region, on both sides of `Below` -/

/-- One propagation of skipping, entry by entry (for a status of the graph's length): an entry is
unchanged, or it was active under a skipped guard and becomes `skipped`. -/
private theorem skipOnce_cases {g : UnseqGraph} {st : List UnseqStatus}
    (hl : st.length = g.occs.length) (j : Nat) :
    ((g.skipOnce st)[j]? = st[j]?
        ∧ (st[j]? = some .active → ∀ k, g.guardIdx? j = some k → st[k]? ≠ some .skipped))
      ∨ (st[j]? = some .active ∧ (g.skipOnce st)[j]? = some .skipped
          ∧ ∃ k, g.guardIdx? j = some k ∧ st[k]? = some .skipped) := by
  by_cases hj : j < g.occs.length
  · have ho : g.occs[j]? = some g.occs[j] := List.getElem?_eq_getElem hj
    obtain ⟨s, hs⟩ := getElem?_some_of_lt (hl ▸ hj)
    cases s with
    | done =>
      have hk : (g.skipOnce st)[j]? = some .done := by
        simp only [skipOnce, List.getElem?_map, List.getElem?_range hj, Option.map_some, ho, hs]
      exact .inl ⟨by rw [hk, hs], fun h => by rw [hs] at h; cases h⟩
    | skipped =>
      have hk : (g.skipOnce st)[j]? = some .skipped := by
        simp only [skipOnce, List.getElem?_map, List.getElem?_range hj, Option.map_some, ho, hs]
      exact .inl ⟨by rw [hk, hs], fun h => by rw [hs] at h; cases h⟩
    | active =>
      cases hr : g.occs[j].region with
      | none =>
        have hk : (g.skipOnce st)[j]? = some .active := by
          simp only [skipOnce, List.getElem?_map, List.getElem?_range hj, Option.map_some, ho,
            hs, hr]
        refine .inl ⟨by rw [hk, hs], fun _ k hg => ?_⟩
        obtain ⟨o, gn, ho', hr', -⟩ := guardIdx?_eq_some.mp hg
        cases ho.symm.trans ho'
        rw [hr] at hr'
        cases hr'
      | some gn =>
        cases hx : g.index? gn with
        | none =>
          have hk : (g.skipOnce st)[j]? = some .active := by
            simp [skipOnce, List.getElem?_range hj, ho, hs, hr, statusOf, hx]
          refine .inl ⟨by rw [hk, hs], fun _ k hg => ?_⟩
          obtain ⟨o, gn', ho', hr', hx'⟩ := guardIdx?_eq_some.mp hg
          cases ho.symm.trans ho'
          rw [hr] at hr'
          cases hr'
          rw [hx] at hx'
          cases hx'
        | some k =>
          have hg : g.guardIdx? j = some k := guardIdx?_eq_some.mpr ⟨_, gn, ho, hr, hx⟩
          by_cases hsk : st[k]? = some .skipped
          · have hk : (g.skipOnce st)[j]? = some .skipped := by
              simp [skipOnce, List.getElem?_range hj, ho, hs, hr, statusOf, hx, hsk]
            exact .inr ⟨hs, hk, k, hg, hsk⟩
          · have hk : (g.skipOnce st)[j]? = some .active := by
              simp [skipOnce, List.getElem?_range hj, ho, hs, hr, statusOf, hx, hsk]
            refine .inl ⟨by rw [hk, hs], fun _ k' hg' => ?_⟩
            rw [hg] at hg'
            cases hg'
            exact hsk
  · have h1 : (g.skipOnce st)[j]? = none :=
      List.getElem?_eq_none (by simp only [skipOnce, List.length_map, List.length_range]; omega)
    have h2 : st[j]? = none := List.getElem?_eq_none (by omega)
    exact .inl ⟨by rw [h1, h2], fun h => by rw [h2] at h; cases h⟩

private theorem length_skipOnce (g : UnseqGraph) (st : List UnseqStatus) :
    (g.skipOnce st).length = g.occs.length := by
  simp [skipOnce]

/-- An entry only ever moves from active to `skipped`. -/
private def Mono (a a' : List UnseqStatus) : Prop :=
  ∀ j : Nat, a'[j]? = a[j]? ∨ (a[j]? = some .active ∧ a'[j]? = some .skipped)

/-- What the two propagations (from the reachable status and from its path status) share: the
active occurrences, and — for an active occurrence — whether its guard is `skipped`. -/
private structure SkipSim (g : UnseqGraph) (a₀ b₀ a b : List UnseqStatus) : Prop where
  la : a.length = g.occs.length
  lb : b.length = g.occs.length
  act : ∀ j : Nat, a[j]? = some .active ↔ b[j]? = some .active
  grd : ∀ j k : Nat, a[j]? = some .active → g.guardIdx? j = some k →
    (a[k]? = some .skipped ↔ b[k]? = some .skipped)
  ma : Mono a₀ a
  mb : Mono b₀ b

private theorem Mono.step {g : UnseqGraph} {a₀ a : List UnseqStatus}
    (hl : a.length = g.occs.length) (h : Mono a₀ a) : Mono a₀ (g.skipOnce a) := by
  intro j
  rcases h j with e | ⟨x, y⟩ <;> rcases skipOnce_cases hl j with ⟨e1, -⟩ | ⟨a1, s1, -⟩
  · exact .inl (e1.trans e)
  · exact .inr ⟨e ▸ a1, s1⟩
  · exact .inr ⟨x, e1.trans y⟩
  · rw [y] at a1
    cases a1

private theorem SkipSim.step {g : UnseqGraph} {a₀ b₀ a b : List UnseqStatus}
    (h : SkipSim g a₀ b₀ a b) : SkipSim g a₀ b₀ (g.skipOnce a) (g.skipOnce b) := by
  have ca := skipOnce_cases h.la
  have cb := skipOnce_cases h.lb
  -- one entry: both unchanged, or both skipped
  have both : ∀ j : Nat, ((g.skipOnce a)[j]? = a[j]? ∧ (g.skipOnce b)[j]? = b[j]?
        ∧ (a[j]? = some .active → ∀ k, g.guardIdx? j = some k → a[k]? ≠ some .skipped))
      ∨ ((g.skipOnce a)[j]? = some .skipped ∧ (g.skipOnce b)[j]? = some .skipped) := by
    intro j
    rcases ca j with ⟨e1, n1⟩ | ⟨a1, s1, k1, g1, x1⟩ <;>
      rcases cb j with ⟨e2, n2⟩ | ⟨a2, s2, k2, g2, x2⟩
    · exact .inl ⟨e1, e2, n1⟩
    · have ha := (h.act j).2 a2
      exact absurd ((h.grd j k2 ha g2).2 x2) (n1 ha k2 g2)
    · have hb := (h.act j).1 a1
      exact absurd ((h.grd j k1 a1 g1).1 x1) (n2 hb k1 g1)
    · exact .inr ⟨s1, s2⟩
  refine ⟨length_skipOnce g a, length_skipOnce g b, fun j => ?_, fun j k hj hg => ?_,
    h.ma.step h.la, h.mb.step h.lb⟩
  · rcases both j with ⟨e1, e2, -⟩ | ⟨s1, s2⟩
    · rw [e1, e2]
      exact h.act j
    · rw [s1, s2]
  · rcases both j with ⟨e1, -, n1⟩ | ⟨s1, -⟩
    · rw [e1] at hj
      rcases both k with ⟨f1, f2, -⟩ | ⟨t1, t2⟩
      · rw [f1, f2]
        exact h.grd j k hj hg
      · rw [t1, t2]
    · rw [s1] at hj
      cases hj

private theorem SkipSim.fold {g : UnseqGraph} {a₀ b₀ : List UnseqStatus} (l : List Nat) :
    ∀ {a b : List UnseqStatus}, SkipSim g a₀ b₀ a b →
      SkipSim g a₀ b₀ (l.foldl (fun acc _ => g.skipOnce acc) a)
        (l.foldl (fun acc _ => g.skipOnce acc) b) := by
  induction l with
  | nil => exact fun h => h
  | cons _ l ih => exact fun h => ih h.step

private theorem SkipSim.seed {g : UnseqGraph} {st Y : List UnseqStatus} (hb : Below st Y)
    (hl : st.length = g.occs.length)
    (hc : ∀ j k : Nat, st[j]? = some .active → g.guardIdx? j = some k → st[k]? ≠ some .skipped)
    (i : Nat) :
    SkipSim g (st.set i .skipped) (Y.set i .skipped) (st.set i .skipped) (Y.set i .skipped) := by
  refine ⟨by simp [hl], by simp [← hb.1, hl], fun j => ?_, fun j k hj hg => ?_,
    fun _ => .inl rfl, fun _ => .inl rfl⟩
  · rw [getElem?_set_ne_val (by decide), getElem?_set_ne_val (by decide), hb.2.1 j]
  · have hj' := (getElem?_set_ne_val (by decide)).mp hj
    rw [List.getElem?_set, List.getElem?_set, hb.1]
    split
    · exact Iff.rfl
    · exact ⟨fun hx => absurd hx (hc j k hj'.2 hg), fun hx => absurd hx (hb.2.2.2 k)⟩

/-- **The skip step of the simulation.** A guard `i`, active at `st`, decides against its
region from `st` and from a status `Y` above it; when the status it leaves from `Y` is `clean`
and has no skipped value dependency, the status it leaves from `st` is `Below` that one with
`skipped` read as `done`, is `clean`, has no skipped value dependency, and its `skipped` entries
were skipped already or are skipped on the `Y` side too. -/
theorem guardSkip_below {g : UnseqGraph} {st Y st' st₂ : List UnseqStatus} {i : Nat}
    {out : VarId} (hb : Below st Y) (hl : st.length = g.occs.length) (hc : g.clean st = true)
    (hd : g.skippedDep? st = none) (hs : g.guardSkip st i out = some st')
    (hs₂ : g.guardSkip Y i out = some st₂) (hc₂ : g.clean st₂ = true)
    (hd₂ : g.skippedDep? st₂ = none) :
    Below st' (norm st₂) ∧ g.clean st' = true ∧ g.skippedDep? st' = none
      ∧ st'.length = g.occs.length
      ∧ ∀ j : Nat, st'[j]? = some .skipped → st[j]? = some .skipped ∨ st₂[j]? = some .skipped := by
  rw [clean_iff] at hc hc₂ ⊢
  rw [skippedDep?_eq_none_iff] at hd hd₂ ⊢
  simp only [guardSkip, Option.map_eq_some_iff] at hs hs₂
  obtain ⟨ci, hci, rfl⟩ := hs
  obtain ⟨ci', hci', rfl⟩ := hs₂
  cases hci.symm.trans hci'
  have sim : SkipSim g (st.set i .skipped) (Y.set i .skipped) (g.skipRegion st i)
      (g.skipRegion Y i) := (SkipSim.seed hb hl hc i).fold _
  obtain ⟨la, lb, act, grd, ma, mb⟩ := sim
  generalize g.skipRegion st i = A at *
  generalize g.skipRegion Y i = B at *
  have nd₁ : UnseqStatus.active ≠ .done := by decide
  have nd₂ : UnseqStatus.skipped ≠ .done := by decide
  have ns : UnseqStatus.active ≠ .skipped := by decide
  -- an occurrence active after the propagation was active before it
  have actSt : ∀ j : Nat, A[j]? = some .active → st[j]? = some .active := by
    intro j hj
    rcases ma j with e | ⟨-, y⟩
    · rw [hj] at e
      exact ((getElem?_set_ne_val ns).mp e.symm).2
    · rw [hj] at y
      cases y
  -- an occurrence the propagation skips was skipped before, or is skipped on the other side
  have skp : ∀ j : Nat, j ≠ i → A[j]? = some .skipped →
      st[j]? = some .skipped ∨ B[j]? = some .skipped := by
    intro j hji hj
    rcases ma j with e | ⟨x, -⟩
    · rw [hj, List.getElem?_set_ne (fun e => hji e.symm)] at e
      exact .inl e.symm
    · have hYj : Y[j]? = some .active := (hb.2.1 j).1 ((getElem?_set_ne_val ns).mp x).2
      rcases mb j with e | ⟨-, y⟩
      · rw [List.getElem?_set_ne (fun e => hji e.symm), hYj] at e
        rw [(act j).2 e] at hj
        cases hj
      · exact .inr y
  refine ⟨?_, ?_, ?_, by simp [la], ?_⟩
  · refine below_of_active (by simp [length_norm, la, lb]) (fun j => ?_) (norm_ne_skipped _)
    rw [norm_active_iff, getElem?_set₂_done nd₁, getElem?_set₂_done nd₁, act j]
  · intro j k hj hg hk
    obtain ⟨hji, hjc, hj⟩ := (getElem?_set₂_done nd₁).mp hj
    obtain ⟨hki, hkc, hk⟩ := (getElem?_set₂_done nd₂).mp hk
    exact hc₂ j k ((getElem?_set₂_done nd₁).mpr ⟨hji, hjc, (act j).1 hj⟩) hg
      ((getElem?_set₂_done nd₂).mpr ⟨hki, hkc, (grd j k hj hg).1 hk⟩)
  · intro j o d pd ho hj hdm hpd hx
    obtain ⟨hji, hjc, hj⟩ := (getElem?_set₂_done nd₁).mp hj
    obtain ⟨hpi, hpc, hx⟩ := (getElem?_set₂_done nd₂).mp hx
    rcases skp pd hpi hx with h1 | h1
    · exact hd j o d pd ho (actSt j hj) hdm hpd h1
    · exact hd₂ j o d pd ho ((getElem?_set₂_done nd₁).mpr ⟨hji, hjc, (act j).1 hj⟩) hdm hpd
        ((getElem?_set₂_done nd₂).mpr ⟨hpi, hpc, h1⟩)
  · intro j hj
    obtain ⟨hji, hjc, hj⟩ := (getElem?_set₂_done nd₂).mp hj
    rcases skp j hji hj with h1 | h1
    · exact .inl h1
    · exact .inr ((getElem?_set₂_done nd₂).mpr ⟨hji, hjc, h1⟩)

/-! ## The path -/

theorem pathFrom_head {g : UnseqGraph} {fuel : Nat} {st : List UnseqStatus}
    {p : List (List UnseqStatus)} (h : g.pathFrom fuel st = some p) : st ∈ p := by
  cases fuel with
  | zero =>
    simp only [pathFrom] at h
    split at h
    · cases h
      exact List.mem_singleton.mpr rfl
    · cases h
  | succ fuel =>
    simp only [pathFrom] at h
    split at h
    · split at h
      · cases h
        exact List.mem_singleton.mpr rfl
      · cases h
    · obtain ⟨p', -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_cons_self
    · cases h

/-- **A status on the walk**: nothing is ready and it is settled, or exactly one occurrence is
ready and the status after it completes is on the walk too. -/
theorem pathFrom_ready {g : UnseqGraph} {fuel : Nat} {st : List UnseqStatus}
    {p : List (List UnseqStatus)} (h : g.pathFrom fuel st = some p) {Y : List UnseqStatus}
    (hY : Y ∈ p) :
    (g.ready Y = [] ∧ g.allSettled Y = true) ∨ ∃ i, g.ready Y = [i] ∧ Y.set i .done ∈ p := by
  induction fuel generalizing st p with
  | zero =>
    simp only [pathFrom] at h
    split at h
    · rename_i hall
      cases h
      cases List.mem_singleton.mp hY
      exact .inl ⟨ready_nil_of_allSettled hall, hall⟩
    · cases h
  | succ fuel ih =>
    simp only [pathFrom] at h
    split at h
    · rename_i hrd
      split at h
      · rename_i hall
        cases h
        cases List.mem_singleton.mp hY
        exact .inl ⟨hrd, hall⟩
      · cases h
    · rename_i i hrd
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact .inr ⟨i, hrd, List.mem_cons_of_mem _ (pathFrom_head hp')⟩
      · rcases ih hp' hY' with hx | ⟨i', hi', hm⟩
        · exact .inl hx
        · exact .inr ⟨i', hi', List.mem_cons_of_mem _ hm⟩
    · cases h

/-- What a resume index says: the guard's skip from `Y` leaves a status that is `clean`, has no
skipped value dependency and, with `skipped` read as `done`, is the path's status at that
index. -/
theorem resume?_eq_some {g : UnseqGraph} {p : List (List UnseqStatus)} {Y : List UnseqStatus}
    {i : Nat} {out : VarId} {k : Nat} (h : g.resume? p Y i out = some k) :
    ∃ st₂, g.guardSkip Y i out = some st₂ ∧ g.clean st₂ = true ∧ g.skippedDep? st₂ = none
      ∧ p[k]? = some (norm st₂) := by
  unfold resume? at h
  split at h
  · rename_i st₂ hs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨hk, he, -⟩ := List.idxOf?_eq_some_iff.mp h
      exact ⟨st₂, hs, hc.1, hc.2, by rw [List.getElem?_eq_getElem hk, he]⟩
    · cases h
  · cases h

/-! ## The invariant, and soundness -/

theorem initStatus_getElem? (g : UnseqGraph) (j : Nat) :
    g.initStatus[j]? = if j < g.occs.length then some .active else none := by
  simp [initStatus, List.getElem?_replicate]

/-- The whole invariant of the simulation, along `Reach`. -/
theorem reach_inv {g : UnseqGraph} (hf : g.forcedFast = true) {p : List (List UnseqStatus)}
    (hp : g.path = some p) {st : List UnseqStatus} (hr : g.Reach st) :
    ∃ Y, Y ∈ p ∧ Below st Y ∧ g.clean st = true ∧ g.skippedDep? st = none
      ∧ st.length = g.occs.length ∧ ∀ j : Nat, st[j]? = some .skipped → j ∈ g.skippedBy p := by
  have hall : ∀ Y, Y ∈ p → g.resumeOk p Y = true := by
    simpa only [forcedFast, hp, List.all_eq_true] using hf
  have hns : ∀ j : Nat, g.initStatus[j]? ≠ some .skipped := by
    intro j
    rw [initStatus_getElem?]
    split <;> simp
  induction hr with
  | init =>
    refine ⟨g.initStatus, pathFrom_head hp, ⟨rfl, fun _ => Iff.rfl, fun _ h => h, hns⟩, ?_, ?_,
      by simp [initStatus], fun j hj => absurd hj (hns j)⟩
    · rw [clean_iff]
      exact fun _ k _ _ => hns k
    · rw [skippedDep?_eq_none_iff]
      exact fun _ _ _ pd _ _ _ _ => hns pd
  | @done st i _ hi ih =>
    obtain ⟨Y, hY, hb, hc, hd, hl, hsk⟩ := ih
    rw [ready_eq_of_below hb hc hd] at hi
    rcases pathFrom_ready hp hY with ⟨hnil, -⟩ | ⟨i', hi', hm⟩
    · rw [hnil] at hi
      cases hi
    · rw [hi'] at hi
      cases List.mem_singleton.mp hi
      have nd₁ : UnseqStatus.active ≠ .done := by decide
      have nd₂ : UnseqStatus.skipped ≠ .done := by decide
      refine ⟨_, hm, hb.set_done i, ?_, ?_, by simp [hl], fun j hj => ?_⟩
      · rw [clean_iff] at hc ⊢
        intro j k hj hg hk
        exact hc j k ((getElem?_set_ne_val nd₁).mp hj).2 hg ((getElem?_set_ne_val nd₂).mp hk).2
      · rw [skippedDep?_eq_none_iff] at hd ⊢
        intro j o d pd ho hj hdm hpd hx
        exact hd j o d pd ho ((getElem?_set_ne_val nd₁).mp hj).2 hdm hpd
          ((getElem?_set_ne_val nd₂).mp hx).2
      · exact hsk j ((getElem?_set_ne_val nd₂).mp hj).2
  | @skip st st' i o test w out _ hi ho hbody hs ih =>
    obtain ⟨Y, hY, hb, hc, hd, hl, hsk⟩ := ih
    rw [ready_eq_of_below hb hc hd] at hi
    rcases pathFrom_ready hp hY with ⟨hnil, -⟩ | ⟨i', hi', -⟩
    · rw [hnil] at hi
      cases hi
    · rw [hi'] at hi
      cases List.mem_singleton.mp hi
      have hok := hall Y hY
      simp only [resumeOk, hi', ho, hbody, Option.isSome_iff_exists] at hok
      obtain ⟨k, hk⟩ := hok
      obtain ⟨st₂, hs₂, hc₂, hd₂, hpk⟩ := resume?_eq_some hk
      obtain ⟨hb', hc', hd', hl', hsk'⟩ := guardSkip_below hb hl hc hd hs hs₂ hc₂ hd₂
      refine ⟨_, List.mem_of_getElem? hpk, hb', hc', hd', hl', fun j hj => ?_⟩
      rcases hsk' j hj with h1 | h1
      · exact hsk j h1
      · have hlt : j < g.occs.length := by
          have := (List.getElem?_eq_some_iff.mp h1).1
          rw [← length_norm, ← hb'.1, hl'] at this
          exact this
        refine List.mem_flatMap.mpr ⟨Y, hY, ?_⟩
        simp only [skippedAt, hi', ho, hbody, hs₂, List.mem_filter, List.mem_range]
        exact ⟨hlt, by simp [h1]⟩

/-- **The simulation invariant**: every reachable status of a graph `forcedFast` accepts is
`Below` a status of the path, is `clean`, and has no skipped value dependency. -/
theorem reach_below {g : UnseqGraph} (hf : g.forcedFast = true) {p : List (List UnseqStatus)}
    (hp : g.path = some p) {st : List UnseqStatus} (hr : g.Reach st) :
    ∃ Y, Y ∈ p ∧ Below st Y ∧ g.clean st = true ∧ g.skippedDep? st = none := by
  obtain ⟨Y, hY, hb, hc, hd, -, -⟩ := reach_inv hf hp hr
  exact ⟨Y, hY, hb, hc, hd⟩

/-- A reachable status has the graph's length. -/
theorem reach_length {g : UnseqGraph} (hf : g.forcedFast = true) {st : List UnseqStatus}
    (hr : g.Reach st) : st.length = g.occs.length := by
  cases hp : g.path with
  | none => simp [forcedFast, hp] at hf
  | some p =>
    obtain ⟨_, -, -, -, -, hl, -⟩ := reach_inv hf hp hr
    exact hl

/-- A reachable status has `skipped` entries only where some guard on the path can skip. -/
theorem reach_skipped {g : UnseqGraph} (hf : g.forcedFast = true) {p : List (List UnseqStatus)}
    (hp : g.path = some p) {st : List UnseqStatus} (hr : g.Reach st) :
    ∀ j : Nat, st[j]? = some .skipped → j ∈ g.skippedBy p := by
  obtain ⟨_, -, -, -, -, -, hsk⟩ := reach_inv hf hp hr
  exact hsk

/-- **`forcedFast` is sound**: at every reachable status at most one occurrence is ready. -/
theorem forcedFast_ready {g : UnseqGraph} (hf : g.forcedFast = true) {st : List UnseqStatus}
    (hr : g.Reach st) : (g.ready st).length ≤ 1 := by
  cases hp : g.path with
  | none => simp [forcedFast, hp] at hf
  | some p =>
    obtain ⟨Y, hY, hb, hc, hd⟩ := reach_below hf hp hr
    rw [ready_eq_of_below hb hc hd]
    rcases pathFrom_ready hp hY with ⟨hnil, -⟩ | ⟨i, hi, -⟩
    · simp [hnil]
    · simp [hi]

/-- At a reachable status the ready set is empty or the one occurrence `next?` names. -/
theorem forcedFast_ready_eq {g : UnseqGraph} (hf : g.forcedFast = true)
    {st : List UnseqStatus} (hr : g.Reach st) :
    g.ready st = [] ∨ ∃ i, g.ready st = [i] ∧ g.next? st = some i := by
  have h := forcedFast_ready hf hr
  unfold next?
  match hrd : g.ready st with
  | [] => exact .inl rfl
  | [i] => exact .inr ⟨i, rfl, rfl⟩
  | _ :: _ :: _ => rw [hrd] at h; simp at h

/-- At a reachable status with nothing ready, nothing is active: the sweep is at its completion,
never at the «active work, nothing ready» refusal. -/
theorem forcedFast_settled_of_ready_nil {g : UnseqGraph} (hf : g.forcedFast = true)
    {st : List UnseqStatus} (hr : g.Reach st) (hn : g.ready st = []) :
    g.allSettled st = true := by
  cases hp : g.path with
  | none => simp [forcedFast, hp] at hf
  | some p =>
    obtain ⟨Y, hY, hb, hc, hd⟩ := reach_below hf hp hr
    rw [ready_eq_of_below hb hc hd] at hn
    rcases pathFrom_ready hp hY with ⟨-, hall⟩ | ⟨i, hi, -⟩
    · simp only [allSettled, List.all_eq_true, List.mem_range, bne_iff_ne] at hall ⊢
      exact fun j hj hx => hall j hj ((hb.2.1 j).1 hx)
    · rw [hi] at hn
      cases hn

/-! ## The completion's consumers -/

/-- **The completion's consumer check passes at every settled reachable status**, when every
consumed binder's producer is an occurrence no guard on the path can skip: such a producer is
not active (settled) and not `skipped` (`reach_skipped`), so it is `done`. -/
theorem forcedFast_consumers {g : UnseqGraph} {thenB : Stmt} (hf : g.forcedFast = true)
    (hs : g.consumersSafe thenB = true) {st : List UnseqStatus} (hr : g.Reach st)
    (ha : g.allSettled st = true) : g.unproducedConsumer? st thenB = none := by
  cases hp : g.path with
  | none => simp [forcedFast, hp] at hf
  | some p =>
    obtain ⟨_, -, -, -, -, hl, hsk⟩ := reach_inv hf hp hr
    have hprod : ∀ v, v ∈ g.stores.map (·.2) ++ thenB.names.filter g.isCell →
        g.produced st v = true := by
      intro v hv
      simp only [consumersSafe, hp, List.all_eq_true] at hs
      have h := hs v hv
      cases hpv : g.producer? v with
      | none =>
        rw [hpv] at h
        cases h
      | some pv =>
        rw [hpv] at h
        have hnm : pv ∉ g.skippedBy p := by simpa using h
        have hlt : pv < g.occs.length := (List.findIdx?_eq_some_iff_getElem.mp hpv).1
        obtain ⟨s, hs'⟩ := getElem?_some_of_lt (hl ▸ hlt)
        rw [produced_iff]
        refine ⟨pv, hpv, ?_⟩
        cases s with
        | done => exact hs'
        | skipped => exact absurd (hsk pv hs') hnm
        | active =>
          have := List.all_eq_true.mp ha pv (List.mem_range.mpr hlt)
          rw [hs'] at this
          exact absurd this (by decide)
    simp only [unproducedConsumer?]
    split
    · rename_i msg heq
      obtain ⟨⟨t, v⟩, hm, hx⟩ := List.exists_of_findSome?_eq_some heq
      have hv : v ∈ g.stores.map (·.2) ++ thenB.names.filter g.isCell :=
        List.mem_append_left _ (List.mem_map.mpr ⟨(t, v), hm, rfl⟩)
      simp [hprod v hv] at hx
    · rw [List.findSome?_eq_none_iff]
      intro v hv
      simp [hprod v (List.mem_append_right _ hv)]

end UnseqGraph

/-! ## Closed graphs, by reduction -/

namespace UnseqForcedFastExamples

private def call (name : String) (bind : VarId) (after : List String := [])
    (region : Option String := none) : UnseqOcc :=
  { name, body := .invoke [bind] (.funcVal ⟨"f"⟩ #[]) [.var 0], after, region }

/-- `a.f() == b.f() && a.g() == b.g()`: one guard. -/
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

example : andChain.forcedFast = true := by decide

/-- A `k`-guard `&&` chain's occurrences after its first call. -/
private def chainOccs : List String → VarId → List UnseqOcc
  | [], _ => []
  | k :: ks, test =>
      { name := "guard" ++ k, body := .guard test true (test + 2) }
        :: call ("call" ++ k) (test + 1) [] (some ("guard" ++ k))
        :: { name := "join" ++ k, body := .eval (test + 2) (.var (test + 1)),
             region := some ("guard" ++ k) }
        :: chainOccs ks (test + 2)

private def chain (ks : List String) : UnseqGraph :=
  { cells := (List.range (2 * ks.length + 1)).map fun i => ⟨i + 10, .bool⟩
    occs := call "call" 10 :: chainOccs ks 10 }

example : (chain ["1", "2", "3", "4", "5", "6"]).forcedFast = true := by decide

/-- A value head beside a call, no edge between them: two occurrences ready at once. -/
private def callBesideRead : UnseqGraph :=
  { cells := [50, 51].map fun i => ⟨i, .bool⟩
    occs := [
      call "call2" 51,
      { name := "field0", body := .eval 50 (.var 2) }] }

example : callBesideRead.forcedFast = false := by decide

/-- `a() && (b() && c())`: the inner guard sits in the outer guard's region. When the outer
guard decides against its region the inner guard never runs, and its own region is skipped with
it. -/
private def nested : UnseqGraph :=
  { cells := [20, 21, 22, 23, 24].map fun i => ⟨i, .bool⟩
    occs := [
      call "a" 20,
      { name := "guardA", body := .guard 20 true 21 },
      call "b" 22 [] (some "guardA"),
      { name := "guardB", body := .guard 22 true 23, region := some "guardA" },
      call "c" 24 [] (some "guardB"),
      { name := "joinB", body := .eval 23 (.var 24), region := some "guardB" },
      { name := "joinA", body := .eval 21 (.var 23), region := some "guardA" }] }

example : nested.forcedFast = true := by decide

/-! The resume index: the one-guard chain's guard (occurrence 3, ready at path status 3) resumes
at the path's last status, 8; the nested graph's outer guard at its last status, 7, and its
inner guard where the outer join is the one occurrence left, 6. -/

example : (andChain.path.bind fun p => p[3]?.bind fun Y => andChain.resume? p Y 3 6)
    = some 8 := by decide

example : (nested.path.bind fun p => p[1]?.bind fun Y => nested.resume? p Y 1 21)
    = some 7 := by decide

example : (nested.path.bind fun p => p[3]?.bind fun Y => nested.resume? p Y 3 23)
    = some 6 := by decide

/-! The completion's consumers on the one-guard chain: the guard's completion binder (cell 6,
produced by `join7`, which a skip marks `done`) is safe to consume; a binder produced inside
the region by another occurrence (cell 9, `op6`) is not. -/

example : andChain.skippedBy (andChain.path.getD []) = [4, 5, 6] := by decide

example : andChain.consumersSafe (.assign (.var 0) (.var 6)) = true := by decide

example : andChain.consumersSafe (.assign (.var 0) (.var 9)) = false := by decide

end UnseqForcedFastExamples

end GoLean.GoCore
