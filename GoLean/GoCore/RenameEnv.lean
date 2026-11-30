import GoLean.GoCore.RenamePick
import GoLean.GoCore.RenameDispatch

/-!
# Renaming addresses: environments and frame entry

[AGENT lane core/symbolic-env-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md` §7; decisions 7 and 8 agreed by the [USER]
2026-11-30). The renaming's action on a lexical environment (`LocalEnv.rename`: the locations
renamed, the names and the scope structure kept), the outcome of an operation that allocates `k`
cells (`Grows`: the renaming extended by the `k` fresh pairs in order, both heaps grown by
exactly `k`), and frame entry (`enterFrame_sim`).
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Environments -/

/-- One scope renamed: every location, the names kept. -/
def Scope.rename (π : Renaming) : Scope → Option Scope
  | [] => some []
  | (x, l) :: sc =>
      match Loc.rename π l, Scope.rename π sc with
      | some l', some sc' => some ((x, l') :: sc')
      | _, _ => none

/-- An environment renamed: every scope, the scope structure kept. -/
def LocalEnv.rename (π : Renaming) : LocalEnv → Option LocalEnv
  | [] => some []
  | sc :: env =>
      match Scope.rename π sc, LocalEnv.rename π env with
      | some sc', some env' => some (sc' :: env')
      | _, _ => none

/-- A list of locations renamed. -/
def renameLocs (π : Renaming) : List Loc → Option (List Loc)
  | [] => some []
  | l :: ls =>
      match Loc.rename π l, renameLocs π ls with
      | some l', some ls' => some (l' :: ls')
      | _, _ => none

theorem Scope.rename_mono {π π' : Renaming} (h : π.le π') :
    ∀ {sc sc' : Scope}, Scope.rename π sc = some sc' → Scope.rename π' sc = some sc'
  | [], _, hs => by simpa only [Scope.rename] using hs
  | (x, l) :: sc, sc', hs => by
    simp only [Scope.rename] at hs ⊢
    split at hs
    · rename_i l' sc₁ hl hsc
      cases hs
      simp only [Loc.rename_mono h hl, Scope.rename_mono h hsc]
    · cases hs

theorem LocalEnv.rename_mono {π π' : Renaming} (h : π.le π') :
    ∀ {env env' : LocalEnv}, LocalEnv.rename π env = some env' →
      LocalEnv.rename π' env = some env'
  | [], _, hs => by simpa only [LocalEnv.rename] using hs
  | sc :: env, env', hs => by
    simp only [LocalEnv.rename] at hs ⊢
    split at hs
    · rename_i sc' env₁ hsc henv
      cases hs
      simp only [Scope.rename_mono h hsc, LocalEnv.rename_mono h henv]
    · cases hs

theorem renameLocs_mono {π π' : Renaming} (h : π.le π') :
    ∀ {ls ls' : List Loc}, renameLocs π ls = some ls' → renameLocs π' ls = some ls'
  | [], _, hs => by simpa only [renameLocs] using hs
  | l :: ls, ls', hs => by
    simp only [renameLocs] at hs ⊢
    split at hs
    · rename_i l' ls₁ hl hls
      cases hs
      simp only [Loc.rename_mono h hl, renameLocs_mono h hls]
    · cases hs

/-- A lookup in a renamed scope is the renamed lookup. -/
theorem Scope.lookup_rename {π : Renaming} (x : VarId) :
    ∀ {sc sc' : Scope}, Scope.rename π sc = some sc' →
      renameOptLoc π (Scope.lookup sc x) = some (Scope.lookup sc' x)
  | [], _, hs => by
    simp only [Scope.rename, Option.some.injEq] at hs
    subst hs
    rfl
  | (y, l) :: sc, sc', hs => by
    simp only [Scope.rename] at hs
    split at hs
    · rename_i l' sc₁ hl hsc
      cases hs
      simp only [Scope.lookup]
      split
      · simp only [renameOptLoc, hl, Option.map_some]
      · exact Scope.lookup_rename x hsc
    · cases hs

/-- **A lookup in a renamed environment is the renamed lookup**: unbound on both sides, or
bound to the renamed location. -/
theorem LocalEnv.lookup_rename {π : Renaming} (x : VarId) :
    ∀ {env env' : LocalEnv}, LocalEnv.rename π env = some env' →
      renameOptLoc π (env.lookup x) = some (env'.lookup x)
  | [], _, hs => by
    simp only [LocalEnv.rename, Option.some.injEq] at hs
    subst hs
    rfl
  | sc :: env, env', hs => by
    simp only [LocalEnv.rename] at hs
    split at hs
    · rename_i sc' env₁ hsc henv
      cases hs
      have h1 := Scope.lookup_rename x hsc
      simp only [LocalEnv.lookup]
      cases hl : Scope.lookup sc x with
      | some l =>
        rw [hl] at h1
        simp only [renameOptLoc, Option.map_eq_some_iff] at h1
        obtain ⟨l', hl', hl''⟩ := h1
        rw [← hl'']
        simp only [renameOptLoc, hl', Option.map_some]
      | none =>
        rw [hl] at h1
        simp only [renameOptLoc, Option.some.injEq] at h1
        rw [← h1]
        exact LocalEnv.lookup_rename x henv
    · cases hs

/-- The two forms a consumer uses. -/
theorem LocalEnv.lookup_rename_some {π : Renaming} {x : VarId} {env env' : LocalEnv} {l : Loc}
    (h : LocalEnv.rename π env = some env') (hl : env.lookup x = some l) :
    ∃ l', env'.lookup x = some l' ∧ Loc.rename π l = some l' := by
  have h1 := LocalEnv.lookup_rename x h
  rw [hl] at h1
  simp only [renameOptLoc, Option.map_eq_some_iff] at h1
  obtain ⟨l', hl', hl''⟩ := h1
  exact ⟨l', hl''.symm, hl'⟩

theorem LocalEnv.lookup_rename_none {π : Renaming} {x : VarId} {env env' : LocalEnv}
    (h : LocalEnv.rename π env = some env') (hl : env.lookup x = none) :
    env'.lookup x = none := by
  have h1 := LocalEnv.lookup_rename x h
  rw [hl] at h1
  simp only [renameOptLoc, Option.some.injEq] at h1
  exact h1.symm

/-- Declaring a renamed location in a renamed environment. -/
theorem LocalEnv.declare_rename {π : Renaming} {env env' : LocalEnv} {l l' : Loc} (x : VarId)
    (h : LocalEnv.rename π env = some env') (hl : Loc.rename π l = some l') :
    LocalEnv.rename π (env.declare x l) = some (env'.declare x l') := by
  cases env with
  | nil =>
    simp only [LocalEnv.rename, Option.some.injEq] at h
    subst h
    simp only [LocalEnv.declare, LocalEnv.rename, Scope.rename, hl]
  | cons sc env =>
    simp only [LocalEnv.rename] at h
    split at h
    · rename_i sc' env₁ hsc henv
      cases h
      simp only [LocalEnv.declare, LocalEnv.rename, Scope.rename, hl, hsc, henv]
    · cases h

theorem LocalEnv.pushScope_rename {π : Renaming} {env env' : LocalEnv}
    (h : LocalEnv.rename π env = some env') :
    LocalEnv.rename π env.pushScope = some env'.pushScope := by
  simp only [LocalEnv.pushScope, LocalEnv.rename, Scope.rename, h]

/-! ## Growth by `k` cells -/

/-- `π` extended by the `k` pairs `⟨n + i⟩ ↦ ⟨n' + i⟩`, `i < k`, in order. -/
def Renaming.extendRange (π : Renaming) (n n' : Nat) : Nat → Renaming
  | 0 => π
  | k + 1 => (Renaming.extendRange π n n' k).extend ⟨n + k⟩ ⟨n' + k⟩

/-- One pair, then `k` more from the next addresses, is `k + 1` pairs. -/
theorem Renaming.extendRange_extend (π : Renaming) (n n' : Nat) :
    ∀ k, Renaming.extendRange (π.extend ⟨n⟩ ⟨n'⟩) (n + 1) (n' + 1) k
      = Renaming.extendRange π n n' (k + 1)
  | 0 => rfl
  | k + 1 => by
    show (Renaming.extendRange (π.extend ⟨n⟩ ⟨n'⟩) (n + 1) (n' + 1) k).extend _ _ = _
    rw [Renaming.extendRange_extend π n n' k]
    have h1 : n + 1 + k = n + (k + 1) := by omega
    have h2 : n' + 1 + k = n' + (k + 1) := by omega
    rw [h1, h2]
    rfl

/-- **The outcome of an operation that allocates `k` cells**: the renaming is `π` extended by
the `k` fresh pairs in order — the left store's next addresses onto the right store's — both
heaps grew by exactly `k`, and the stores are related under it. (That it extends `π` and stays
injective is part of the relation, so a consumer need not re-derive it.) -/
def Grows (π : Renaming) (s s' : Store) (k : Nat) (π' : Renaming) (s₁ s₁' : Store) : Prop :=
  π' = π.extendRange s.heap.size s'.heap.size k ∧ s₁.heap.size = s.heap.size + k
    ∧ s₁'.heap.size = s'.heap.size + k ∧ π.le π' ∧ π'.Injective ∧ Store.Rel π' s₁ s₁'

theorem Grows.refl {π : Renaming} (hπ : π.Injective) {s s' : Store} (h : Store.Rel π s s') :
    Grows π s s' 0 π s s' :=
  ⟨rfl, rfl, rfl, π.le_refl, hπ, h⟩

/-- One allocation, then `k` more. -/
theorem Grows.cons {π π₁ π₂ : Renaming} {s s' s₁ s₁' s₂ s₂' : Store} {k : Nat}
    (h1 : Grows π s s' 1 π₁ s₁ s₁') (h2 : Grows π₁ s₁ s₁' k π₂ s₂ s₂') :
    Grows π s s' (k + 1) π₂ s₂ s₂' := by
  obtain ⟨rfl, hs1, hs1', hle1, -, -⟩ := h1
  obtain ⟨rfl, hs2, hs2', hle2, hinj2, hrel2⟩ := h2
  refine ⟨?_, by omega, by omega, fun a a' ha => hle2 a a' (hle1 a a' ha), hinj2, hrel2⟩
  rw [hs1, hs1']
  exact Renaming.extendRange_extend π _ _ k

/-- An allocation on both sides is growth by one. -/
theorem Grows.alloc {π : Renaming} (hπ : π.Injective) {s s' s₁ : Store}
    (h : Store.Rel π s s') {v v' : GoValue} {ty : Ty} {l : Loc}
    (hv : GoValue.rename π v = some v') (ha : Store.alloc ctx s v ty = .ok (l, s₁)) :
    ∃ l' s₁', Store.alloc ctx s' v' ty = .ok (l', s₁')
      ∧ Grows π s s' 1 (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) s₁ s₁'
      ∧ Loc.rename (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) l = some l' := by
  obtain ⟨l', s₁', ha', -, -, hle, hinj, hloc, hrel⟩ := Store.alloc_rename h hπ hv ha
  exact ⟨l', s₁', ha', ⟨rfl, (alloc_shape ha).2.1, (alloc_shape ha').2.1, hle, hinj, hrel⟩, hloc⟩

/-! ## Frame entry -/

/-- Binding the parameters: one fresh cell each. -/
theorem bindParams_rename :
    ∀ (ps : List Param) {π : Renaming} {env env' : LocalEnv} {s s' : Store}
      {vs vs' : List GoValue} {env₁ : LocalEnv} {s₁ : Store}, π.Injective → Store.Rel π s s' →
      LocalEnv.rename π env = some env' → renameList π vs = some vs' →
      bindParams ctx env s ps vs = .ok (env₁, s₁) →
      ∃ env₁' s₁' π', bindParams ctx env' s' ps vs' = .ok (env₁', s₁')
        ∧ Grows π s s' ps.length π' s₁ s₁' ∧ LocalEnv.rename π' env₁ = some env₁'
  | [], π, env, env', s, s', vs, vs', env₁, s₁, hπ, hrel, henv, hvs, hb => by
    cases vs with
    | nil =>
      cases renameList_nil_inv hvs
      simp only [bindParams, pure_eq_ok, Except.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨env', s', π, rfl, Grows.refl hπ hrel, henv⟩
    | cons v vs => cases hb
  | p :: ps, π, env, env', s, s', vs, vs', env₁, s₁, hπ, hrel, henv, hvs, hb => by
    cases vs with
    | nil => cases hb
    | cons v vs =>
      obtain ⟨v', r, rfl, hv, hr⟩ := renameList_cons_inv hvs
      simp only [bindParams] at hb ⊢
      rw [bind_eq_ok] at hb
      obtain ⟨w, hw, hb⟩ := hb
      obtain ⟨w', hw', hn'⟩ := normalizeValueForTy_renameComm π p.typ v v' w hv hw
      rw [bind_eq_ok] at hb
      obtain ⟨⟨l, s₂⟩, ha, hb⟩ := hb
      obtain ⟨l', s₂', ha', hg, hl⟩ := Grows.alloc hπ hrel hw' ha
      obtain ⟨env₁', s₁', π', hb', hg', henv'⟩ := bindParams_rename ps hg.2.2.2.2.1
        hg.2.2.2.2.2 (LocalEnv.declare_rename p.id (LocalEnv.rename_mono hg.2.2.2.1 henv) hl)
        (renameList_mono hg.2.2.2.1 hr) hb
      refine ⟨env₁', s₁', π', ?_, Grows.cons hg hg', henv'⟩
      simp only [hn', ha', bind, Except.bind]
      exact hb'

/-- Declaring the results: one fresh zero cell each. -/
theorem allocDecls_rename :
    ∀ (ps : List Param) {π : Renaming} {env env' : LocalEnv} {s s' : Store}
      {env₁ : LocalEnv} {s₁ : Store}, π.Injective → Store.Rel π s s' →
      LocalEnv.rename π env = some env' → allocDecls ctx env s ps = .ok (env₁, s₁) →
      ∃ env₁' s₁' π', allocDecls ctx env' s' ps = .ok (env₁', s₁')
        ∧ Grows π s s' ps.length π' s₁ s₁' ∧ LocalEnv.rename π' env₁ = some env₁'
  | [], π, env, env', s, s', env₁, s₁, hπ, hrel, henv, hb => by
    simp only [allocDecls, pure_eq_ok, Except.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨env', s', π, rfl, Grows.refl hπ hrel, henv⟩
  | p :: ps, π, env, env', s, s', env₁, s₁, hπ, hrel, henv, hb => by
    simp only [allocDecls] at hb ⊢
    rw [bind_eq_ok] at hb
    obtain ⟨w, hw, hb⟩ := hb
    rw [bind_eq_ok] at hb
    obtain ⟨⟨l, s₂⟩, ha, hb⟩ := hb
    obtain ⟨l', s₂', ha', hg, hl⟩ := Grows.alloc hπ hrel (defaultValue_rename π hw) ha
    obtain ⟨env₁', s₁', π', hb', hg', henv'⟩ := allocDecls_rename ps hg.2.2.2.2.1
      hg.2.2.2.2.2 (LocalEnv.declare_rename p.id (LocalEnv.rename_mono hg.2.2.2.1 henv) hl) hb
    refine ⟨env₁', s₁', π', ?_, Grows.cons hg hg', henv'⟩
    simp only [hw, ha', bind, Except.bind]
    exact hb'

/-- Pinning the result cells: lookups in the frame environment. -/
theorem pinResultLocs_rename {π : Renaming} {env env' : LocalEnv}
    (henv : LocalEnv.rename π env = some env') :
    ∀ (ps : List Param) {ls : List Loc}, pinResultLocs env ps = .ok ls →
      ∃ ls', pinResultLocs env' ps = .ok ls' ∧ renameLocs π ls = some ls'
  | [], ls, h => by
    simp only [pinResultLocs, pure_eq_ok, Except.ok.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | p :: ps, ls, h => by
    simp only [pinResultLocs] at h ⊢
    cases hl : env.lookup p.id with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      obtain ⟨l', hl', hll⟩ := LocalEnv.lookup_rename_some henv hl
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      obtain ⟨rest', hrest', hrr⟩ := pinResultLocs_rename henv ps hrest
      refine ⟨l' :: rest', ?_, by simp only [renameLocs, hll, hrr]⟩
      simp only [hl', hrest', bind, Except.bind, pure, Except.pure]

/-- `k` pairs, then `j` more from the next addresses, is `k + j` pairs. -/
theorem Renaming.extendRange_add (π : Renaming) (n n' k : Nat) :
    ∀ j, Renaming.extendRange (Renaming.extendRange π n n' k) (n + k) (n' + k) j
      = Renaming.extendRange π n n' (k + j)
  | 0 => rfl
  | j + 1 => by
    show (Renaming.extendRange (Renaming.extendRange π n n' k) (n + k) (n' + k) j).extend _ _
      = (Renaming.extendRange π n n' (k + j)).extend _ _
    rw [Renaming.extendRange_add π n n' k j]
    have h1 : n + k + j = n + (k + j) := by omega
    have h2 : n' + k + j = n' + (k + j) := by omega
    rw [h1, h2]
    rfl

/-- Growth composes: `k` cells, then `j` more. -/
theorem Grows.trans {π π₁ π₂ : Renaming} {s s' s₁ s₁' s₂ s₂' : Store} {k j : Nat}
    (h1 : Grows π s s' k π₁ s₁ s₁') (h2 : Grows π₁ s₁ s₁' j π₂ s₂ s₂') :
    Grows π s s' (k + j) π₂ s₂ s₂' := by
  obtain ⟨rfl, hs1, hs1', hle1, -, -⟩ := h1
  obtain ⟨rfl, hs2, hs2', hle2, hinj2, hrel2⟩ := h2
  refine ⟨?_, by omega, by omega, fun a a' ha => hle2 a a' (hle1 a a' ha), hinj2, hrel2⟩
  rw [hs1, hs1']
  exact Renaming.extendRange_add π _ _ k j

/-- A frame entry renamed: the frame environment and the pinned result locations, or the
re-dispatch's arguments. The callee is kept. -/
def Entry.rename (π : Renaming) : Entry → Option Entry
  | .run f env locs =>
      match LocalEnv.rename π env, renameLocs π locs with
      | some env', some locs' => some (.run f env' locs')
      | _, _ => none
  | .again fid args => (renameList π args).map fun a => .again fid a

/-- The cells a frame entry allocates: one per parameter and one per result of the function it
runs; none on a re-dispatch. -/
def Entry.cells : Entry → Nat
  | .run f _ _ => f.args.size + f.results.size
  | .again _ _ => 0

/-- What a frame entry returns on the two sides: the entry renamed under the grown renaming. -/
def FrameEntryRel (π : Renaming) (s s' : Store) (r r' : Entry × Store × AccessTrace) : Prop :=
  ∃ π', Grows π s s' r.1.cells π' r.2.1 r'.2.1 ∧ Entry.rename π' r.1 = some r'.1

set_option hygiene false in
/-- The entry's second half, from a resolved callee `d` renamed to `d'` (`hr`). -/
local macro "entry_tail" : tactic => `(tactic| (
  cases d with
  | again fid₁ a =>
    simp only [Dispatched.rename, Option.map_eq_some_iff] at hr
    obtain ⟨a', ha, rfl⟩ := hr
    simp only [pure_bind]
    exact Sim.pure ⟨π, Grows.refl hπ hrel, by
      simp only [Entry.rename, ha, Option.map_some, List.toList_toArray]⟩
  | target func a =>
    simp only [Dispatched.rename, Option.map_eq_some_iff] at hr
    obtain ⟨a', ha, rfl⟩ := hr
    have hsz : a'.length = a.size := by simpa using renameList_length ha
    dsimp only
    simp only [List.size_toArray, hsz]
    split
    · exact Sim.of_stuck
    · simp only [pure_bind]
      refine ⟨fun out hout => ?_, PanicSim.of_noPanic ?_⟩
      · rw [bind_eq_ok] at hout
        obtain ⟨⟨env₁, s₁⟩, hb, hout⟩ := hout
        rw [bind_eq_ok] at hout
        obtain ⟨⟨env₂, s₂⟩, hd, hout⟩ := hout
        rw [bind_eq_ok] at hout
        obtain ⟨locs, hp, hout⟩ := hout
        cases hout
        obtain ⟨env₁', s₁', π₁, hb', hg₁, henv₁⟩ :=
          bindParams_rename func.args.toList hπ hrel (env := []) rfl ha hb
        obtain ⟨env₂', s₂', π₂, hd', hg₂, henv₂⟩ :=
          allocDecls_rename func.results.toList hg₁.2.2.2.2.1 hg₁.2.2.2.2.2 henv₁ hd
        obtain ⟨locs', hp', hlocs⟩ := pinResultLocs_rename henv₂ func.results.toList hp
        refine ⟨(.run func env₂' locs', s₂', tr'), ?_, π₂, ?_, ?_⟩
        · simp only [List.toList_toArray, hb', hd', hp', bind, Except.bind]
          rfl
        · have hg := Grows.trans hg₁ hg₂
          simpa only [Entry.cells, Array.length_toList] using hg
        · simp only [Entry.rename, henv₂, hlocs]
      · refine NoPanic.bind (bindParams_noPanic _ _ _ _) fun p => ?_
        obtain ⟨_, _⟩ := p
        refine NoPanic.bind (allocDecls_noPanic _ _ _) fun p => ?_
        obtain ⟨_, _⟩ := p
        exact NoPanic.bind (pinResultLocs_noPanic _ _) fun _ => NoPanic.pure _))

/-- **Frame entry commutes with an injective renaming.** In related stores, on arguments
renamed: the callee resolved is the same function; a `run` entry allocates one cell per parameter
and per result on each side, and its frame environment and pinned result locations are renamed
under `π` extended by exactly those cells, in order (`Grows`, `Entry.cells`); a re-dispatch
allocates nothing and its arguments are renamed. The entry's recoverable panic (dispatch on a nil
interface, the auto-dereference of a nil pointer receiver) is the same panic. -/
theorem enterFrame_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (fid : FuncId) {args args' : List GoValue}
    (hargs : renameList π args = some args') :
    Sim (FrameEntryRel π s s') (enterFrame ctx s fid args) (enterFrame ctx s' fid args') := by
  have hlen : args'.length = args.length := renameList_length hargs
  unfold enterFrame enterFrame.plan
  cases callee? ctx fid with
  | none => exact Sim.of_stuck
  | some cal =>
    cases cal with
    | promotion p =>
      simp only [bind_assoc]
      refine Sim.bind (promotedCallee_sim hrel fid p hargs) fun r r' hr _ => ?_
      obtain ⟨d, tr⟩ := r
      obtain ⟨d', tr'⟩ := r'
      dsimp only at hr ⊢
      entry_tail
    | func func =>
      dsimp only
      rw [hlen]
      split
      · exact Sim.of_stuck
      · simp only [bind_assoc]
        refine Sim.bind (dynamicDispatch?_sim hrel func (args := args.toArray)
          (args' := args'.toArray) hargs) fun r r' hd _ => ?_
        obtain ⟨d?, tr⟩ := r
        obtain ⟨d?', tr'⟩ := r'
        cases d? with
        | none =>
          cases d?' with
          | none =>
            have hr : Dispatched.rename π (.target func args.toArray)
                = some (.target func args'.toArray) := by
              simp only [Dispatched.rename, hargs, Option.map_some]
            generalize Dispatched.target func args.toArray = d at hr ⊢
            generalize Dispatched.target func args'.toArray = d' at hr ⊢
            simp only [pure_bind]
            entry_tail
          | some x => cases hd
        | some d =>
          cases d?' with
          | none => cases hd
          | some d' =>
            have hr : Dispatched.rename π d = some d' := hd
            simp only [pure_bind]
            entry_tail

end GoLean.GoCore.Machine
