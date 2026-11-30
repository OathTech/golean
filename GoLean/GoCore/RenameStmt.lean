import GoLean.GoCore.RenameSync
import GoLean.GoCore.WideValueFacts

/-!
# Renaming addresses: the wide statement operators

[AGENT lane core/symbolic-resolve-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `applyStmtOp` — the machine's wide operators,
target included — commutes with an injective renaming, both clauses (`applyStmtOp_sim`, one
statement over the operator, no exclusion).

How it is put together. A TARGETED operator (`allocNew`, `makeSlice`, `makeMap`, `makeChan`,
`copySlice`, `appendSlice`, `randIntn` with a target) that succeeds had an address for its target
and is its value form followed by the store into the target (`applyStmtOp_eq_value`), so its
success clause is `applyStmtOpValue_rename` and `Mem.store_rename`, under the renaming the value
form returns. Its panic clause is about the machine's own plan, whose target may be nil or no
address at all: the plan runs the value form's text with the target's check in place of none, and
the two sides' checks agree (`targetCheck_pair`). The operators with no target are proved on the
machine's plan directly.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- What a wide operator returns on the two sides: the same residual choice stream and the same
pick records, the stores related under `π` itself or under `π` extended by the two stores' next
addresses (the one allocation a wide operator makes). The access trace is not related. -/
def StmtRel (π : Renaming) (s s' : Store)
    (r r' : Store × Choices × List PickRecord × AccessTrace) : Prop :=
  r'.2.1 = r.2.1 ∧ r'.2.2.1 = r.2.2.1 ∧ ∃ π' : Renaming, π.le π' ∧ π'.Injective
    ∧ Store.Rel π' r.1 r'.1 ∧ (π' = π ∨ π' = π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩)

/-! ## Panics of a plan whose tail cannot panic -/

theorem PanicSim.bindTail {α α' β β' : Type} {x : Except Stop α} {x' : Except Stop α'}
    {f : α → Except Stop β} {f' : α' → Except Stop β'} (hx : PanicSim x x')
    (hf : ∀ a, NoPanic (f a)) : PanicSim (x >>= f) (x' >>= f') := by
  intro m h
  cases hxa : x with
  | error e =>
    rw [hxa] at h
    have he : e = Stop.panic m := Except.error.inj h
    subst he
    rw [hx m hxa]
    exact Eq.refl _
  | ok a => rw [hxa] at h; exact absurd h (hf a m)

theorem PanicSim.map {α α' β β' : Type} {x : Except Stop α} {x' : Except Stop α'}
    {f : α → β} {f' : α' → β'} (hx : PanicSim x x') : PanicSim (f <$> x) (f' <$> x') := by
  intro m h
  cases hxa : x with
  | error e =>
    rw [hxa] at h
    have he : e = Stop.panic m := Except.error.inj h
    subst he
    rw [hx m hxa]
    exact Eq.refl _
  | ok a => rw [hxa] at h; cases h

/-! ## The target's check -/

/-- The check of a target and of its image agree. -/
theorem targetCheck_pair {π : Renaming} {tv tv' : GoValue}
    (h : GoValue.rename π tv = some tv') : CheckPair (targetCheck tv) (targetCheck tv') := by
  have hs : Sim (fun _ _ => True) (targetCheck tv) (targetCheck tv') := by
    unfold targetCheck
    exact Sim.bind (valueAsLoc_sim h) fun _ _ _ _ => Sim.pure trivial
  exact ⟨fun u hu => by obtain ⟨u', hu', -⟩ := hs.1 u hu; exact hu', hs.2⟩

theorem Post.check_bind {check : Except Stop Unit} {β : Type} {f : Unit → Except Stop β} :
    Post (check >>= f) fun _ => check = .ok () := by
  intro b h
  cases check with
  | error e => cases h
  | ok u => rfl

/-- Walk a plan down to its target check. -/
local macro "check_walk" : tactic => `(tactic|
  repeat' first
    | exact Post.check_bind
    | exact Post.stuck
    | exact Post.panic
    | exact Post.error
    | exact Post.throw
    | (refine Post.bind_any fun _ => ?_)
    | split)

/-- A plan of the five stream-free targeted operators that answers ran its target check. -/
theorem applyStmtOpValueCore_planWith_check {check : Except Stop Unit} {s : Store} {op : StmtOp}
    {vs : List GoValue} :
    Post (applyStmtOpValueCore.planWith ctx check s op vs) fun _ => check = .ok () := by
  unfold applyStmtOpValueCore.planWith
  cases op <;> dsimp only <;> check_walk

/-- A plan of the seven targeted operators that answers ran its target check. -/
theorem applyStmtOpValue_planWith_check {check : Except Stop Unit} {s : Store} {ch : Choices}
    {op : StmtOp} {nt : Nat} {vs : List GoValue} :
    Post (applyStmtOpValue.planWith ctx check s ch op nt vs) fun _ => check = .ok () := by
  cases op with
  | appendSlice elem => unfold applyStmtOpValue.planWith; dsimp only; check_walk
  | randIntn => unfold applyStmtOpValue.planWith; dsimp only; check_walk
  | _ =>
    simp only [applyStmtOpValue.planWith]
    exact Post.bind applyStmtOpValueCore_planWith_check fun _ h => Post.pure h

/-! ## The targeted operators -/

theorem applyStmtOp.targeted_panicSim {tv tv' : GoValue}
    {p p' : Except Stop (Commit (GoValue × Store × Choices × List PickRecord × AccessTrace))}
    (hp : PanicSim p p') (hck : Post p fun _ => targetCheck tv = .ok ()) :
    PanicSim (applyStmtOp.targeted ctx tv p) (applyStmtOp.targeted ctx tv' p') := by
  intro m hm
  unfold applyStmtOp.targeted at hm ⊢
  cases hpa : p with
  | error e =>
    rw [hpa] at hm
    have he : e = Stop.panic m := Except.error.inj hm
    subst he
    rw [hp m hpa]
    exact Eq.refl _
  | ok c =>
    have hc := hck c hpa
    unfold targetCheck at hc
    cases hl : valueAsLoc tv with
    | error e => rw [hl] at hc; cases hc
    | ok loc => rw [hpa, hl] at hm; cases hm

theorem applyStmtOpCore.targeted_panicSim {tv tv' : GoValue}
    {p p' : Except Stop (Commit (GoValue × Store × AccessTrace))}
    (hp : PanicSim p p') (hck : Post p fun _ => targetCheck tv = .ok ()) :
    PanicSim (applyStmtOpCore.targeted ctx tv p) (applyStmtOpCore.targeted ctx tv' p') := by
  intro m hm
  unfold applyStmtOpCore.targeted at hm ⊢
  cases hpa : p with
  | error e =>
    rw [hpa] at hm
    have he : e = Stop.panic m := Except.error.inj hm
    subst he
    rw [hp m hpa]
    exact Eq.refl _
  | ok c =>
    have hc := hck c hpa
    unfold targetCheck at hc
    cases hl : valueAsLoc tv with
    | error e => rw [hl] at hc; cases hc
    | ok loc => rw [hpa, hl] at hm; cases hm

/-- A targeted operator's plan, target first: a panic on the left is the same panic on the
right, whatever the target is. -/
theorem applyStmtOp_plan_panicSim_targeted {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') {ch : Choices} {op : StmtOp} {nt : Nat} (h : op.hasValueForm = true)
    {tv tv' : GoValue} {rest rest' : List GoValue} (hr : op = .randIntn → rest ≠ [])
    (htv : GoValue.rename π tv = some tv') (hrest : renameList π rest = some rest') :
    PanicSim (applyStmtOp.plan ctx s ch op nt (tv :: rest))
      (applyStmtOp.plan ctx s' ch op nt (tv' :: rest')) := by
  have hcore : ∀ {op : StmtOp},
      PanicSim
        (applyStmtOpCore.targeted ctx tv
          (applyStmtOpValueCore.planWith ctx (targetCheck tv) s op rest))
        (applyStmtOpCore.targeted ctx tv'
          (applyStmtOpValueCore.planWith ctx (targetCheck tv') s' op rest')) := fun {_} =>
    applyStmtOpCore.targeted_panicSim
      (applyStmtOpValueCore_planWith_panicSim hrel (targetCheck_pair htv) hrest)
      applyStmtOpValueCore_planWith_check
  have hwide : ∀ {op : StmtOp},
      PanicSim
        (applyStmtOp.targeted ctx tv
          (applyStmtOpValue.planWith ctx (targetCheck tv) s ch op nt rest))
        (applyStmtOp.targeted ctx tv'
          (applyStmtOpValue.planWith ctx (targetCheck tv') s' ch op nt rest')) := fun {_} =>
    applyStmtOp.targeted_panicSim
      (applyStmtOpValue_planWith_panicSim hrel (targetCheck_pair htv) hrest)
      applyStmtOpValue_planWith_check
  cases op with
  | appendSlice elem => unfold applyStmtOp.plan; exact hwide
  | randIntn =>
    rcases rest with _ | ⟨b, rest⟩
    · exact absurd rfl (hr rfl)
    · obtain ⟨b', r1, rfl, -, -⟩ := renameList_cons_inv hrest
      rw [applyStmtOp_plan_randIntn_targeted, applyStmtOp_plan_randIntn_targeted]
      exact hwide
  | allocNew typ =>
    unfold applyStmtOp.plan applyStmtOpCore.plan
    exact PanicSim.bindTail hcore fun _ => NoPanic.pure _
  | makeSlice elem hasCap =>
    unfold applyStmtOp.plan applyStmtOpCore.plan
    exact PanicSim.bindTail hcore fun _ => NoPanic.pure _
  | makeMap hasSpace =>
    unfold applyStmtOp.plan applyStmtOpCore.plan
    exact PanicSim.bindTail hcore fun _ => NoPanic.pure _
  | makeChan elem hasCap =>
    unfold applyStmtOp.plan applyStmtOpCore.plan
    exact PanicSim.bindTail hcore fun _ => NoPanic.pure _
  | copySlice =>
    unfold applyStmtOp.plan applyStmtOpCore.plan
    exact PanicSim.bindTail hcore fun _ => NoPanic.pure _
  | _ => cases h

/-- A targeted operator, target first: both clauses. -/
theorem applyStmtOp_sim_targeted {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {ch : Choices} {op : StmtOp} {nt : Nat} (h : op.hasValueForm = true)
    {tv tv' : GoValue} {rest rest' : List GoValue} (hr : op = .randIntn → rest ≠ [])
    (htv : GoValue.rename π tv = some tv') (hrest : renameList π rest = some rest') :
    Sim (StmtRel π s s') (applyStmtOp ctx s ch op nt (tv :: rest))
      (applyStmtOp ctx s' ch op nt (tv' :: rest')) := by
  refine ⟨fun r hok => ?_, fun m hm => ?_⟩
  · have htgt : ∃ loc, tv = .addr loc := by
      unfold applyStmtOp at hok
      rw [bind_eq_ok] at hok
      obtain ⟨c, hc, -⟩ := hok
      exact applyStmtOp_plan_target h hr c hc
    obtain ⟨loc, rfl⟩ := htgt
    simp only [GoValue.rename, Option.map_eq_some_iff] at htv
    obtain ⟨loc', hloc, rfl⟩ := htv
    rw [applyStmtOp_eq_value h] at hok ⊢
    rw [bind_eq_ok] at hok
    obtain ⟨⟨v, s₁, ch₁, ps, tr⟩, hval, hst⟩ := hok
    obtain ⟨v', s₁', tr', hval', π', hle, hinj', hv', hrel', hshape⟩ :=
      applyStmtOpValue_rename hrel hπ hrest hval
    simp only [storeValue] at hst
    cases hms : Mem.store ctx s₁ loc v with
    | error e => rw [hms] at hst; cases hst
    | ok w =>
      obtain ⟨s₂, tr₂⟩ := w
      rw [hms] at hst
      cases hst
      obtain ⟨s₂', hms', hrel₂, -⟩ :=
        Mem.store_rename hrel' hinj' (Loc.rename_mono hle hloc) hv' hms
      refine ⟨(s₂', ch₁, ps, tr' ++ [.access .write (.data loc'.canon)]), ?_, rfl, rfl, π', hle,
        hinj', hrel₂, ?_⟩
      · rw [hval']
        simp only [bind, Except.bind, storeValue, hms']
        rfl
      · rcases hshape with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
  · unfold applyStmtOp at hm ⊢
    cases hplan : applyStmtOp.plan ctx s ch op nt (tv :: rest) with
    | error e =>
      rw [hplan] at hm
      have he : e = Stop.panic m := Except.error.inj hm
      subst he
      rw [applyStmtOp_plan_panicSim_targeted hrel h hr htv hrest m hplan]
      rfl
    | ok c =>
      rw [hplan] at hm
      exact absurd hm (applyStmtOp_commit_noPanic _ _ _ _ _ c hplan s m)

/-! ## The operators with no target -/

theorem renameEntries_eraseIdx {π : Renaming} :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      ∀ n, renameEntries π (es.eraseIdx n) = some (es'.eraseIdx n)
  | [], _, h, n => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h
    rfl
  | (i, k, v) :: es, es', h, n => by
    simp only [renameEntries] at h
    split at h
    · rename_i k' v' es₁ hk hv hes
      cases h
      cases n with
      | zero => exact hes
      | succ n =>
        simp only [List.eraseIdx_cons_succ, renameEntries, hk, hv, renameEntries_eraseIdx hes n]
    · cases h

theorem renameEntries_eraseIdx! {π : Renaming} {es es' : Array (Nat × GoValue × GoValue)}
    (h : renameEntries π es.toList = some es'.toList) (n : Nat) :
    renameEntries π (es.eraseIdx! n).toList = some (es'.eraseIdx! n).toList := by
  have hsize : es'.size = es.size := by simpa using renameEntries_length h
  by_cases hn : n < es.size
  · have hn' : n < es'.size := hsize ▸ hn
    simp only [Array.eraseIdx!, hn, hn', ↓reduceDIte, Array.toList_eraseIdx]
    exact renameEntries_eraseIdx h n
  · have hn' : ¬ n < es'.size := hsize ▸ hn
    -- Out of bounds, the library's `eraseIdx!` answers the EMPTY array (its `panic!` default).
    simp only [Array.eraseIdx!, hn, hn', ↓reduceDIte, panicWithPosWithDecl, _root_.panic,
      panicCore]
    rfl

theorem renameList_replicate {π : Renaming} {z : GoValue} (hz : GoValue.rename π z = some z) :
    ∀ n, renameList π (List.replicate n z) = some (List.replicate n z)
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, renameList, hz, renameList_replicate hz n]

theorem renameList_map_fixed {π : Renaming} {α : Type} {f : α → GoValue}
    (hf : ∀ a, GoValue.rename π (f a) = some (f a)) :
    ∀ l : List α, renameList π (l.map f) = some (l.map f)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, renameList, hf a, renameList_map_fixed hf l]

theorem intElems_noPanic : ∀ vs : List GoValue, NoPanic (intElems vs)
  | [] => NoPanic.pure _
  | v :: rest => by
    cases v with
    | int n k =>
      simp only [intElems]
      exact NoPanic.bind (intElems_noPanic rest) fun _ => NoPanic.pure _
    | _ => exact NoPanic.stuck _

/-- A run of integers is its own image. -/
theorem intElems_rename {π : Renaming} :
    ∀ {vs vs' : List GoValue} {l : List (Int × IntKind)}, renameList π vs = some vs' →
      intElems vs = .ok l → vs' = vs
  | [], _, _, h, _ => by cases renameList_nil_inv h; rfl
  | v :: rest, vs', l, h, hi => by
    obtain ⟨v', r1, rfl, hv, hr⟩ := renameList_cons_inv h
    cases v with
    | int n k =>
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      simp only [intElems] at hi
      rw [bind_eq_ok] at hi
      obtain ⟨l₀, hl₀, -⟩ := hi
      rw [intElems_rename hr hl₀]
    | _ => cases hi

theorem renderPrintOperand_noPanic (v : GoValue) : NoPanic (renderPrintOperand v) := by
  cases v with
  | int n k => cases k <;> first | exact NoPanic.pure _ | exact NoPanic.stuck _
  | _ => first | exact NoPanic.pure _ | exact NoPanic.stuck _ | exact NoPanic.unsupported _

theorem renderPrint_noPanic (nl : Bool) : ∀ vs : List GoValue, NoPanic (renderPrint nl vs)
  | [] => NoPanic.pure _
  | v :: rest => by
    simp only [renderPrint]
    refine NoPanic.bind (renderPrintOperand_noPanic v) fun _ => ?_
    refine NoPanic.bind (renderPrint_noPanic nl rest) fun _ => ?_
    split
    · split <;> exact NoPanic.pure _
    · exact NoPanic.pure _

/-- An operand `print` accepts holds no address: it is its own image. -/
theorem renderPrintOperand_rename {π : Renaming} {v v' : GoValue} {g : GoString}
    (hv : GoValue.rename π v = some v') (h : renderPrintOperand v = .ok g) : v' = v := by
  rename_cases v hv <;> first | rfl | cases h

theorem renderPrint_rename {π : Renaming} (nl : Bool) :
    ∀ {vs vs' : List GoValue} {g : GoString}, renameList π vs = some vs' →
      renderPrint nl vs = .ok g → vs' = vs
  | [], _, _, h, _ => by cases renameList_nil_inv h; rfl
  | v :: rest, vs', g, h, hp => by
    obtain ⟨v', r1, rfl, hv, hr⟩ := renameList_cons_inv h
    simp only [renderPrint] at hp
    rw [bind_eq_ok] at hp
    obtain ⟨g₁, hg₁, hp⟩ := hp
    rw [bind_eq_ok] at hp
    obtain ⟨g₂, hg₂, -⟩ := hp
    rw [renderPrintOperand_rename hv hg₁, renderPrint_rename nl hr hg₂]

/-- The pure commit: nothing written. -/
theorem commitRel_pure {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    CommitRel π s s' (fun s => pure (s, [])) (fun s => pure (s, [])) := Sim.pure h

theorem applyStmtOpCore_plan_sim_mapAssign {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (keyTy valueTy : Ty) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s (.mapAssign keyTy valueTy) vs)
      (applyStmtOpCore.plan ctx s' (.mapAssign keyTy valueTy) vs') := by
  rcases vs with _ | ⟨b, _ | ⟨k, _ | ⟨v, _ | ⟨x, rest⟩⟩⟩⟩
  · exact Sim.of_stuck
  · exact Sim.of_stuck
  · exact Sim.of_stuck
  · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    obtain ⟨k', r2, rfl, hk, h2⟩ := renameList_cons_inv h1
    obtain ⟨v', r3, rfl, hv, h3⟩ := renameList_cons_inv h2
    cases renameList_nil_inv h3
    exact mapAssignValue_plan_sim hπ hrel keyTy valueTy hb hk hv
  · exact Sim.of_stuck

theorem applyStmtOpCore_plan_sim_mapDelete {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (keyTy : Ty) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s (.mapDelete keyTy) vs)
      (applyStmtOpCore.plan ctx s' (.mapDelete keyTy) vs') := by
  rcases vs with _ | ⟨b, _ | ⟨k, _ | ⟨x, rest⟩⟩⟩
  · exact Sim.of_stuck
  · exact Sim.of_stuck
  · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    obtain ⟨k', r2, rfl, hk, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    simp only [applyStmtOpCore.plan]
    refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
    refine Sim.bind (normalizeValueForTy_sim keyTy hk) fun key key' hkey _ => ?_
    refine Sim.bind (mapEntries_sim hrel hm) fun e e' he _ => ?_
    cases e with
    | none =>
      cases e' with
      | none =>
        dsimp only
        rw [checkKeyHashable_rename hkey]
        exact Sim.bindSame fun _ _ => Sim.pure (commitRel_pure hrel)
      | some x => cases he
    | some x =>
      cases e' with
      | none => cases he
      | some x' =>
        obtain ⟨l, es, n⟩ := x
        obtain ⟨l', es', n'⟩ := x'
        obtain ⟨hl, hes, rfl⟩ := he
        dsimp only
        refine Sim.bind (mapEntryIndex?_sim hπ keyTy hes hkey _) fun i i' hi _ => ?_
        subst hi
        cases i with
        | some i => exact Sim.pure (commitRel_mapWrite hπ hrel hl (renameEntries_eraseIdx! hes i))
        | none => exact Sim.pure (commitRel_mapWrite hπ hrel hl hes)
  · exact Sim.of_stuck

theorem applyStmtOpCore_plan_sim_clearMap {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s .clearMap vs)
      (applyStmtOpCore.plan ctx s' .clearMap vs') := by
  rcases vs with _ | ⟨b, _ | ⟨x, rest⟩⟩
  · exact Sim.of_stuck
  · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    simp only [applyStmtOpCore.plan]
    refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
    refine Sim.bind (mapEntries_sim hrel hm) fun e e' he _ => ?_
    cases e with
    | none =>
      cases e' with
      | none => exact Sim.pure (commitRel_pure hrel)
      | some x => cases he
    | some x =>
      cases e' with
      | none => cases he
      | some x' =>
        obtain ⟨l, es, n⟩ := x
        obtain ⟨l', es', n'⟩ := x'
        obtain ⟨hl, -, rfl⟩ := he
        exact Sim.pure (commitRel_mapWrite hπ hrel hl (es := #[]) (es' := #[]) rfl)
  · exact Sim.of_stuck

theorem applyStmtOpCore_plan_sim_clearSlice {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (elem : Ty) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s (.clearSlice elem) vs)
      (applyStmtOpCore.plan ctx s' (.clearSlice elem) vs') := by
  rcases vs with _ | ⟨b, _ | ⟨x, rest⟩⟩
  · exact Sim.of_stuck
  · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    simp only [applyStmtOpCore.plan]
    refine Sim.bind (valueAsSlice_sim hb) fun sl sl' hsl _ => ?_
    rw [validateSlice_renamed hsl, hsl.2.2.1]
    refine Sim.bindSame fun _ _ => ?_
    refine Sim.bindSame fun zero hz => ?_
    refine Sim.pure ⟨fun r hr => ?_, PanicSim.of_noPanic (Mem.storeRun_noPanic _ _ _ _)⟩
    obtain ⟨s₁, tr⟩ := r
    obtain ⟨s₁', tr', hst', hr'⟩ := Mem.storeRun_rename hπ hrel hsl
      (renameList_replicate (defaultValue_rename π hz) sl.len) hr
    exact ⟨(s₁', tr'), hst', hr'⟩
  · exact Sim.of_stuck

theorem applyStmtOpCore_plan_sim_sortSlice {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (elem : Ty) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s (.sortSlice elem) vs)
      (applyStmtOpCore.plan ctx s' (.sortSlice elem) vs') := by
  rcases vs with _ | ⟨b, _ | ⟨x, rest⟩⟩
  · exact Sim.of_stuck
  · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    simp only [applyStmtOpCore.plan]
    refine Sim.bind (valueAsSlice_sim hb) fun sl sl' hsl _ => ?_
    refine Sim.bind (Mem.loadSlice_sim hrel hsl) fun r r' hr _ => ?_
    obtain ⟨values, trR⟩ := r
    obtain ⟨values', trR'⟩ := r'
    dsimp only at hr ⊢
    refine Sim.bind (R := Eq)
      ⟨fun l hl => ⟨l, by rw [intElems_rename hr hl]; exact hl, rfl⟩,
        fun m hm => absurd hm (intElems_noPanic _ m)⟩ fun l l' hl _ => ?_
    subst hl
    refine Sim.pure ?_
    unfold CommitRel
    refine Sim.bind (R := fun r r' => Store.Rel π r.1 r'.1)
      ⟨fun r hr => ?_, PanicSim.of_noPanic (Mem.storeRun_noPanic _ _ _ _)⟩ fun r r' hr _ => ?_
    · obtain ⟨s₁, tr⟩ := r
      obtain ⟨s₁', tr', hst', hr'⟩ := Mem.storeRun_rename hπ hrel hsl
        (renameList_map_fixed (fun a => by obtain ⟨v, k⟩ := a; rfl) _) hr
      exact ⟨(s₁', tr'), hst', hr'⟩
    · obtain ⟨s₁, tr⟩ := r
      obtain ⟨s₁', tr'⟩ := r'
      exact Sim.pure hr
  · exact Sim.of_stuck

theorem applyStmtOpCore_plan_sim_print {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') (nl : Bool) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (CommitRel π s s') (applyStmtOpCore.plan ctx s (.print nl) vs)
      (applyStmtOpCore.plan ctx s' (.print nl) vs') := by
  simp only [applyStmtOpCore.plan]
  refine Sim.bind (R := fun _ _ => True)
    ⟨fun g hg => ⟨g, by rw [renderPrint_rename nl hvs hg]; exact hg, trivial⟩,
      PanicSim.of_noPanic (renderPrint_noPanic nl vs)⟩ fun _ _ _ _ => ?_
  exact Sim.pure (commitRel_pure hrel)

/-! ## Every wide operator -/

/-- From the stream-free core's plan to the machine's operator: the stream handed back as it
came, no pick. -/
theorem stmtRel_of_core {π : Renaming} (hπ : π.Injective) {s s' : Store} {ch : Choices}
    {p p' : Except Stop (Commit (Store × AccessTrace))} (hplan : Sim (CommitRel π s s') p p') :
    Sim (StmtRel π s s')
      ((p >>= fun c => pure (Commit.withStream ch [] c)) >>= fun c => c s)
      ((p' >>= fun c => pure (Commit.withStream ch [] c)) >>= fun c => c s') := by
  simp only [bind_assoc, pure_bind]
  refine Sim.bind hplan fun c c' hc _ => ?_
  unfold Commit.withStream
  refine Sim.bind hc fun r r' hr _ => ?_
  obtain ⟨s₁, tr⟩ := r
  obtain ⟨s₁', tr'⟩ := r'
  exact Sim.pure ⟨rfl, rfl, π, π.le_refl, hπ, hr, .inl rfl⟩

/-- `randIntn` with no target: the draw made and dropped. -/
theorem applyStmtOp_sim_randIntn_untargeted {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {ch : Choices} {nt : Nat} {b b' : GoValue}
    (hb : renameList π [b] = some [b']) :
    Sim (StmtRel π s s') (applyStmtOp ctx s ch .randIntn nt [b])
      (applyStmtOp ctx s' ch .randIntn nt [b']) := by
  rw [applyStmtOp_randIntn_untargeted, applyStmtOp_randIntn_untargeted]
  refine ⟨fun r hok => ?_, fun m hm => ?_⟩
  · cases hval : applyStmtOpValue ctx s ch .randIntn nt [b] with
    | error e => rw [hval] at hok; cases hok
    | ok q =>
      obtain ⟨val, s₁, ch₁, ps, tr⟩ := q
      rw [hval] at hok
      cases hok
      obtain ⟨val', s₁', tr', hval', π', hle, hinj', -, hrel', hshape⟩ :=
        applyStmtOpValue_rename hrel hπ hb hval
      refine ⟨(s₁', ch₁, ps, tr'), by rw [hval']; rfl, rfl, rfl, π', hle, hinj', hrel', ?_⟩
      rcases hshape with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
  · cases hval : applyStmtOpValue ctx s ch .randIntn nt [b] with
    | error e =>
      rw [hval] at hm
      have he : e = Stop.panic m := Except.error.inj hm
      subst he
      rw [applyStmtOpValue_rename_panic hrel hb hval]
      rfl
    | ok q => rw [hval] at hm; cases hm

/-- **Every wide operator commutes with an injective renaming.** In related stores, on operands
renamed (the target, where there is one, among them) and at the same choice stream: when the
operator answers on the left it answers on the right with the same residual stream and the same
pick records, the stores related under `π` or under `π` extended by the two stores' next
addresses (`StmtRel`); when it panics on the left it panics on the right with the same text.
Exhaustive over `StmtOp`, no exclusion. -/
theorem applyStmtOp_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (ch : Choices) (op : StmtOp) (nt : Nat) :
    Sim (StmtRel π s s') (applyStmtOp ctx s ch op nt vs) (applyStmtOp ctx s' ch op nt vs') := by
  have htgt : op.hasValueForm = true → (op = .randIntn → vs.length ≠ 1) →
      Sim (StmtRel π s s') (applyStmtOp ctx s ch op nt vs)
        (applyStmtOp ctx s' ch op nt vs') := by
    intro h hr
    rcases vs with _ | ⟨tv, rest⟩
    · cases op <;> first | (cases h; done) | exact Sim.of_stuck
    · obtain ⟨tv', rest', rfl, htv, hrest⟩ := renameList_cons_inv hvs
      exact applyStmtOp_sim_targeted hπ hrel h
        (fun he hnil => hr he (by rw [hnil]; rfl)) htv hrest
  cases op with
  | allocNew typ => exact htgt rfl (fun h => by cases h)
  | makeSlice elem hasCap => exact htgt rfl (fun h => by cases h)
  | makeMap hasSpace => exact htgt rfl (fun h => by cases h)
  | makeChan elem hasCap => exact htgt rfl (fun h => by cases h)
  | copySlice => exact htgt rfl (fun h => by cases h)
  | appendSlice elem => exact htgt rfl (fun h => by cases h)
  | randIntn =>
    by_cases h1 : vs.length = 1
    · rcases vs with _ | ⟨b, _ | ⟨x, r⟩⟩
      · cases h1
      · obtain ⟨b', r1, rfl, -, hr1⟩ := renameList_cons_inv hvs
        cases renameList_nil_inv hr1
        exact applyStmtOp_sim_randIntn_untargeted hπ hrel hvs
      · simp at h1
    · exact htgt rfl (fun _ => h1)
  | mapAssign keyTy valueTy =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_mapAssign hπ hrel keyTy valueTy hvs)
  | mapDelete keyTy =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_mapDelete hπ hrel keyTy hvs)
  | clearMap =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_clearMap hπ hrel hvs)
  | clearSlice elem =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_clearSlice hπ hrel elem hvs)
  | sortSlice elem =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_sortSlice hπ hrel elem hvs)
  | print nl =>
    unfold applyStmtOp applyStmtOp.plan
    exact stmtRel_of_core hπ (applyStmtOpCore_plan_sim_print hrel nl hvs)

end GoLean.GoCore.Machine
