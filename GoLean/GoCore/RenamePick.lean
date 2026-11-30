import GoLean.GoCore.RenameIter

/-!
# Renaming addresses: the strict apply with the stream, and the frozen-anchor check

[AGENT lane core/symbolic-resolve-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`).

* `applyStrictOpPick` — the strict operators with the choice stream in hand: the two string
  conversions `[]byte(s)` / `[]rune(s)` draw their capacity and ALLOCATE the fresh backing, every
  other head is the pure `applyStrictOp` — commutes with an injective renaming, both clauses
  (`applyStrictOpPick_sim`). The same residual stream and the same pick records; the value and
  the stores related as a wide operator's are (`WideRel`: under `π`, or `π` extended by the two
  stores' next addresses).
* `unseqUnfrozenPlan?` — the unsequenced scheduler's frozen-anchor check on a target plan —
  refuses a plan exactly when it refuses the renamed plan (`unseqUnfrozenPlan?_isSome`). An
  equation on `isSome` only: the refusal text prints a location.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## The strict apply with the stream -/

/-- What the strict apply returns beside the stream, on the two sides. -/
def PickRel (π : Renaming) (s s' : Store)
    (r r' : (GoValue × Store × AccessTrace) × Choices × List PickRecord) : Prop :=
  r'.2.1 = r.2.1 ∧ r'.2.2 = r.2.2 ∧ WideRel π s s' r.1.1 r'.1.1 r.1.2.1 r'.1.2.1

/-- A conversion's elements are integers: their own image. -/
theorem convElems_arrRel (π : Renaming) (kind : ConvKind) (value : GoString) :
    ArrRel π (convElems kind value) (convElems kind value) := by
  unfold ArrRel
  cases kind <;> simp only [convElems, Array.toList_map] <;>
    exact renameList_map_fixed (fun _ => rfl) _

/-- The conversion's apply at a given slot: the fresh backing allocated on both sides. -/
theorem convCapApplyAt_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') (kind : ConvKind) (literal : Bool) (value : GoString) (pick : Nat) :
    Sim (fun r r' => WideRel π s s' r.1 r'.1 r.2.1 r'.2.1)
      (convCapApplyAt ctx s kind literal value pick)
      (convCapApplyAt ctx s' kind literal value pick) := by
  unfold convCapApplyAt
  dsimp only
  refine Sim.bindSame fun _ _ => ?_
  refine Sim.bindSame fun backing hb => ?_
  have hback : GoValue.rename π backing = some backing := by
    obtain ⟨r', hr', hb'⟩ := buildAppendBackingValue_rename (π := π)
      (show ArrRel π #[] #[] from rfl) (convElems_arrRel π kind value) hb
    rw [hb] at hb'
    cases hb'
    exact hr'
  refine ⟨fun r hr => ?_, PanicSim.of_noPanic
    (NoPanic.bind (Store.alloc_noPanic _ _ _) fun p => by
      obtain ⟨_, _⟩ := p
      exact NoPanic.pure _)⟩
  rw [bind_eq_ok] at hr
  obtain ⟨⟨base, s₁⟩, halloc, hr⟩ := hr
  cases hr
  obtain ⟨l', s₁', halloc', hw⟩ := wideRel_alloc
    (mk := fun l => GoValue.slice
      { base := some l, offset := 0, len := convCount kind value,
        cap := convCapAt kind literal (convCount kind value) pick })
    hrel hπ hback
    (fun π' l l' hl => by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])
    halloc
  exact ⟨(_, s₁', []), by rw [halloc']; rfl, hw⟩

/-- **The strict apply with the stream in hand commutes with an injective renaming.** In
related stores, on operands renamed, at the same choice stream: the same residual stream and the
same pick records; the value renamed and the stores related under `π` (every head but the two
string conversions, which leave each store as it was) or under `π` extended by the two stores'
next addresses (the conversions' fresh backing); a panic is the same panic. Exhaustive over
`StrictOp`. -/
theorem applyStrictOpPick_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (op : StrictOp) (ch : Choices) :
    Sim (PickRel π s s') (applyStrictOpPick ctx s leafOf op vs ch)
      (applyStrictOpPick ctx s' leafOf' op vs' ch) := by
  unfold applyStrictOpPick
  cases hk : op.convKind? with
  | none =>
    dsimp only
    refine Sim.map (applyStrictOp_sim hπ hrel hvs op) fun r r' hr => ?_
    obtain ⟨v, s₁, tr⟩ := r
    obtain ⟨v', s₁', tr'⟩ := r'
    obtain ⟨hv, rfl, rfl⟩ := hr
    exact ⟨rfl, rfl, π, π.le_refl, hπ, hv, hrel, .inl ⟨rfl, rfl, rfl⟩⟩
  | some kl =>
    obtain ⟨kind, literal⟩ := kl
    dsimp only
    unfold convCapApply
    cases ho : convOperand? vs with
    | none =>
      dsimp only
      obtain ⟨msg, hmsg⟩ := convRefuse_eq_error kind vs
      rw [hmsg]
      exact Sim.of_stuck
    | some value =>
      cases convOperand?_some ho
      obtain ⟨v', r1, rfl, hv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      simp only [convOperand?_string]
      exact Sim.map (convCapApplyAt_sim hπ hrel kind literal value _) fun r r' hr =>
        ⟨rfl, rfl, hr⟩

/-! ## The frozen-anchor check -/

/-- One direction: a plan the check refuses on the left it refuses on the right. -/
theorem unseqUnfrozenAnchor?_isSome_of {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    ∀ (steps : List TargetStep) (a a' : GoValue) (idxs idxs' : List GoValue),
      GoValue.rename π a = some a' → renameList π idxs = some idxs' →
      (unseqUnfrozenAnchor? ctx s a steps idxs).isSome = true →
      (unseqUnfrozenAnchor? ctx s' a' steps idxs').isSome = true
  | [], a, a', idxs, idxs', _, _, hs => by
    cases a <;> simp [unseqUnfrozenAnchor?] at hs
  | st :: steps, a, a', idxs, idxs', ha, hi, hs => by
    cases a with
    | addr loc =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at ha
      obtain ⟨loc', hloc, rfl⟩ := ha
      cases st with
      | field tid f =>
        simp only [unseqUnfrozenAnchor?] at hs ⊢
        exact unseqUnfrozenAnchor?_isSome_of h steps _ _ idxs idxs'
          (by simp only [GoValue.rename, Loc.rename, hloc, Option.map_some]) hi hs
      | index =>
        rcases idxs with _ | ⟨i, idxs⟩
        · simp [unseqUnfrozenAnchor?] at hs
        · obtain ⟨i', r1, rfl, hiv, hr1⟩ := renameList_cons_inv hi
          simp only [unseqUnfrozenAnchor?] at hs ⊢
          cases hl : loadLoc ctx s loc with
          | error e => simp [hl] at hs
          | ok v =>
            obtain ⟨v', hv', hl'⟩ := loadLoc_rename h hloc hl
            rw [hl] at hs
            rw [hl']
            rename_cases v hv' <;> try (simp at hs; done)
            · -- an array cell: the walk goes on at the element
              dsimp only at hs ⊢
              cases hn : valueAsInt i with
              | error e => simp [hn] at hs
              | ok n =>
                cases valueAsInt_rename hn hiv
                rw [hn] at hs ⊢
                exact unseqUnfrozenAnchor?_isSome_of h steps _ _ idxs r1
                  (by simp only [GoValue.rename, Loc.rename, hloc, Option.map_some]) hr1 hs
            · -- a slice cell: refused on both sides
              rfl
    | slice sl =>
      obtain ⟨sl', rfl, hsr⟩ := SliceValue.renamed_of_rename ha
      cases st with
      | field tid f => simp [unseqUnfrozenAnchor?] at hs
      | index =>
        rcases idxs with _ | ⟨i, idxs⟩
        · simp [unseqUnfrozenAnchor?] at hs
        · obtain ⟨i', r1, rfl, hiv, hr1⟩ := renameList_cons_inv hi
          simp only [unseqUnfrozenAnchor?] at hs ⊢
          cases hn : valueAsInt i with
          | error e => simp [hn] at hs
          | ok n =>
            cases valueAsInt_rename hn hiv
            rw [hn] at hs ⊢
            dsimp only at hs ⊢
            cases hsl : sliceIndexLoc sl n with
            | error e => simp [hsl] at hs
            | ok l =>
              obtain ⟨l', hsl', hll⟩ := (sliceIndexLoc_sim hsr n).1 l hsl
              rw [hsl] at hs
              rw [hsl']
              exact unseqUnfrozenAnchor?_isSome_of h steps _ _ idxs r1
                (by simp only [GoValue.rename, hll, Option.map_some]) hr1 hs
    | _ => simp [unseqUnfrozenAnchor?] at hs

/-- **The frozen-anchor check refuses a plan exactly when it refuses the renamed plan.** (The
converse direction is the forward one at the inverse renaming, which `Store.Rel` provides.) -/
theorem unseqUnfrozenPlan?_isSome {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {r r' : TargetRef} (hr : TargetRef.rename π r = some r') :
    (unseqUnfrozenPlan? ctx s' r').isSome = (unseqUnfrozenPlan? ctx s r).isSome := by
  have hinv := h.invBelow_isInv hπ
  cases r with
  | mapElem b k kt vt =>
    simp only [TargetRef.rename] at hr
    split at hr
    · cases hr; rfl
    · cases hr
  | chain anchor idxs steps =>
    simp only [TargetRef.rename] at hr
    split at hr
    · rename_i anchor' idxs' ha hi
      cases hr
      simp only [unseqUnfrozenPlan?]
      rw [Bool.eq_iff_iff]
      exact ⟨unseqUnfrozenAnchor?_isSome_of (h.inv hinv) steps _ _ _ _
          (GoValue.rename_inv hinv ha) (renameList_inv hinv hi),
        unseqUnfrozenAnchor?_isSome_of h steps _ _ _ _ ha hi⟩
    · cases hr

end GoLean.GoCore.Machine
