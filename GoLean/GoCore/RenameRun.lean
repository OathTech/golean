import GoLean.GoCore.RenameStore

/-!
# Renaming addresses: element runs and slices

[AGENT lane design/symbolic-memory-1128], 2026-11-30. The multi-element memory primitives the
wide operators use — `Mem.loadElems`, `Mem.storeElems`, `Mem.loadRun`, `Mem.storeRun`,
`Mem.loadSlice` — commute with the renaming (`docs/2026-11-28_symbolic-memory-design.md`). One
direction, as in `RenameMem.lean`. None of them allocates: the renaming is the same before and
after. A slice is renamed by renaming its backing's base location; its offset, length and
capacity are kept (`SliceValue.Renamed`).
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- A slice header and its image: the base location renamed (or absent on both sides), the
numbers kept. This is what `GoValue.rename` does to a `.slice`. -/
def SliceValue.Renamed (π : Renaming) (sl sl' : SliceValue) : Prop :=
  renameOptLoc π sl.base = some sl'.base ∧ sl'.offset = sl.offset ∧ sl'.len = sl.len
    ∧ sl'.cap = sl.cap

theorem SliceValue.renamed_of_rename {π : Renaming} {sl : SliceValue} {v' : GoValue}
    (h : GoValue.rename π (.slice sl) = some v') :
    ∃ sl', v' = .slice sl' ∧ SliceValue.Renamed π sl sl' := by
  simp only [GoValue.rename, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨_, rfl, hb, rfl, rfl, rfl⟩

theorem SliceValue.Renamed.rename {π : Renaming} {sl sl' : SliceValue}
    (h : SliceValue.Renamed π sl sl') : GoValue.rename π (.slice sl) = some (.slice sl') := by
  obtain ⟨hb, ho, hl, hc⟩ := h
  obtain ⟨b', o', l', c'⟩ := sl'
  simp only at hb ho hl hc
  subst ho; subst hl; subst hc
  simp only [GoValue.rename, hb, Option.map_some]

/-- A slice's shape check reads no address. -/
theorem validateSlice_renamed {π : Renaming} {sl sl' : SliceValue}
    (h : SliceValue.Renamed π sl sl') : validateSlice sl' = validateSlice sl := by
  obtain ⟨hb, ho, hl, hc⟩ := h
  obtain ⟨b, o, l, c⟩ := sl
  obtain ⟨b', o', l', c'⟩ := sl'
  simp only at hb ho hl hc
  subst ho; subst hl; subst hc
  cases b with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hb
    subst hb
    rfl
  | some x =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨x', -, rfl⟩ := hb
    rfl

/-- A run of element loads commutes with the renaming. -/
theorem Mem.loadElems_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {base base' : Loc} (hb : Loc.rename π base = some base') :
    ∀ (n start : Nat) {vs : List GoValue} {tr : AccessTrace},
      Mem.loadElems ctx s base start n = .ok (vs, tr) →
      ∃ vs' tr', renameList π vs = some vs' ∧ Mem.loadElems ctx s' base' start n = .ok (vs', tr')
  | 0, start, vs, tr, hl => by
    simp only [Mem.loadElems, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨[], [], rfl, rfl⟩
  | n + 1, start, vs, tr, hl => by
    simp only [Mem.loadElems, bind, Except.bind] at hl ⊢
    cases h1 : Mem.load ctx s (.index base (Int.ofNat start)) with
    | error e => rw [h1] at hl; cases hl
    | ok r1 =>
      obtain ⟨v, t⟩ := r1
      rw [h1] at hl
      simp only at hl
      cases h2 : Mem.loadElems ctx s base (start + 1) n with
      | error e => rw [h2] at hl; cases hl
      | ok r2 =>
        obtain ⟨ws, ts⟩ := r2
        rw [h2] at hl
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hidx : Loc.rename π (.index base (Int.ofNat start))
            = some (.index base' (Int.ofNat start)) := by
          simp only [Loc.rename, hb, Option.map_some]
        obtain ⟨v', t', hv', h1'⟩ := Mem.load_rename h hidx h1
        obtain ⟨ws', ts', hws', h2'⟩ := Mem.loadElems_rename h hb n (start + 1) h2
        refine ⟨v' :: ws', t' ++ ts', by simp only [renameList, hv', hws'], ?_⟩
        rw [h1']
        simp only
        rw [h2']
        rfl

/-- A run of element stores commutes with the renaming; the stores stay related under the same
renaming. -/
theorem Mem.storeElems_rename {π : Renaming} (hπ : π.Injective) {base base' : Loc}
    (hb : Loc.rename π base = some base') :
    ∀ (vs : List GoValue) {vs' : List GoValue} {s s' s₁ : Store} (start : Nat)
      {tr : AccessTrace}, Store.Rel π s s' → renameList π vs = some vs' →
      Mem.storeElems ctx s base start vs = .ok (s₁, tr) →
      ∃ s₁' tr', Mem.storeElems ctx s' base' start vs' = .ok (s₁', tr') ∧ Store.Rel π s₁ s₁'
  | [], vs', s, s', s₁, start, tr, h, hvs, hst => by
    simp only [renameList, Option.some.injEq] at hvs
    subst hvs
    simp only [Mem.storeElems, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨s', [], rfl, h⟩
  | v :: vs, vs', s, s', s₁, start, tr, h, hvs, hst => by
    simp only [renameList] at hvs
    cases hv1 : GoValue.rename π v with
    | none => rw [hv1] at hvs; cases hvs
    | some v' =>
      cases hv2 : renameList π vs with
      | none => rw [hv1, hv2] at hvs; cases hvs
      | some ws' =>
        rw [hv1, hv2] at hvs
        cases hvs
        simp only [Mem.storeElems, bind, Except.bind] at hst ⊢
        cases h1 : Mem.store ctx s (.index base (Int.ofNat start)) v with
        | error e => rw [h1] at hst; cases hst
        | ok r1 =>
          obtain ⟨s₂, t⟩ := r1
          rw [h1] at hst
          simp only at hst
          cases h2 : Mem.storeElems ctx s₂ base (start + 1) vs with
          | error e => rw [h2] at hst; cases hst
          | ok r2 =>
            obtain ⟨s₃, ts⟩ := r2
            rw [h2] at hst
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have hidx : Loc.rename π (.index base (Int.ofNat start))
                = some (.index base' (Int.ofNat start)) := by
              simp only [Loc.rename, hb, Option.map_some]
            obtain ⟨s₂', h1', hrel₂, -⟩ := Mem.store_rename h hπ hidx hv1 h1
            obtain ⟨s₃', ts', h2', hrel₃⟩ :=
              Mem.storeElems_rename hπ hb vs (start + 1) hrel₂ hv2 h2
            refine ⟨s₃', [.access .write (.data (Loc.index base' (Int.ofNat start)).canon)] ++ ts',
              ?_, hrel₃⟩
            rw [h1']
            simp only
            rw [h2']
            rfl

/-- A run of element stores keeps the heap's size. -/
theorem Mem.storeElems_size {base : Loc} :
    ∀ (vs : List GoValue) {s s₁ : Store} (start : Nat) {tr : AccessTrace},
      Mem.storeElems ctx s base start vs = .ok (s₁, tr) → s₁.heap.size = s.heap.size
  | [], s, s₁, start, tr, h => by
    simp only [Mem.storeElems, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | v :: vs, s, s₁, start, tr, h => by
    simp only [Mem.storeElems, bind_eq_ok] at h
    obtain ⟨⟨s₂, t⟩, h1, ⟨s₃, ts⟩, h2, h3⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    rw [← h3.1, Mem.storeElems_size vs (start + 1) h2]
    exact Mem.store_shape h1

/-- A run written into a slice's backing keeps the heap's size. -/
theorem Mem.storeRun_size {s s₁ : Store} {sl : SliceValue} {start : Nat} {vs : List GoValue}
    {tr : AccessTrace} (h : Mem.storeRun ctx s sl start vs = .ok (s₁, tr)) :
    s₁.heap.size = s.heap.size := by
  unfold Mem.storeRun at h
  split at h
  · exact Mem.storeElems_size vs _ h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
    · cases h

/-- `copy`'s source run. -/
theorem Mem.loadRun_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl') {count : Nat}
    {vs : List GoValue} {tr : AccessTrace} (hl : Mem.loadRun ctx s sl count = .ok (vs, tr)) :
    ∃ vs' tr', renameList π vs = some vs' ∧ Mem.loadRun ctx s' sl' count = .ok (vs', tr') := by
  obtain ⟨hb, ho, hlen, hc⟩ := hsl
  unfold Mem.loadRun at hl ⊢
  cases hsb : sl.base with
  | none =>
    rw [hsb] at hb hl
    simp only [renameOptLoc, Option.some.injEq] at hb
    rw [← hb]
    simp only at hl ⊢
    split at hl
    · rename_i hz
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨[], [], rfl, by rw [ite_eq_left hz]; rfl⟩
    · cases hl
  | some b =>
    rw [hsb] at hb hl
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', hb''⟩ := hb
    rw [← hb'']
    simp only at hl ⊢
    rw [ho]
    exact Mem.loadElems_rename h hb' count sl.offset hl

/-- A run written into a slice's backing. -/
theorem Mem.storeRun_rename {π : Renaming} (hπ : π.Injective) {s s' s₁ : Store}
    (h : Store.Rel π s s') {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl')
    {start : Nat} {vs vs' : List GoValue} {tr : AccessTrace}
    (hvs : renameList π vs = some vs') (hst : Mem.storeRun ctx s sl start vs = .ok (s₁, tr)) :
    ∃ s₁' tr', Mem.storeRun ctx s' sl' start vs' = .ok (s₁', tr') ∧ Store.Rel π s₁ s₁' := by
  obtain ⟨hb, ho, hlen, hc⟩ := hsl
  unfold Mem.storeRun at hst ⊢
  cases hsb : sl.base with
  | none =>
    rw [hsb] at hb hst
    simp only [renameOptLoc, Option.some.injEq] at hb
    rw [← hb]
    simp only at hst ⊢
    cases vs with
    | nil =>
      simp only [renameList, Option.some.injEq] at hvs
      subst hvs
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact ⟨s', [], rfl, h⟩
    | cons v vs => cases hst
  | some b =>
    rw [hsb] at hb hst
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', hb''⟩ := hb
    rw [← hb'']
    simp only at hst ⊢
    rw [ho]
    exact Mem.storeElems_rename hπ hb' vs (sl.offset + start) h hvs hst

/-- The read of a slice's visible elements. -/
theorem Mem.loadSlice_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {sl sl' : SliceValue} (hsl : SliceValue.Renamed π sl sl') {vs : Array GoValue}
    {tr : AccessTrace} (hl : Mem.loadSlice ctx s sl = .ok (vs, tr)) :
    ∃ vs' tr', renameList π vs.toList = some vs'
      ∧ Mem.loadSlice ctx s' sl' = .ok (vs'.toArray, tr') := by
  have hval := validateSlice_renamed hsl
  obtain ⟨hb, ho, hlen, hc⟩ := hsl
  unfold Mem.loadSlice at hl ⊢
  rw [hval]
  cases hv : validateSlice sl with
  | error e => rw [hv] at hl; cases hl
  | ok u =>
    rw [hv] at hl
    simp only [bind, Except.bind] at hl ⊢
    cases hsb : sl.base with
    | none =>
      rw [hsb] at hb hl
      simp only [renameOptLoc, Option.some.injEq] at hb
      rw [← hb]
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl ⊢
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨[], [], rfl, rfl, rfl⟩
    | some b =>
      rw [hsb] at hb hl
      simp only [renameOptLoc, Option.map_eq_some_iff] at hb
      obtain ⟨b', hb', hb''⟩ := hb
      rw [← hb'']
      simp only at hl ⊢
      cases he : Mem.loadElems ctx s b sl.offset sl.len with
      | error e => rw [he] at hl; cases hl
      | ok r =>
        obtain ⟨ws, ts⟩ := r
        rw [he] at hl
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨ws', ts', hws, he'⟩ := Mem.loadElems_rename h hb' sl.len sl.offset he
        refine ⟨ws', ts', by simpa using hws, ?_⟩
        rw [ho, hlen, he']
        rfl

end GoLean.GoCore.Machine
