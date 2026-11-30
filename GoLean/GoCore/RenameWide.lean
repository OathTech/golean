import GoLean.GoCore.RenameBuild
import GoLean.GoCore.Machine

/-!
# Renaming addresses: the wide operators' value forms

[AGENT lane design/symbolic-memory-1128], 2026-11-30. The seven targeted wide operators, in
their one text (`applyStmtOpValueCore.planWith`, `applyStmtOpValue.planWith`, at any target
check), commute with the renaming (`docs/2026-11-28_symbolic-memory-design.md`). One direction,
as in `RenameMem.lean`.

What a successful run on the left gives on the right (`WideRel`): the same plan succeeds on the
renamed operands in the related store, and there is a renaming `π'` — `π` itself, or `π`
extended by the pair of the two stores' next addresses when the operator allocated — under which
the returned value is renamed and the resulting stores are related. The choice stream left and
the pick records are EQUAL on the two sides.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- The outcome of a wide operator on the two sides: a renaming `π'`, still injective, renames
the value and relates the stores, and WHICH renaming it is is determined by whether the heap
grew — on both sides alike: `π' = π` and both heaps keep their sizes, or `π'` is `π` extended by
the two stores' next addresses and both heaps grew by one cell. -/
def WideRel (π : Renaming) (s s' : Store) (v v' : GoValue) (s₁ s₁' : Store) : Prop :=
  ∃ π' : Renaming, π.le π' ∧ π'.Injective ∧ GoValue.rename π' v = some v' ∧ Store.Rel π' s₁ s₁'
    ∧ ((π' = π ∧ s₁.heap.size = s.heap.size ∧ s₁'.heap.size = s'.heap.size)
      ∨ (π' = π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩ ∧ s₁.heap.size = s.heap.size + 1
          ∧ s₁'.heap.size = s'.heap.size + 1))

theorem renameList_cons_inv {π : Renaming} {v : GoValue} {vs l : List GoValue}
    (h : renameList π (v :: vs) = some l) :
    ∃ v' vs', l = v' :: vs' ∧ GoValue.rename π v = some v' ∧ renameList π vs = some vs' := by
  simp only [renameList] at h
  cases h1 : GoValue.rename π v with
  | none => rw [h1] at h; cases h
  | some w' =>
    cases h2 : renameList π vs with
    | none => rw [h1, h2] at h; cases h
    | some ws' =>
      rw [h1, h2] at h
      cases h
      exact ⟨w', ws', rfl, rfl, rfl⟩

theorem renameList_nil_inv {π : Renaming} {l : List GoValue} (h : renameList π [] = some l) :
    l = [] := by
  simp only [renameList, Option.some.injEq] at h
  exact h.symm

/-- An integer operand is its own image. -/
theorem valueAsInt_rename {π : Renaming} {v v' : GoValue} {n : Int}
    (h : valueAsInt v = .ok n) (hv : GoValue.rename π v = some v') : v' = v := by
  cases v <;> simp [valueAsInt, stuck_def] at h
  simp only [GoValue.rename, Option.some.injEq] at hv
  exact hv.symm

/-- A slice operand's image is a slice, with the renamed header. -/
theorem valueAsSlice_rename {π : Renaming} {v v' : GoValue} {sl : SliceValue}
    (h : valueAsSlice v = .ok sl) (hv : GoValue.rename π v = some v') :
    ∃ sl', valueAsSlice v' = .ok sl' ∧ SliceValue.Renamed π sl sl' := by
  cases v <;> simp [valueAsSlice, stuck_def] at h
  subst h
  obtain ⟨sl', rfl, hr⟩ := SliceValue.renamed_of_rename hv
  exact ⟨sl', rfl, hr⟩

/-- The plans of the operators that read no memory do not depend on the store. -/
theorem applyStmtOpValueCore_planWith_store_irrel (check : Except Stop Unit) (s s' : Store)
    (vs : List GoValue) {op : StmtOp} (hop : op ≠ .copySlice) :
    applyStmtOpValueCore.planWith ctx check s' op vs
      = applyStmtOpValueCore.planWith ctx check s op vs := by
  cases op <;> first | rfl | exact absurd rfl hop

/-- An allocating commit's outcome: a value built from the fresh location. -/
theorem wideRel_alloc {π : Renaming} {s s' : Store} (h : Store.Rel π s s') (hπ : π.Injective)
    {backing backing' : GoValue} {ty : Ty} (hb : GoValue.rename π backing = some backing')
    {mk : Loc → GoValue}
    (hmk : ∀ (π' : Renaming) (l l' : Loc), Loc.rename π' l = some l' →
      GoValue.rename π' (mk l) = some (mk l'))
    {nloc : Loc} {s₁ : Store} (ha : Store.alloc ctx s backing ty = .ok (nloc, s₁)) :
    ∃ l' s₁', Store.alloc ctx s' backing' ty = .ok (l', s₁')
      ∧ WideRel π s s' (mk nloc) (mk l') s₁ s₁' := by
  obtain ⟨l', s₁', ha', -, -, hle, hinj, hloc, hrel⟩ := Store.alloc_rename h hπ hb ha
  exact ⟨l', s₁', ha', _, hle, hinj, hmk _ _ _ hloc, hrel,
    .inr ⟨rfl, (alloc_shape ha).2.1, (alloc_shape ha').2.1⟩⟩

/-- A payload-cell allocation's outcome. -/
theorem wideRel_allocCell {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {c c' : HeapCell} (hc : HeapCell.rename π c = some c')
    {mk : Loc → GoValue}
    (hmk : ∀ (π' : Renaming) (l l' : Loc), Loc.rename π' l = some l' →
      GoValue.rename π' (mk l) = some (mk l')) :
    WideRel π s s' (mk (s.allocCell c).1) (mk (s'.allocCell c').1) (s.allocCell c).2
      (s'.allocCell c').2 := by
  obtain ⟨hle, hinj, hloc, hrel⟩ := h.allocCell hπ hc
  exact ⟨_, hle, hinj, hmk _ _ _ hloc, hrel,
    .inr ⟨rfl, (allocCell_shape rfl).2.1, (allocCell_shape rfl).2.1⟩⟩

/-- **The five stream-free targeted operators commute with the renaming** (their one text, at
any target check). -/
theorem applyStmtOpValueCore_planWith_rename {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') (hπ : π.Injective) {check : Except Stop Unit} {op : StmtOp}
    {vs vs' : List GoValue} {c : Commit (GoValue × Store × AccessTrace)} {v : GoValue}
    {s₁ : Store} {tr : AccessTrace} (hvs : renameList π vs = some vs')
    (hplan : applyStmtOpValueCore.planWith ctx check s op vs = .ok c)
    (h : c s = .ok (v, s₁, tr)) :
    ∃ c' v' s₁' tr', applyStmtOpValueCore.planWith ctx check s' op vs' = .ok c'
      ∧ c' s' = .ok (v', s₁', tr') ∧ WideRel π s s' v v' s₁ s₁' := by
  by_cases hcopy : op = .copySlice
  · subst hcopy
    rw [applyStmtOpValueCore.planWith.eq_def] at hplan
    simp only at hplan
    split at hplan
    · rename_i dstV srcV
      obtain ⟨dstV', r1, rfl, hdv, hr1⟩ := renameList_cons_inv hvs
      obtain ⟨srcV', r2, rfl, hsv, hr2⟩ := renameList_cons_inv hr1
      cases renameList_nil_inv hr2
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
      obtain ⟨dst, hdst, src, hsrc, u1, hv1, u2, hv2, ⟨values, trR⟩, hread, u3, hck, rfl⟩ := hplan
      simp only [bind_eq_ok, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨current, trW⟩, hwrite, h⟩ := h
      simp only at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨dst', hdst', hdr⟩ := valueAsSlice_rename hdst hdv
      obtain ⟨src', hsrc', hsr⟩ := valueAsSlice_rename hsrc hsv
      have hlenD : dst'.len = dst.len := hdr.2.2.1
      have hlenS : src'.len = src.len := hsr.2.2.1
      obtain ⟨values', trR', hvals, hread'⟩ := Mem.loadRun_rename hrel hsr hread
      obtain ⟨current', trW', hwrite', hrel'⟩ := Mem.storeRun_rename hπ hrel hdr hvals hwrite
      refine ⟨fun s => do
          let (current, trW) ← Mem.storeRun ctx s dst' 0 values'
          return (.int (Int.ofNat (Nat.min dst'.len src'.len)), current, trR' ++ trW),
        .int (Int.ofNat (Nat.min dst'.len src'.len)), current', trR' ++ trW', ?_, ?_, ?_⟩
      · simp only [applyStmtOpValueCore.planWith, hdst', hsrc', validateSlice_renamed hdr,
          validateSlice_renamed hsr, hv1, hv2, hlenD, hlenS, hread', hck, bind, Except.bind]
        rfl
      · simp only [hwrite', bind, Except.bind]
        rfl
      · exact ⟨π, π.le_refl, hπ, by simp only [GoValue.rename, hlenD, hlenS], hrel',
          .inl ⟨rfl, Mem.storeRun_size hwrite, Mem.storeRun_size hwrite'⟩⟩
    · simp at hplan
  · -- the allocating operators: integer operands only (their own images), no memory read
    have hirr := applyStmtOpValueCore_planWith_store_irrel (ctx := ctx) check s s'
    have hplan0 := hplan
    rw [applyStmtOpValueCore.planWith.eq_def] at hplan
    split at hplan
    · -- allocNew
      rename_i typ
      split at hplan
      · rename_i value
        obtain ⟨value', r1, rfl, hval, hr1⟩ := renameList_cons_inv hvs
        cases renameList_nil_inv hr1
        simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
        obtain ⟨u, hck, rfl⟩ := hplan
        simp only [bind_eq_ok] at h
        obtain ⟨⟨nloc, σa⟩, halloc, h⟩ := h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨l', s₁', halloc', hw⟩ := wideRel_alloc (mk := GoValue.addr) hrel hπ hval
          (fun π' l l' hl => by simp only [GoValue.rename, hl, Option.map_some]) halloc
        refine ⟨fun s => do
            let (nloc, s₁) ← Store.alloc ctx s value' typ
            return (.addr nloc, s₁, []), .addr l', s₁', [], ?_, ?_, hw⟩
        · simp only [applyStmtOpValueCore.planWith, hck, bind, Except.bind]
          rfl
        · simp only [halloc', bind, Except.bind]
          rfl
      · simp at hplan
    · -- makeSlice
      rename_i elem hasCap
      split at hplan
      all_goals try (simp [Bind.bind, Except.bind] at hplan; done)
      · -- no explicit cap
        rename_i lenV
        obtain ⟨lenV', r1, rfl, hlv, hr1⟩ := renameList_cons_inv hvs
        cases renameList_nil_inv hr1
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok] at hplan
        obtain ⟨lenValue, hlenV, elemSize, hsz, hplan⟩ := hplan
        cases valueAsInt_rename hlenV hlv
        split at hplan
        · split at hplan <;> simp [Bind.bind, Except.bind] at hplan
        · split at hplan
          · simp [Bind.bind, Except.bind] at hplan
          simp only [bind_eq_ok] at hplan
          obtain ⟨elemLeaves, hleaves, hplan⟩ := hplan
          split at hplan
          · simp [Bind.bind, Except.bind] at hplan
          simp only [bind_eq_ok, Except.ok.injEq] at hplan
          obtain ⟨backing, hbacking, u, hck, rfl⟩ := hplan
          simp only [bind_eq_ok] at h
          obtain ⟨⟨base, σa⟩, halloc, h⟩ := h
          dsimp only at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨l', s₁', halloc', hw⟩ := wideRel_alloc
            (mk := fun l => .slice { base := some l, offset := 0, len := lenValue.toNat, cap := lenValue.toNat }) hrel hπ
            (buildDefaultArrayValue_rename π hbacking)
            (fun π' l l' hl => by simp [GoValue.rename, renameOptLoc, hl])
            halloc
          refine ⟨_, _, s₁', [], (hirr _ hcopy).trans hplan0, ?_, hw⟩
          simp only [halloc', bind, Except.bind]
      · -- explicit cap
        rename_i lenV capV
        obtain ⟨lenV', r1, rfl, hlv, hr1⟩ := renameList_cons_inv hvs
        obtain ⟨capV', r2, rfl, hcv, hr2⟩ := renameList_cons_inv hr1
        cases renameList_nil_inv hr2
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok] at hplan
        obtain ⟨lenValue, hlenV, capValue, hcapV, elemSize, hsz, hplan⟩ := hplan
        cases valueAsInt_rename hlenV hlv
        cases valueAsInt_rename hcapV hcv
        split at hplan
        · split at hplan <;> simp [Bind.bind, Except.bind] at hplan
        · split at hplan
          · simp [Bind.bind, Except.bind] at hplan
          simp only [bind_eq_ok] at hplan
          obtain ⟨elemLeaves, hleaves, hplan⟩ := hplan
          split at hplan
          · simp [Bind.bind, Except.bind] at hplan
          simp only [bind_eq_ok, Except.ok.injEq] at hplan
          obtain ⟨backing, hbacking, u, hck, rfl⟩ := hplan
          simp only [bind_eq_ok] at h
          obtain ⟨⟨base, σa⟩, halloc, h⟩ := h
          dsimp only at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨l', s₁', halloc', hw⟩ := wideRel_alloc
            (mk := fun l => .slice { base := some l, offset := 0, len := lenValue.toNat, cap := capValue.toNat }) hrel hπ
            (buildDefaultArrayValue_rename π hbacking)
            (fun π' l l' hl => by simp [GoValue.rename, renameOptLoc, hl])
            halloc
          refine ⟨_, _, s₁', [], (hirr _ hcopy).trans hplan0, ?_, hw⟩
          simp only [halloc', bind, Except.bind]
    · -- makeMap
      rename_i hasSpace
      split at hplan
      all_goals try (simp [Bind.bind, Except.bind] at hplan; done)
      · -- no space hint
        cases renameList_nil_inv hvs
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
        obtain ⟨u, hck, rfl⟩ := hplan
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, _, [], (hirr _ hcopy).trans hplan0, rfl,
          wideRel_allocCell (c := .mapPayload #[] 0) (c' := .mapPayload #[] 0)
            (mk := fun l => .map { base := some l }) hrel hπ
            (by simp [HeapCell.rename, renameEntries])
            (fun π' l l' hl => by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])⟩
      · -- with space hint
        rename_i spaceV
        obtain ⟨spaceV', r1, rfl, hsv, hr1⟩ := renameList_cons_inv hvs
        cases renameList_nil_inv hr1
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
        obtain ⟨sz, hsz, u, hck, rfl⟩ := hplan
        cases valueAsInt_rename hsz hsv
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, _, [], (hirr _ hcopy).trans hplan0, rfl,
          wideRel_allocCell (c := .mapPayload #[] 0) (c' := .mapPayload #[] 0)
            (mk := fun l => .map { base := some l }) hrel hπ
            (by simp [HeapCell.rename, renameEntries])
            (fun π' l l' hl => by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])⟩
    · -- makeChan
      rename_i elem hasCap
      split at hplan
      · -- no cap: capacity 0
        cases renameList_nil_inv hvs
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
        obtain ⟨u, hck, rfl⟩ := hplan
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, _, [], (hirr _ hcopy).trans hplan0, rfl,
          wideRel_allocCell (c := .chanPayload #[] 0 false) (c' := .chanPayload #[] 0 false)
            (mk := fun l => .chan { base := some l }) hrel hπ
            (by simp [HeapCell.rename, renameList])
            (fun π' l l' hl => by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])⟩
      · -- explicit cap
        rename_i capV
        obtain ⟨capV', r1, rfl, hcv, hr1⟩ := renameList_cons_inv hvs
        cases renameList_nil_inv hr1
        simp only [pure_bind] at hplan
        simp only [bind_eq_ok, pure_eq_ok] at hplan
        obtain ⟨size, hsize, elemSize, hsz, hplan⟩ := hplan
        cases valueAsInt_rename hsize hcv
        split at hplan
        · simp [Bind.bind, Except.bind] at hplan
        · simp only [bind_eq_ok, Except.ok.injEq] at hplan
          obtain ⟨u, hck, rfl⟩ := hplan
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, _, [], (hirr _ hcopy).trans hplan0, rfl,
            wideRel_allocCell (c := .chanPayload #[] size.toNat false) (c' := .chanPayload #[] size.toNat false)
              (mk := fun l => .chan { base := some l }) hrel hπ
              (by simp [HeapCell.rename, renameList])
              (fun π' l l' hl => by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])⟩
      · simp [Bind.bind, Except.bind] at hplan
    · exact absurd rfl hcopy
    · simp only [throw, throwThe, MonadExceptOf.throw] at hplan
      cases hplan
    · simp only [throw, throwThe, MonadExceptOf.throw] at hplan
      cases hplan
    all_goals (simp only [stuck_def] at hplan; cases hplan)

/-- **The seven targeted wide operators commute with the renaming** (their one text, at any
target check): the plan succeeds on the renamed operands in the related store, its commit
returns the value renamed and leaves related stores, under `π` or `π` extended by the two next
addresses; the choice stream left and the pick records are the same on both sides. -/
theorem applyStmtOpValue_planWith_rename {π : Renaming} {s s' : Store}
    (hrel : Store.Rel π s s') (hπ : π.Injective) {check : Except Stop Unit} {ch : Choices}
    {op : StmtOp} {nt : Nat} {vs vs' : List GoValue}
    {c : Commit (GoValue × Store × Choices × List PickRecord × AccessTrace)} {v : GoValue}
    {s₁ : Store} {ch' : Choices} {ps : List PickRecord} {tr : AccessTrace}
    (hvs : renameList π vs = some vs')
    (hplan : applyStmtOpValue.planWith ctx check s ch op nt vs = .ok c)
    (h : c s = .ok (v, s₁, ch', ps, tr)) :
    ∃ c' v' s₁' tr', applyStmtOpValue.planWith ctx check s' ch op nt vs' = .ok c'
      ∧ c' s' = .ok (v', s₁', ch', ps, tr') ∧ WideRel π s s' v v' s₁ s₁' := by
  rw [applyStmtOpValue.planWith.eq_def] at hplan
  split at hplan
  · -- appendSlice
    rename_i elem
    split at hplan
    · rename_i sliceV elemsV
      obtain ⟨sliceV', r1, rfl, hslv, hr1⟩ := renameList_cons_inv hvs
      obtain ⟨elemsV', r2, rfl, helv, hr2⟩ := renameList_cons_inv hr1
      cases renameList_nil_inv hr2
      simp only [bind_eq_ok, pure_eq_ok] at hplan
      obtain ⟨slice, hslice, elems, helems, u1, hv1, u2, hv2, ⟨elemValues, trE⟩, hload, hplan⟩ :=
        hplan
      dsimp only at hplan

      obtain ⟨u, hck, hplan⟩ := hplan
      obtain ⟨slice', hslice', hsr⟩ := valueAsSlice_rename hslice hslv
      obtain ⟨elems', helems', her⟩ := valueAsSlice_rename helems helv
      obtain ⟨ev', trE', hev, hload'⟩ := Mem.loadSlice_rename hrel her hload
      have hsize : ev'.toArray.size = elemValues.size := by simpa using renameList_length hev
      have hlen : slice'.len = slice.len := hsr.2.2.1
      have hcap : slice'.cap = slice.cap := hsr.2.2.2
      split at hplan
      · -- in place
        rename_i hfit
        simp only [Except.ok.injEq] at hplan
        subst hplan
        obtain ⟨hc, rfl, rfl⟩ := Commit.valueWithStream_eq_ok.mp h
        simp only [bind_eq_ok, Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨⟨current, trW⟩, hwrite, rfl, rfl, rfl⟩ := hc
        obtain ⟨current', trW', hwrite', hrel'⟩ :=
          Mem.storeRun_rename hπ hrel hsr (start := slice.len) hev hwrite
        refine ⟨Commit.valueWithStream ch' [] fun s => do
            let (current, trW) ← Mem.storeRun ctx s slice' slice'.len ev'.toArray.toList
            return (.slice { slice' with len := slice'.len + ev'.toArray.size }, current,
              trE' ++ trW),
          .slice { slice' with len := slice'.len + ev'.toArray.size }, current', trE' ++ trW',
          ?_, ?_, ?_⟩
        · simp only [applyStmtOpValue.planWith, hslice', helems', validateSlice_renamed hsr,
            validateSlice_renamed her, hv1, hv2, hload', hck, hsize, hlen, hcap, bind,
            Except.bind, ite_eq_left hfit]
          rfl
        · refine Commit.valueWithStream_eq_ok.mpr ⟨?_, rfl, rfl⟩
          simp only [hlen, hwrite', bind, Except.bind]
          rfl
        · refine ⟨π, π.le_refl, hπ, ?_, hrel',
            .inl ⟨rfl, Mem.storeRun_size hwrite, Mem.storeRun_size hwrite'⟩⟩
          have hr := hsr.1
          simp [GoValue.rename, hr, hsize, hlen, hcap, hsr.2.1]
      · -- spill
        rename_i hfit
        simp only [bind_eq_ok] at hplan
        obtain ⟨elemSize, hsz, hplan⟩ := hplan
        split at hplan
        · simp [Bind.bind, Except.bind] at hplan
        rename_i hr16
        simp only [bind_eq_ok, Except.ok.injEq] at hplan
        obtain ⟨pointerful, hhp, ⟨oldValues, trO⟩, hold, uf, hfoot, backing, hbacking, hplan⟩ :=
          hplan
        dsimp only at hbacking hplan hfoot
        subst hplan
        obtain ⟨hc, rfl, rfl⟩ := Commit.valueWithStream_eq_ok.mp h
        simp only [bind_eq_ok, Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨⟨base, σa⟩, halloc, hc⟩ := hc
        dsimp only at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨ov', trO', hov, hold'⟩ := Mem.loadSlice_rename hrel hsr hold
        obtain ⟨backing', hb', hbuild'⟩ := buildAppendBackingValue_rename
          (oldValues' := ov'.toArray) (elemValues' := ev'.toArray)
          (by simpa [ArrRel] using hov) (by simpa [ArrRel] using hev) hbacking
        obtain ⟨l', s₁', halloc', hw⟩ := wideRel_alloc
          (mk := fun l => .slice { base := some l, offset := 0, len := (slice.len + elemValues.size), cap := (appendSpillCapAt elemSize pointerful slice.cap (slice.len + elemValues.size) (Choices.consumeAtE .appendSpill (appendSpillWidth slice.cap (slice.len + elemValues.size)) ch).1) })
          hrel hπ hb'
          (fun π' l l' hl => by simp [GoValue.rename, renameOptLoc, hl]) halloc
        refine ⟨Commit.valueWithStream (Choices.consumeAtE .appendSpill (appendSpillWidth slice.cap (slice.len + elemValues.size)) ch).2.1 (Choices.consumeAtE .appendSpill (appendSpillWidth slice.cap (slice.len + elemValues.size)) ch).2.2 fun s => do
            let (base, current) ← Store.alloc ctx s backing' (.array (appendSpillCapAt elemSize pointerful slice.cap (slice.len + elemValues.size) (Choices.consumeAtE .appendSpill (appendSpillWidth slice.cap (slice.len + elemValues.size)) ch).1) elem)
            return (.slice { base := some base, offset := 0, len := (slice.len + elemValues.size), cap := (appendSpillCapAt elemSize pointerful slice.cap (slice.len + elemValues.size) (Choices.consumeAtE .appendSpill (appendSpillWidth slice.cap (slice.len + elemValues.size)) ch).1) }, current, trE' ++ trO'),
          _, s₁', trE' ++ trO', ?_, ?_, hw⟩
        · simp only [applyStmtOpValue.planWith, hslice', helems', validateSlice_renamed hsr,
            validateSlice_renamed her, hv1, hv2, hload', hck, hsize, hlen, hcap, bind,
            Except.bind, ite_eq_right hfit, hsz, ite_eq_right hr16, hhp, hold', hfoot, hbuild']
          rfl
        · refine Commit.valueWithStream_eq_ok.mpr ⟨?_, rfl, rfl⟩
          simp only [halloc', bind, Except.bind]
          rfl
    · simp at hplan
  · -- the `[0, n)` draw: an integer bound, no memory touched
    have hplan0 := hplan
    split at hplan
    · rename_i n
      obtain ⟨bv', r1, rfl, hbv, hr1⟩ := renameList_cons_inv hvs
      cases renameList_nil_inv hr1
      simp only [GoValue.rename, Option.some.injEq] at hbv
      subst hbv
      simp only [bind_eq_ok] at hplan
      obtain ⟨u, hck, hplan⟩ := hplan
      split at hplan
      · simp at hplan
      · rename_i hlt
        simp only [pure_eq_ok, Except.ok.injEq] at hplan
        subst hplan
        obtain ⟨hc, rfl, rfl⟩ := Commit.valueWithStream_eq_ok.mp h
        simp only [Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨_, _, s', [], (by rw [applyStmtOpValue.planWith.eq_def]; exact hplan0), ?_,
          π, π.le_refl, hπ, rfl, hrel, .inl ⟨rfl, rfl, rfl⟩⟩
        exact Commit.valueWithStream_eq_ok.mpr ⟨rfl, rfl, rfl⟩
    · simp at hplan
  · -- the five stream-free operators
    simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq] at hplan
    obtain ⟨c₀, hcore, rfl⟩ := hplan
    obtain ⟨hc, rfl, rfl⟩ := Commit.valueWithStream_eq_ok.mp h
    obtain ⟨c₀', v', s₁', tr', hcore', hc', hw⟩ :=
      applyStmtOpValueCore_planWith_rename hrel hπ hvs hcore hc
    refine ⟨Commit.valueWithStream ch' [] c₀', v', s₁', tr', ?_,
      Commit.valueWithStream_eq_ok.mpr ⟨hc', rfl, rfl⟩, hw⟩
    rename_i hna hnr
    cases op with
    | appendSlice e => exact (hna e rfl).elim
    | randIntn => exact (hnr rfl).elim
    | _ => simp only [applyStmtOpValue.planWith, hcore', bind, Except.bind]; rfl

/-- **A wide operator's value form commutes with the renaming.** In related stores, on operands
renamed: when the value form answers on the left it answers on the right with the SAME residual
choice stream and the SAME pick records, the value renamed and the stores related under `π` or
under `π` extended by the two stores' next addresses (`WideRel`). -/
theorem applyStmtOpValue_rename {π : Renaming} {s s' : Store} (hrel : Store.Rel π s s')
    (hπ : π.Injective) {ch : Choices} {op : StmtOp} {nt : Nat} {vs vs' : List GoValue}
    {v : GoValue} {s₁ : Store} {ch' : Choices} {ps : List PickRecord} {tr : AccessTrace}
    (hvs : renameList π vs = some vs')
    (h : applyStmtOpValue ctx s ch op nt vs = .ok (v, s₁, ch', ps, tr)) :
    ∃ v' s₁' tr', applyStmtOpValue ctx s' ch op nt vs' = .ok (v', s₁', ch', ps, tr')
      ∧ WideRel π s s' v v' s₁ s₁' := by
  unfold applyStmtOpValue applyStmtOpValue.plan at h ⊢
  rw [bind_eq_ok] at h
  obtain ⟨c, hplan, hc⟩ := h
  obtain ⟨c', v', s₁', tr', hplan', hc', hw⟩ :=
    applyStmtOpValue_planWith_rename hrel hπ hvs hplan hc
  exact ⟨v', s₁', tr', bind_eq_ok.mpr ⟨c', hplan', hc'⟩, hw⟩

/-! ## The other direction

The statements above run from the left store to the right. A consumer whose runs are on the
right store (the compact one, with the left store the one with holes) uses them at the inverse
renaming. These two corollaries do that once, for an allocation and for the value forms, so the
pattern is shown to close: the inverse of the extended renaming is the extension of the inverse
(`Renaming.IsInv.extend`), with no search for a witness. -/

/-- `Store.alloc_rename`, right to left. -/
theorem Store.alloc_rename_inv {π ρ : Renaming} {s s' s₁' : Store} (h : Store.Rel π s s')
    (hinv : π.IsInv ρ) {v v' : GoValue} {ty : Ty} {l' : Loc}
    (hv : GoValue.rename ρ v' = some v) (ha : Store.alloc ctx s' v' ty = .ok (l', s₁')) :
    ∃ l s₁, Store.alloc ctx s v ty = .ok (l, s₁)
      ∧ (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩).IsInv (ρ.extend ⟨s'.heap.size⟩ ⟨s.heap.size⟩)
      ∧ Loc.rename (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) l = some l'
      ∧ Store.Rel (π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) s₁ s₁' := by
  have hrel' := h.inv hinv
  obtain ⟨l, s₁, ha', -, -, -, -, hloc, hrel₁⟩ :=
    Store.alloc_rename hrel' hinv.symm.injective hv ha
  have hext := hinv.extend h.fresh.1 hrel'.fresh.1
  exact ⟨l, s₁, ha', hext, Loc.rename_inv hext.symm hloc, hrel₁.inv hext.symm⟩

/-- **`applyStmtOpValue_rename`, right to left.** A value form that answers on the right store
answers on the left on the operands renamed back, with the same residual stream and picks; the
left value's image is the right value and the stores are related under `π₁`, whose inverse is
`ρ₁`: both unchanged when the heaps kept their sizes, both extended by the swapped pair of next
addresses when the heaps grew. -/
theorem applyStmtOpValue_rename_inv {π ρ : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (hinv : π.IsInv ρ) {ch : Choices} {op : StmtOp} {nt : Nat} {vs vs' : List GoValue}
    {v' : GoValue} {s₁' : Store} {ch' : Choices} {ps : List PickRecord} {tr' : AccessTrace}
    (hvs : renameList ρ vs' = some vs)
    (hr : applyStmtOpValue ctx s' ch op nt vs' = .ok (v', s₁', ch', ps, tr')) :
    ∃ (v : GoValue) (s₁ : Store) (tr : AccessTrace) (π₁ ρ₁ : Renaming),
      applyStmtOpValue ctx s ch op nt vs = .ok (v, s₁, ch', ps, tr)
      ∧ π.le π₁ ∧ π₁.IsInv ρ₁ ∧ GoValue.rename π₁ v = some v' ∧ Store.Rel π₁ s₁ s₁'
      ∧ ((π₁ = π ∧ ρ₁ = ρ ∧ s₁.heap.size = s.heap.size ∧ s₁'.heap.size = s'.heap.size)
        ∨ (π₁ = π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩
            ∧ ρ₁ = ρ.extend ⟨s'.heap.size⟩ ⟨s.heap.size⟩
            ∧ s₁.heap.size = s.heap.size + 1 ∧ s₁'.heap.size = s'.heap.size + 1)) := by
  have hrel' := h.inv hinv
  obtain ⟨v, s₁, tr, hrun, ρ', -, -, hval, hrel₁, hwhich⟩ :=
    applyStmtOpValue_rename hrel' hinv.symm.injective hvs hr
  rcases hwhich with ⟨rfl, hsz', hsz⟩ | ⟨rfl, hsz', hsz⟩
  · exact ⟨v, s₁, tr, π, ρ', hrun, π.le_refl, hinv, GoValue.rename_inv hinv.symm hval,
      hrel₁.inv hinv.symm, .inl ⟨rfl, rfl, hsz, hsz'⟩⟩
  · have hext := hinv.extend h.fresh.1 hrel'.fresh.1
    exact ⟨v, s₁, tr, _, _, hrun, Renaming.le_extend h.fresh.1, hext,
      GoValue.rename_inv hext.symm hval, hrel₁.inv hext.symm, .inr ⟨rfl, rfl, hsz, hsz'⟩⟩

end GoLean.GoCore.Machine
