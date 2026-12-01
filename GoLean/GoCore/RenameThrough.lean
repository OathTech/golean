import GoLean.GoCore.RenamePanic

/-!
# Renaming addresses: pointer equality and the write through an assignment target

[AGENT lane design/symbolic-memory-1128], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`).

* **Pointer equality.** Go's `==` on two pointers compares their canonical locations
  (`Loc.canon`). Under an INJECTIVE renaming two locations inside it are equal exactly when
  their images are (`Loc.canon_beq_rename`): this is the one place injectivity is what the
  program's control flow rests on.
* **`Mem.storeThrough`** — the strict store, and when it refuses, the store of the value
  retagged at the cell's declared struct type. The retag decision reads the cell's declared type
  and the value's tag, no address. The right side must take the same branch as the left, so the
  proof uses the success statement in BOTH directions (the inverse renaming exists because the
  renaming is injective and bounded by the left heap, `Store.Rel.invBelow_isInv`).
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## Canonical locations and pointer equality -/

theorem Loc.canon_rename {π : Renaming} :
    ∀ {l l' : Loc}, Loc.rename π l = some l' → Loc.rename π l.canon = some l'.canon
  | .base a, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Loc.canon, Loc.rename, ha, Option.map_some]
  | .field b t f, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    simp only [Loc.canon, Loc.rename, Loc.canon_rename hb, Option.map_some]
  | .index b i, l', h => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    simp only [Loc.canon, Loc.rename, Loc.canon_rename hb, Option.map_some]

/-- **Pointer equality is kept by an injective renaming**: the canonical locations of two
renamed locations are equal exactly when those of the originals are. -/
theorem Loc.canon_beq_rename {π : Renaming} (hπ : π.Injective) {l₁ l₂ l₁' l₂' : Loc}
    (h₁ : Loc.rename π l₁ = some l₁') (h₂ : Loc.rename π l₂ = some l₂') :
    (l₁'.canon == l₂'.canon) = (l₁.canon == l₂.canon) := by
  have c₁ := Loc.canon_rename h₁
  have c₂ := Loc.canon_rename h₂
  by_cases heq : l₁.canon = l₂.canon
  · rw [heq] at c₁
    have : l₁'.canon = l₂'.canon := Option.some.inj (c₁.symm.trans c₂)
    simp [heq, this]
  · have hne : l₁'.canon ≠ l₂'.canon := fun e =>
      heq (Loc.rename_injective hπ c₁ (e ▸ c₂))
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]

/-! ## The declared type of a leaf, and the retag -/

/-- The declared type of the leaf a location names is the same on both sides. -/
theorem cellLeafTy_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') : cellLeafTy ctx s' l' = cellLeafTy ctx s l := by
  obtain ⟨hroot, hpath⟩ := Loc.rootPath_rename hl
  obtain ⟨c, c', hc, hc', hcc⟩ := h _ _ hroot
  unfold cellLeafTy
  obtain ⟨i, hi⟩ : ∃ i, (Loc.rootPath l).1 = ⟨i⟩ := ⟨_, rfl⟩
  obtain ⟨i', hi'⟩ : ∃ i', (Loc.rootPath l').1 = ⟨i'⟩ := ⟨_, rfl⟩
  rw [hi] at hc
  rw [hi'] at hc'
  simp only [hi, hi', Heap.lookup, hc, hc', hpath]
  cases c with
  | value ty v =>
    obtain ⟨v', -, rfl⟩ := HeapCell.rename_value hcc
    rfl
  | mapPayload es n =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hcc
    obtain ⟨es', -, rfl⟩ := hcc
    rfl
  | chanPayload b cap cl =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hcc
    obtain ⟨vs', -, rfl⟩ := hcc
    rfl
  | dead => simp [HeapCell.rename] at hcc

/-- The retag decision and its result commute with the renaming. -/
theorem cellRetag?_rename_of_leafTy {π : Renaming} {s s' : Store} {l l' : Loc}
    (hty : cellLeafTy ctx s' l' = cellLeafTy ctx s l) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    OptRel π (cellRetag? ctx s l v) (cellRetag? ctx s' l' v') := by
  unfold cellRetag?
  rw [hty]
  cases v with
  | struct actual fields =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs', hfs, rfl⟩ := hv
    cases hty : cellLeafTy ctx s l with
    | none => exact trivial
    | some ty =>
      simp only
      split
      · split
        · show GoValue.rename π (.struct _ fields) = some (.struct _ fs'.toArray)
          simp only [GoValue.rename, hfs, Option.map_some]
        · exact trivial
      · exact trivial
  | _ =>
    cases v' <;> first
      | exact trivial
      | (simp [GoValue.rename] at hv; done)
      | (simp only [GoValue.rename, Option.map_eq_some_iff] at hv
         obtain ⟨_, -, hx⟩ := hv
         cases hx)

theorem cellRetag?_rename {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    OptRel π (cellRetag? ctx s l v) (cellRetag? ctx s' l' v') :=
  cellRetag?_rename_of_leafTy (cellLeafTy_rename h hl) hv

/-! ## The write through an assignment target -/

/-- **`Mem.storeThrough` commutes with the renaming**: the right side takes the same branch —
the strict store, or the store of the retagged value — and the stores stay related under the
same renaming. -/
theorem Mem.storeThrough_rename {π : Renaming} {s s' s₁ : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {l l' : Loc} {v v' : GoValue} {tr : AccessTrace}
    (hl : Loc.rename π l = some l') (hv : GoValue.rename π v = some v')
    (hs : Mem.storeThrough ctx s l v = .ok (s₁, tr)) :
    ∃ s₁' tr', Mem.storeThrough ctx s' l' v' = .ok (s₁', tr') ∧ Store.Rel π s₁ s₁' := by
  unfold Mem.storeThrough at hs ⊢
  cases h1 : Mem.store ctx s l v with
  | ok r =>
    obtain ⟨s₂, t⟩ := r
    rw [h1] at hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨s₁', h1', hrel, -⟩ := Mem.store_rename h hπ hl hv h1
    exact ⟨s₁', _, by rw [h1'], hrel⟩
  | error e =>
    rw [h1] at hs
    simp only at hs
    -- the strict store refuses on the right too: were it to succeed, the left would
    have hinv := h.invBelow_isInv hπ
    cases h1' : Mem.store ctx s' l' v' with
    | ok r' =>
      obtain ⟨s₂', t'⟩ := r'
      obtain ⟨s₂, hback, -, -⟩ := Mem.store_rename (h.inv hinv) hinv.symm.injective
        (Loc.rename_inv hinv hl) (GoValue.rename_inv hinv hv) h1'
      rw [h1] at hback
      cases hback
    | error e' =>
      simp only
      have hrt := cellRetag?_rename (ctx := ctx) h hl hv
      cases hw : cellRetag? ctx s l v with
      | none => rw [hw] at hs; cases hs
      | some w =>
        rw [hw] at hs hrt
        cases hw' : cellRetag? ctx s' l' v' with
        | none => rw [hw'] at hrt; exact hrt.elim
        | some w' =>
          rw [hw'] at hrt
          obtain ⟨s₁', h2', hrel, -⟩ := Mem.store_rename h hπ hl hrt hs
          exact ⟨s₁', _, h2', hrel⟩

end GoLean.GoCore.Machine
