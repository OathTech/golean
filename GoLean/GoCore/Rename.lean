import GoLean.GoCore.Store
import GoLean.GoCore.StateWf

/-!
# Renaming addresses: the definitions of «memory is symbolic»

[AGENT lane design/symbolic-memory-1128], 2026-11-28, on the [USER]'s direction and the six
decisions of `docs/2026-11-28_symbolic-memory-design.md` §4 (agreed the same day). The customer
is raft-proofs, whose next lifting layer removes the dead-cell holes of a store: the two stores
then differ in size, and the live cells of one sit at other numbers in the other.

This module is DEFINITIONS and their structural laws. Nothing here is run by the machine and
nothing here states a fact about an operator yet; those are the next increments (the note's §5).

* `Renaming` — a partial map on addresses. `Renaming.Injective` is what makes it commute with
  address equality. It is not required to be total, a shift, or order-preserving.
* `Loc.rename`, `GoValue.rename`, `HeapCell.rename` — the action. A location keeps its path and
  has its root address renamed. The action is PARTIAL: it answers `none` when an address that
  occurs is outside the renaming. So «closed under the renaming» (the note's premise, in the
  place of `NoDead` and of the bound `locSup ≤ nextAddr`) is «the action answers», and «`v'` is
  `v` renamed» is `v.rename π = some v'`.
* `Renaming.le` — extension. Every action is monotone in it (`…rename_mono`): what was related
  stays related when an allocation extends the renaming.
* `Store.Rel` — two stores related under a renaming: each address in the renaming holds a live
  cell on the left whose image is the cell at the image address on the right. Cells outside the
  renaming, on either side, are unconstrained; a dead cell is never inside it.
* `Renaming.extend` and `Store.Rel.allocCell` — allocation: the fresh address on the left is
  related to the fresh address on the right (each store's own size, in general two different
  numbers), and the stores stay related under the extended renaming.

Not here, by the decisions: the program is not renamed (a global's address is in the program
text, so a renaming used with a step is the identity on globals — a premise of those statements,
not of these definitions), and the race detector's state is not related (its shadow is sorted by
address).
-/

namespace GoLean.GoCore.Machine

open GoLean

/-- A partial map on addresses. -/
abbrev Renaming := Addr → Option Addr

namespace Renaming

/-- Distinct renamed addresses stay distinct: what address equality needs to commute. -/
def Injective (π : Renaming) : Prop :=
  ∀ a b c, π a = some c → π b = some c → a = b

/-- `π'` extends `π`. -/
def le (π π' : Renaming) : Prop := ∀ a a', π a = some a' → π' a = some a'

theorem le_refl (π : Renaming) : π.le π := fun _ _ h => h

theorem le_trans {π₁ π₂ π₃ : Renaming} (h₁ : π₁.le π₂) (h₂ : π₂.le π₃) : π₁.le π₃ :=
  fun a a' h => h₂ a a' (h₁ a a' h)

/-- `π` with one more pair. -/
def extend (π : Renaming) (a a' : Addr) : Renaming :=
  fun x => if x = a then some a' else π x

theorem extend_self (π : Renaming) (a a' : Addr) : π.extend a a' a = some a' := by
  simp [extend]

theorem le_extend {π : Renaming} {a a' : Addr} (h : π a = none) : π.le (π.extend a a') := by
  intro x x' hx
  unfold extend
  split
  · rename_i hxa
    subst hxa
    rw [h] at hx
    cases hx
  · exact hx

/-- Extending an injective renaming by a pair whose image is new keeps it injective. -/
theorem Injective.extend {π : Renaming} (hπ : π.Injective) {a a' : Addr}
    (hnew : ∀ x, π x ≠ some a') : (π.extend a a').Injective := by
  intro x y c hx hy
  unfold Renaming.extend at hx hy
  split at hx <;> split at hy
  · rename_i h1 h2; rw [h1, h2]
  · cases hx; exact absurd hy (hnew y)
  · cases hy; exact absurd hx (hnew x)
  · exact hπ x y c hx hy

end Renaming

/-- A location renamed: the root address through the renaming, the path kept. -/
def Loc.rename (π : Renaming) : Loc → Option Loc
  | .base a => (π a).map .base
  | .field b t f => (Loc.rename π b).map fun b' => .field b' t f
  | .index b i => (Loc.rename π b).map fun b' => .index b' i

theorem Loc.rename_mono {π π' : Renaming} (h : π.le π') :
    ∀ {l l' : Loc}, Loc.rename π l = some l' → Loc.rename π' l = some l'
  | .base a, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨a', ha, rfl⟩ := hl
    exact ⟨a', h a a' ha, rfl⟩
  | .field b t f, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨b', hb, rfl⟩ := hl
    exact ⟨b', Loc.rename_mono h hb, rfl⟩
  | .index b i, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨b', hb, rfl⟩ := hl
    exact ⟨b', Loc.rename_mono h hb, rfl⟩

/-- An injective renaming is injective on locations: renamed locations are equal only when the
locations were. -/
theorem Loc.rename_injective {π : Renaming} (hπ : π.Injective) :
    ∀ {l₁ l₂ l' : Loc}, Loc.rename π l₁ = some l' → Loc.rename π l₂ = some l' → l₁ = l₂
  | .base a, l₂, l', h₁, h₂ => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h₁
    obtain ⟨a', ha, rfl⟩ := h₁
    cases l₂ with
    | base b =>
      simp only [Loc.rename, Option.map_eq_some_iff, Loc.base.injEq] at h₂
      obtain ⟨b', hb, rfl⟩ := h₂
      rw [hπ a b b' ha hb]
    | field b t f => simp [Loc.rename] at h₂
    | index b i => simp [Loc.rename] at h₂
  | .field b t f, l₂, l', h₁, h₂ => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h₁
    obtain ⟨b', hb, rfl⟩ := h₁
    cases l₂ with
    | base a => simp [Loc.rename] at h₂
    | field c t₂ f₂ =>
      simp only [Loc.rename, Option.map_eq_some_iff, Loc.field.injEq] at h₂
      obtain ⟨c', hc, rfl, rfl, rfl⟩ := h₂
      rw [Loc.rename_injective hπ hb hc]
    | index c i => simp [Loc.rename] at h₂
  | .index b i, l₂, l', h₁, h₂ => by
    simp only [Loc.rename, Option.map_eq_some_iff] at h₁
    obtain ⟨b', hb, rfl⟩ := h₁
    cases l₂ with
    | base a => simp [Loc.rename] at h₂
    | field c t f => simp [Loc.rename] at h₂
    | index c j =>
      simp only [Loc.rename, Option.map_eq_some_iff, Loc.index.injEq] at h₂
      obtain ⟨c', hc, rfl, rfl⟩ := h₂
      rw [Loc.rename_injective hπ hb hc]

/-- An optional base location renamed (a nil slice, map or channel has none). -/
def renameOptLoc (π : Renaming) : Option Loc → Option (Option Loc)
  | none => some none
  | some l => (Loc.rename π l).map some

theorem renameOptLoc_mono {π π' : Renaming} (h : π.le π') {o o' : Option Loc}
    (ho : renameOptLoc π o = some o') : renameOptLoc π' o = some o' := by
  cases o with
  | none => exact ho
  | some l =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at ho ⊢
    obtain ⟨l', hl, rfl⟩ := ho
    exact ⟨l', Loc.rename_mono h hl, rfl⟩

mutual

/-- A value renamed: every location in it through the renaming, everything else kept. `none`
when a location's root is outside the renaming. Types, integers, floats, strings, sync state and
function identities hold no address. -/
def GoValue.rename (π : Renaming) : GoValue → Option GoValue
  | .unit => some .unit
  | .bool b => some (.bool b)
  | .int v k => some (.int v k)
  | .float b k => some (.float b k)
  | .string s => some (.string s)
  | .nil => some .nil
  | .syncData p => some (.syncData p)
  | .addr l => (Loc.rename π l).map .addr
  | .interface d v => (GoValue.rename π v).map (.interface d)
  | .struct t fields => (renameFields π fields.toList).map fun fs => .struct t fs.toArray
  | .array values => (renameList π values.toList).map fun vs => .array vs.toArray
  | .slice s => (renameOptLoc π s.base).map fun b => .slice { s with base := b }
  | .map m => (renameOptLoc π m.base).map fun b => .map { base := b }
  | .chan c => (renameOptLoc π c.base).map fun b => .chan { base := b }
  | .funcVal fid captured => (renameList π captured).map (.funcVal fid)

/-- A list of values renamed, all or none. -/
def renameList (π : Renaming) : List GoValue → Option (List GoValue)
  | [] => some []
  | v :: vs =>
      match GoValue.rename π v, renameList π vs with
      | some v', some vs' => some (v' :: vs')
      | _, _ => none

/-- A struct's fields renamed, the names kept. -/
def renameFields (π : Renaming) : List (String × GoValue) → Option (List (String × GoValue))
  | [] => some []
  | (n, v) :: fs =>
      match GoValue.rename π v, renameFields π fs with
      | some v', some fs' => some ((n, v') :: fs')
      | _, _ => none

end

/-- A map payload's entries renamed: the entry stamps are insertion counters, not addresses, and
are kept. -/
def renameEntries (π : Renaming) :
    List (Nat × GoValue × GoValue) → Option (List (Nat × GoValue × GoValue))
  | [] => some []
  | (i, k, v) :: es =>
      match GoValue.rename π k, GoValue.rename π v, renameEntries π es with
      | some k', some v', some es' => some ((i, k', v') :: es')
      | _, _, _ => none

mutual

theorem GoValue.rename_mono {π π' : Renaming} (h : π.le π') :
    ∀ {v v' : GoValue}, GoValue.rename π v = some v' → GoValue.rename π' v = some v'
  | .unit, _, hv | .bool _, _, hv | .int _ _, _, hv | .float _ _, _, hv | .string _, _, hv
  | .nil, _, hv | .syncData _, _, hv => by
    simpa only [GoValue.rename] using hv
  | .addr l, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨l', hl, rfl⟩ := hv
    exact ⟨l', Loc.rename_mono h hl, rfl⟩
  | .interface d v, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, GoValue.rename_mono h hw, rfl⟩
  | .struct t fields, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨fs, hfs, rfl⟩ := hv
    exact ⟨fs, renameFields_mono h hfs, rfl⟩
  | .array values, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨vs, hvs, rfl⟩ := hv
    exact ⟨vs, renameList_mono h hvs, rfl⟩
  | .slice s, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨b, renameOptLoc_mono h hb, rfl⟩
  | .map m, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨b, renameOptLoc_mono h hb, rfl⟩
  | .chan c, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨b, renameOptLoc_mono h hb, rfl⟩
  | .funcVal fid captured, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨vs, hvs, rfl⟩ := hv
    exact ⟨vs, renameList_mono h hvs, rfl⟩

theorem renameList_mono {π π' : Renaming} (h : π.le π') :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' → renameList π' vs = some vs'
  | [], _, hv => by simpa only [renameList] using hv
  | v :: vs, vs', hv => by
    simp only [renameList] at hv ⊢
    cases hv1 : GoValue.rename π v with
    | none => rw [hv1] at hv; cases hv
    | some w =>
      cases hv2 : renameList π vs with
      | none => rw [hv1, hv2] at hv; cases hv
      | some ws =>
        rw [hv1, hv2] at hv
        rw [GoValue.rename_mono h hv1, renameList_mono h hv2]
        exact hv

theorem renameFields_mono {π π' : Renaming} (h : π.le π') :
    ∀ {fs fs' : List (String × GoValue)},
      renameFields π fs = some fs' → renameFields π' fs = some fs'
  | [], _, hv => by simpa only [renameFields] using hv
  | (n, v) :: fs, fs', hv => by
    simp only [renameFields] at hv ⊢
    cases hv1 : GoValue.rename π v with
    | none => rw [hv1] at hv; cases hv
    | some w =>
      cases hv2 : renameFields π fs with
      | none => rw [hv1, hv2] at hv; cases hv
      | some ws =>
        rw [hv1, hv2] at hv
        rw [GoValue.rename_mono h hv1, renameFields_mono h hv2]
        exact hv

end

theorem renameEntries_mono {π π' : Renaming} (h : π.le π') :
    ∀ {es es' : List (Nat × GoValue × GoValue)},
      renameEntries π es = some es' → renameEntries π' es = some es'
  | [], _, hv => by simpa only [renameEntries] using hv
  | (i, k, v) :: es, es', hv => by
    simp only [renameEntries] at hv ⊢
    cases hk : GoValue.rename π k with
    | none => rw [hk] at hv; cases hv
    | some k' =>
      cases hv1 : GoValue.rename π v with
      | none => rw [hk, hv1] at hv; cases hv
      | some w =>
        cases hv2 : renameEntries π es with
        | none => rw [hk, hv1, hv2] at hv; cases hv
        | some ws =>
          rw [hk, hv1, hv2] at hv
          rw [GoValue.rename_mono h hk, GoValue.rename_mono h hv1, renameEntries_mono h hv2]
          exact hv

/-- A LIVE heap cell renamed; a dead cell has no image (it is never inside a renaming). -/
def HeapCell.rename (π : Renaming) : HeapCell → Option HeapCell
  | .value ty v => (GoValue.rename π v).map (.value ty)
  | .mapPayload entries nextId =>
      (renameEntries π entries.toList).map fun es => .mapPayload es.toArray nextId
  | .chanPayload buf capacity closed =>
      (renameList π buf.toList).map fun vs => .chanPayload vs.toArray capacity closed
  | .dead => none

theorem HeapCell.rename_mono {π π' : Renaming} (h : π.le π') {c c' : HeapCell}
    (hc : HeapCell.rename π c = some c') : HeapCell.rename π' c = some c' := by
  cases c with
  | value ty v =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc ⊢
    obtain ⟨w, hw, rfl⟩ := hc
    exact ⟨w, GoValue.rename_mono h hw, rfl⟩
  | mapPayload entries nextId =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc ⊢
    obtain ⟨es, hes, rfl⟩ := hc
    exact ⟨es, renameEntries_mono h hes, rfl⟩
  | chanPayload buf capacity closed =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc ⊢
    obtain ⟨vs, hvs, rfl⟩ := hc
    exact ⟨vs, renameList_mono h hvs, rfl⟩
  | dead => simp [HeapCell.rename] at hc

/-- A renamed cell is not dead, and neither was the cell it came from. -/
theorem HeapCell.rename_live {π : Renaming} {c c' : HeapCell}
    (hc : HeapCell.rename π c = some c') : c ≠ .dead ∧ c' ≠ .dead := by
  cases c with
  | dead => simp [HeapCell.rename] at hc
  | value ty v =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨w, -, rfl⟩ := hc
    exact ⟨by simp, by simp⟩
  | mapPayload entries nextId =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨es, -, rfl⟩ := hc
    exact ⟨by simp, by simp⟩
  | chanPayload buf capacity closed =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨vs, -, rfl⟩ := hc
    exact ⟨by simp, by simp⟩

/-- **Two stores related under a renaming.** Every address in the renaming holds a cell on the
left whose image under the renaming is the cell at the image address on the right. Both cells
are live (`HeapCell.rename_live`), and every address occurring in the left cell is itself in the
renaming (the image exists): the related part of the store is CLOSED. Cells outside the
renaming, on either side, are not constrained, and the two heaps may differ in size. -/
def Store.Rel (π : Renaming) (s s' : Store) : Prop :=
  ∀ a a', π a = some a' →
    ∃ c c', s.heap[a.id]? = some c ∧ s'.heap[a'.id]? = some c' ∧ HeapCell.rename π c = some c'

/-- Every address in the renaming is below the left heap's size, and its image below the
right's: the renaming never mentions an address either allocator has yet to hand out. -/
theorem Store.Rel.bounds {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {a a' : Addr}
    (ha : π a = some a') : a.id < s.heap.size ∧ a'.id < s'.heap.size := by
  obtain ⟨c, c', hc, hc', -⟩ := h a a' ha
  exact ⟨(Array.getElem?_eq_some_iff.mp hc).1, (Array.getElem?_eq_some_iff.mp hc').1⟩

/-- The left store's next address is outside the renaming, and the right store's next address
is no address's image. -/
theorem Store.Rel.fresh {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    π ⟨s.heap.size⟩ = none ∧ ∀ x, π x ≠ some ⟨s'.heap.size⟩ := by
  constructor
  · cases hx : π ⟨s.heap.size⟩ with
    | none => rfl
    | some a' => exact absurd (h.bounds hx).1 (Nat.lt_irrefl _)
  · intro x hx
    exact absurd (h.bounds hx).2 (Nat.lt_irrefl _)

/-- **Allocation extends the renaming.** Allocating a cell on the left and its image on the
right relates the two FRESH addresses — each its own store's size, two different numbers in
general — and the stores stay related under the extended renaming, which is still injective. -/
theorem Store.Rel.allocCell {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) {c c' : HeapCell} (hc : HeapCell.rename π c = some c') :
    let π' := π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩
    π.le π' ∧ π'.Injective
      ∧ Loc.rename π' (s.allocCell c).1 = some (s'.allocCell c').1
      ∧ Store.Rel π' (s.allocCell c).2 (s'.allocCell c').2 := by
  intro π'
  obtain ⟨hfresh, hnew⟩ := h.fresh
  have hle : π.le π' := Renaming.le_extend hfresh
  refine ⟨hle, hπ.extend hnew, ?_, ?_⟩
  · show ((π.extend ⟨s.heap.size⟩ ⟨s'.heap.size⟩) ⟨s.heap.size⟩).map Loc.base
      = some (Loc.base ⟨s'.heap.size⟩)
    rw [Renaming.extend_self]
    rfl
  · intro a a' ha
    show ∃ d d', (s.heap.push c)[a.id]? = some d ∧ (s'.heap.push c')[a'.id]? = some d'
      ∧ HeapCell.rename π' d = some d'
    by_cases hfr : a = ⟨s.heap.size⟩
    · subst hfr
      have : a' = ⟨s'.heap.size⟩ := by
        have := Renaming.extend_self π ⟨s.heap.size⟩ ⟨s'.heap.size⟩
        exact (Option.some.inj (ha.symm.trans this))
      subst this
      exact ⟨c, c', by simp, by simp, HeapCell.rename_mono hle hc⟩
    · have ha0 : π a = some a' := by
        have : π' a = π a := by simp [π', Renaming.extend, hfr]
        rw [← this]; exact ha
      obtain ⟨d, d', hd, hd', hdd⟩ := h a a' ha0
      have hb := h.bounds ha0
      refine ⟨d, d', ?_, ?_, HeapCell.rename_mono hle hdd⟩
      · rw [Array.getElem?_push_lt hb.1]; exact hd ▸ (Array.getElem?_eq_getElem hb.1).symm
      · rw [Array.getElem?_push_lt hb.2]; exact hd' ▸ (Array.getElem?_eq_getElem hb.2).symm

/-! ## Inversion

A statement proved from the store with holes to the compact one is used by the customer in the
other direction. So the converse is ONE application: an injective renaming has an inverse, and
everything above is carried across it. The inverse is stated as a relation between two
renamings (`Renaming.IsInv`), with a computable witness for a renaming whose domain lies below
a bound (`Renaming.invBelow`; under `Store.Rel` the bound is the left heap's size). -/

/-- `ρ` is the inverse of `π`: it maps exactly the images of `π` back. -/
def Renaming.IsInv (π ρ : Renaming) : Prop := ∀ a a', π a = some a' ↔ ρ a' = some a

theorem Renaming.IsInv.symm {π ρ : Renaming} (h : π.IsInv ρ) : ρ.IsInv π :=
  fun a' a => (h a a').symm

/-- A renaming with an inverse is injective, and so is the inverse. -/
theorem Renaming.IsInv.injective {π ρ : Renaming} (h : π.IsInv ρ) : π.Injective := by
  intro a b c ha hb
  have h1 := (h a c).mp ha
  have h2 := (h b c).mp hb
  exact Option.some.inj (h1.symm.trans h2)

/-- Extending both sides by the swapped pair keeps the inverse, when the pair is new on both
sides. -/
theorem Renaming.IsInv.extend {π ρ : Renaming} (h : π.IsInv ρ) {a a' : Addr}
    (hdom : π a = none) (himg : ρ a' = none) : (π.extend a a').IsInv (ρ.extend a' a) := by
  intro x x'
  unfold Renaming.extend
  by_cases hx : x = a <;> by_cases hx' : x' = a'
  · subst hx; subst hx'; simp
  · subst hx
    simp only [ite_true, ite_eq_right hx', Option.some.injEq]
    constructor
    · intro e; exact absurd e.symm hx'
    · intro e; rw [(h x x').mpr e] at hdom; cases hdom
  · subst hx'
    simp only [ite_eq_right hx, ite_true, Option.some.injEq]
    constructor
    · intro e; rw [(h x x').mp e] at himg; cases himg
    · intro e; exact absurd e.symm hx
  · simp only [ite_eq_right hx, ite_eq_right hx']
    exact h x x'

/-- The inverse of a renaming whose domain lies below `n`, by search: computable. -/
def Renaming.invBelow (π : Renaming) (n : Nat) : Renaming := fun a' =>
  ((List.range n).find? fun i => π ⟨i⟩ == some a').map Addr.mk

theorem Renaming.invBelow_isInv {π : Renaming} (hπ : π.Injective) {n : Nat}
    (hb : ∀ a a', π a = some a' → a.id < n) : π.IsInv (π.invBelow n) := by
  intro a a'
  unfold Renaming.invBelow
  constructor
  · intro ha
    cases hf : (List.range n).find? fun i => π ⟨i⟩ == some a' with
    | none =>
      have := List.find?_eq_none.mp hf a.id (List.mem_range.mpr (hb a a' ha))
      simp [ha] at this
    | some i =>
      have hi := List.find?_some hf
      simp only [beq_iff_eq] at hi
      have := hπ ⟨i⟩ a a' hi ha
      simp [this]
  · intro h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨i, hf, rfl⟩ := h
    have hi := List.find?_some hf
    simpa only [beq_iff_eq] using hi

theorem Loc.rename_inv {π ρ : Renaming} (h : π.IsInv ρ) :
    ∀ {l l' : Loc}, Loc.rename π l = some l' → Loc.rename ρ l' = some l
  | .base a, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    simp only [Loc.rename, (h a a').mp ha, Option.map_some]
  | .field b t f, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [Loc.rename, Loc.rename_inv h hb, Option.map_some]
  | .index b i, l', hl => by
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨b', hb, rfl⟩ := hl
    simp only [Loc.rename, Loc.rename_inv h hb, Option.map_some]

theorem renameOptLoc_inv {π ρ : Renaming} (h : π.IsInv ρ) {o o' : Option Loc}
    (ho : renameOptLoc π o = some o') : renameOptLoc ρ o' = some o := by
  cases o with
  | none => cases ho; rfl
  | some l =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at ho
    obtain ⟨l', hl, rfl⟩ := ho
    simp only [renameOptLoc, Loc.rename_inv h hl, Option.map_some]

mutual

theorem GoValue.rename_inv {π ρ : Renaming} (h : π.IsInv ρ) :
    ∀ {v v' : GoValue}, GoValue.rename π v = some v' → GoValue.rename ρ v' = some v
  | .unit, _, hv | .bool _, _, hv | .int _ _, _, hv | .float _ _, _, hv | .string _, _, hv
  | .nil, _, hv | .syncData _, _, hv => by
    simp only [GoValue.rename, Option.some.injEq] at hv
    subst hv
    simp only [GoValue.rename]
  | .addr l, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨l', hl, rfl⟩ := hv
    simp only [GoValue.rename, Loc.rename_inv h hl, Option.map_some]
  | .interface d v, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simp only [GoValue.rename, GoValue.rename_inv h hw, Option.map_some]
  | .struct t fields, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs, hfs, rfl⟩ := hv
    simp only [GoValue.rename, renameFields_inv h hfs, Option.map_some,
      Array.toArray_toList]
  | .array values, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [GoValue.rename, renameList_inv h hvs, Option.map_some,
      Array.toArray_toList]
  | .slice s, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    simp only [GoValue.rename, renameOptLoc_inv h hb, Option.map_some]
  | .map m, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    simp only [GoValue.rename, renameOptLoc_inv h hb, Option.map_some]
  | .chan c, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    simp only [GoValue.rename, renameOptLoc_inv h hb, Option.map_some]
  | .funcVal fid captured, v', hv => by
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [GoValue.rename, renameList_inv h hvs, Option.map_some]

theorem renameList_inv {π ρ : Renaming} (h : π.IsInv ρ) :
    ∀ {vs vs' : List GoValue}, renameList π vs = some vs' → renameList ρ vs' = some vs
  | [], _, hv => by
    simp only [renameList, Option.some.injEq] at hv
    subst hv; rfl
  | v :: vs, vs', hv => by
    simp only [renameList] at hv
    cases hv1 : GoValue.rename π v with
    | none => rw [hv1] at hv; cases hv
    | some w =>
      cases hv2 : renameList π vs with
      | none => rw [hv1, hv2] at hv; cases hv
      | some ws =>
        rw [hv1, hv2] at hv
        cases hv
        simp only [renameList, GoValue.rename_inv h hv1, renameList_inv h hv2]

theorem renameFields_inv {π ρ : Renaming} (h : π.IsInv ρ) :
    ∀ {fs fs' : List (String × GoValue)},
      renameFields π fs = some fs' → renameFields ρ fs' = some fs
  | [], _, hv => by
    simp only [renameFields, Option.some.injEq] at hv
    subst hv; rfl
  | (n, v) :: fs, fs', hv => by
    simp only [renameFields] at hv
    cases hv1 : GoValue.rename π v with
    | none => rw [hv1] at hv; cases hv
    | some w =>
      cases hv2 : renameFields π fs with
      | none => rw [hv1, hv2] at hv; cases hv
      | some ws =>
        rw [hv1, hv2] at hv
        cases hv
        simp only [renameFields, GoValue.rename_inv h hv1, renameFields_inv h hv2]

end

theorem renameEntries_inv {π ρ : Renaming} (h : π.IsInv ρ) :
    ∀ {es es' : List (Nat × GoValue × GoValue)},
      renameEntries π es = some es' → renameEntries ρ es' = some es
  | [], _, hv => by
    simp only [renameEntries, Option.some.injEq] at hv
    subst hv; rfl
  | (i, k, v) :: es, es', hv => by
    simp only [renameEntries] at hv
    cases hk : GoValue.rename π k with
    | none => rw [hk] at hv; cases hv
    | some k' =>
      cases hv1 : GoValue.rename π v with
      | none => rw [hk, hv1] at hv; cases hv
      | some w =>
        cases hv2 : renameEntries π es with
        | none => rw [hk, hv1, hv2] at hv; cases hv
        | some ws =>
          rw [hk, hv1, hv2] at hv
          cases hv
          simp only [renameEntries, GoValue.rename_inv h hk, GoValue.rename_inv h hv1,
            renameEntries_inv h hv2]

/-- A live cell's image renames back to it under the inverse (a dead cell has no image, so
none is produced on either side). -/
theorem HeapCell.rename_inv {π ρ : Renaming} (h : π.IsInv ρ) {c c' : HeapCell}
    (hc : HeapCell.rename π c = some c') : HeapCell.rename ρ c' = some c := by
  cases c with
  | value ty v =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    simp only [HeapCell.rename, GoValue.rename_inv h hw, Option.map_some]
  | mapPayload entries nextId =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨es, hes, rfl⟩ := hc
    simp only [HeapCell.rename, renameEntries_inv h hes, Option.map_some,
      Array.toArray_toList]
  | chanPayload buf capacity closed =>
    simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
    obtain ⟨vs, hvs, rfl⟩ := hc
    simp only [HeapCell.rename, renameList_inv h hvs, Option.map_some,
      Array.toArray_toList]
  | dead => simp [HeapCell.rename] at hc

/-- **The store relation, inverted**: related stores are related the other way round under the
inverse renaming. -/
theorem Store.Rel.inv {π ρ : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (hinv : π.IsInv ρ) : Store.Rel ρ s' s := by
  intro a' a ha
  obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ((hinv a a').mpr ha)
  exact ⟨c', c, hc', hc, HeapCell.rename_inv hinv hcc⟩

/-- Under `Store.Rel` the computable inverse over the left heap's size is the inverse. -/
theorem Store.Rel.invBelow_isInv {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (hπ : π.Injective) : π.IsInv (π.invBelow s.heap.size) :=
  Renaming.invBelow_isInv hπ fun _ _ ha => (h.bounds ha).1

/-- A value cell's declared type is kept by the renaming. -/
theorem HeapCell.rename_value {π : Renaming} {ty : Ty} {v : GoValue} {c' : HeapCell}
    (hc : HeapCell.rename π (.value ty v) = some c') :
    ∃ v', GoValue.rename π v = some v' ∧ c' = .value ty v' := by
  simp only [HeapCell.rename, Option.map_eq_some_iff] at hc
  obtain ⟨w, hw, rfl⟩ := hc
  exact ⟨w, hw, rfl⟩

end GoLean.GoCore.Machine
