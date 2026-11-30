import GoLean.GoCore.RenameStrict

/-!
# Renaming addresses: Go's `==`

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `valueEq` — Go's `==` at a static type —
commutes with an INJECTIVE renaming, both clauses (`Sim Eq`): it answers the same boolean on
renamed operands, and its one panic (comparing an uncomparable dynamic type) has the same text.

Where an address is compared it is by equality: pointers by their canonical locations
(`Loc.canon_beq_rename`), channels by their base locations. Everything else `==` reads is a
constructor, a scalar payload, a struct tag or a length.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

theorem renameOptLoc_isNone {π : Renaming} {o o' : Option Loc}
    (h : renameOptLoc π o = some o') : o'.isNone = o.isNone := by
  cases o with
  | none => simp only [renameOptLoc, Option.some.injEq] at h; subst h; rfl
  | some l =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at h
    obtain ⟨l', -, rfl⟩ := h
    rfl

/-- A slice header with its base renamed passes the shape check exactly when the original
does. -/
theorem validateSlice_withBase {π : Renaming} {sl : SliceValue} {b : Option Loc}
    (h : renameOptLoc π sl.base = some b) :
    validateSlice { sl with base := b } = validateSlice sl :=
  validateSlice_renamed (π := π) ⟨h, rfl, rfl, rfl⟩

/-- `nil == s` for a slice `s`: the shape check, then whether its base is absent. -/
theorem sim_nil_slice {π : Renaming} {sl : SliceValue} {w : Option Loc}
    (h : renameOptLoc π sl.base = some w) :
    Sim Eq (do validateSlice sl; pure sl.base.isNone)
      (do validateSlice { sl with base := w }; pure w.isNone) := by
  rw [validateSlice_withBase h, renameOptLoc_isNone h]
  exact Sim.rflEq

/-- `s == t` for two slices: both shape checks, then only nil-ness is compared. -/
theorem sim_slice_slice {π : Renaming} {sl sl₂ : SliceValue} {b w : Option Loc}
    (h : renameOptLoc π sl.base = some b) (h₂ : renameOptLoc π sl₂.base = some w) :
    Sim Eq
      (do validateSlice sl
          validateSlice sl₂
          match sl.base, sl₂.base with
          | none, none => pure true
          | none, some _ => pure false
          | some _, none => pure false
          | some _, some _ => stuck "non-nil slices are not comparable")
      (do validateSlice { sl with base := b }
          validateSlice { sl₂ with base := w }
          match b, w with
          | none, none => pure true
          | none, some _ => pure false
          | some _, none => pure false
          | some _, some _ => stuck "non-nil slices are not comparable") := by
  rw [validateSlice_withBase h, validateSlice_withBase h₂]
  refine Sim.bindSame fun _ _ => Sim.bindSame fun _ _ => ?_
  cases hs : sl.base <;> cases hs₂ : sl₂.base <;> rw [hs] at h <;> rw [hs₂] at h₂ <;>
    simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at h h₂ <;>
    first
      | (subst h; subst h₂; exact Sim.pure rfl)
      | (obtain ⟨_, _, e⟩ := h₂; subst h; subst e; exact Sim.pure rfl)
      | (obtain ⟨_, _, e⟩ := h; subst h₂; subst e; exact Sim.pure rfl)
      | exact Sim.of_stuck

/-- `m == n` for two maps: only nil-ness is compared. -/
theorem sim_map_map {π : Renaming} {o o₂ b w : Option Loc}
    (h : renameOptLoc π o = some b) (h₂ : renameOptLoc π o₂ = some w) :
    Sim Eq
      (match o, o₂ with
        | none, none => pure true
        | none, some _ => pure false
        | some _, none => pure false
        | some _, some _ => stuck "non-nil maps are not comparable")
      (match b, w with
        | none, none => pure true
        | none, some _ => pure false
        | some _, none => pure false
        | some _, some _ => stuck "non-nil maps are not comparable") := by
  cases o <;> cases o₂ <;>
    simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at h h₂ <;>
    first
      | (subst h; subst h₂; exact Sim.pure rfl)
      | (obtain ⟨_, _, e⟩ := h₂; subst h; subst e; exact Sim.pure rfl)
      | (obtain ⟨_, _, e⟩ := h; subst h₂; subst e; exact Sim.pure rfl)
      | exact Sim.of_stuck

/-- Two optional base locations are equal exactly when their images are. -/
theorem renameOptLoc_beq {π : Renaming} (hπ : π.Injective) {o o₂ b w : Option Loc}
    (h : renameOptLoc π o = some b) (h₂ : renameOptLoc π o₂ = some w) :
    (b == w) = (o == o₂) := by
  cases o <;> cases o₂ <;>
    simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at h h₂
  · subst h; subst h₂; rfl
  · obtain ⟨_, _, e⟩ := h₂; subst h; subst e; rfl
  · obtain ⟨_, _, e⟩ := h; subst h₂; subst e; rfl
  · rename_i l l₂
    obtain ⟨l', hl, e⟩ := h
    obtain ⟨l₂', hl₂, e₂⟩ := h₂
    subst e; subst e₂
    by_cases heq : l = l₂
    · subst heq
      have : l' = l₂' := Option.some.inj (hl.symm.trans hl₂)
      simp [this]
    · have hne : l' ≠ l₂' := fun e => heq (Loc.rename_injective hπ hl (e ▸ hl₂))
      show (l' == l₂') = (l == l₂)
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]

/-- `c == d` for two channels: their base locations compared. -/
theorem sim_chan_chan {π : Renaming} (hπ : π.Injective) {cb cb' w : Option Loc} {cv : ChanValue}
    (h : renameOptLoc π cb = some cb') (h₂ : renameOptLoc π cv.base = some w) :
    Sim Eq (pure (({ base := cb } : ChanValue) == cv))
      (pure (({ base := cb' } : ChanValue) == { base := w })) := by
  obtain ⟨o₂⟩ := cv
  refine Sim.pure ?_
  show (cb == o₂) = (cb' == w)
  exact (renameOptLoc_beq hπ h h₂).symm

/-- Close one case of `==` at a resolved type and two operand constructors. -/
local macro "veq_close" : tactic => `(tactic| first
  | exact Sim.of_stuck
  | exact Sim.of_unsupported
  | exact Sim.sameError
  | exact Sim.rflEq
  | exact Sim.pure rfl
  | exact Sim.pure (Loc.canon_beq_rename (by assumption) (by assumption) (by assumption)).symm
  | exact Sim.pure (renameOptLoc_isNone (by assumption)).symm
  | exact sim_nil_slice (by assumption)
  | exact sim_slice_slice (by assumption) (by assumption)
  | exact sim_map_map (by assumption) (by assumption)
  | (trace_state; fail "veq_close: open case"))

private theorem veq_unit_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_unit_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_unit {π : Renaming} (hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.unit r) (valueEq ctx ty GoValue.unit r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty GoValue.unit r, valueEq.eq_def ctx ty GoValue.unit r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_unit_bool hπ hres hr
      | int ik => exact veq_unit_intT hπ hres hr
      | float fk => exact veq_unit_floatT hπ hres hr
      | string => exact veq_unit_stringT hπ hres hr
      | array an ae => exact veq_unit_arrayT hπ hres hr
      | slice se => exact veq_unit_sliceT hπ hres hr
      | map mk mv => exact veq_unit_mapT hπ hres hr
      | chan cd ce => exact veq_unit_chanT hπ hres hr
      | pointer pe => exact veq_unit_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_unit_funcT hπ hres hr
      | interface iid => exact veq_unit_ifaceT hπ hres hr
      | defined di => exact veq_unit_definedT hπ hres hr
      | unsupported uf => exact veq_unit_unsupT hπ hres hr
      | sync sk => exact veq_unit_syncT hπ hres hr
    | struct sn sfs => exact veq_unit_structB hπ hres hr
    | interfaceDecl dn => exact veq_unit_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_unit_opaqueB hπ hres hr

private theorem veq_bool_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_bool_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {b : Bool} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_bool {π : Renaming} (hπ : π.Injective) {ty : Ty} {b : Bool} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.bool b) r) (valueEq ctx ty (.bool b) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.bool b) r, valueEq.eq_def ctx ty (.bool b) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_bool_bool hπ hres hr
      | int ik => exact veq_bool_intT hπ hres hr
      | float fk => exact veq_bool_floatT hπ hres hr
      | string => exact veq_bool_stringT hπ hres hr
      | array an ae => exact veq_bool_arrayT hπ hres hr
      | slice se => exact veq_bool_sliceT hπ hres hr
      | map mk mv => exact veq_bool_mapT hπ hres hr
      | chan cd ce => exact veq_bool_chanT hπ hres hr
      | pointer pe => exact veq_bool_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_bool_funcT hπ hres hr
      | interface iid => exact veq_bool_ifaceT hπ hres hr
      | defined di => exact veq_bool_definedT hπ hres hr
      | unsupported uf => exact veq_bool_unsupT hπ hres hr
      | sync sk => exact veq_bool_syncT hπ hres hr
    | struct sn sfs => exact veq_bool_structB hπ hres hr
    | interfaceDecl dn => exact veq_bool_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_bool_opaqueB hπ hres hr

private theorem veq_int_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_int_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_int {π : Renaming} (hπ : π.Injective) {ty : Ty} {n : Int} {k : IntKind} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.int n k) r) (valueEq ctx ty (.int n k) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.int n k) r, valueEq.eq_def ctx ty (.int n k) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_int_bool hπ hres hr
      | int ik => exact veq_int_intT hπ hres hr
      | float fk => exact veq_int_floatT hπ hres hr
      | string => exact veq_int_stringT hπ hres hr
      | array an ae => exact veq_int_arrayT hπ hres hr
      | slice se => exact veq_int_sliceT hπ hres hr
      | map mk mv => exact veq_int_mapT hπ hres hr
      | chan cd ce => exact veq_int_chanT hπ hres hr
      | pointer pe => exact veq_int_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_int_funcT hπ hres hr
      | interface iid => exact veq_int_ifaceT hπ hres hr
      | defined di => exact veq_int_definedT hπ hres hr
      | unsupported uf => exact veq_int_unsupT hπ hres hr
      | sync sk => exact veq_int_syncT hπ hres hr
    | struct sn sfs => exact veq_int_structB hπ hres hr
    | interfaceDecl dn => exact veq_int_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_int_opaqueB hπ hres hr

private theorem veq_float_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_float_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_float {π : Renaming} (hπ : π.Injective) {ty : Ty} {bits : Nat} {k : FloatKind} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.float bits k) r) (valueEq ctx ty (.float bits k) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.float bits k) r, valueEq.eq_def ctx ty (.float bits k) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_float_bool hπ hres hr
      | int ik => exact veq_float_intT hπ hres hr
      | float fk => exact veq_float_floatT hπ hres hr
      | string => exact veq_float_stringT hπ hres hr
      | array an ae => exact veq_float_arrayT hπ hres hr
      | slice se => exact veq_float_sliceT hπ hres hr
      | map mk mv => exact veq_float_mapT hπ hres hr
      | chan cd ce => exact veq_float_chanT hπ hres hr
      | pointer pe => exact veq_float_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_float_funcT hπ hres hr
      | interface iid => exact veq_float_ifaceT hπ hres hr
      | defined di => exact veq_float_definedT hπ hres hr
      | unsupported uf => exact veq_float_unsupT hπ hres hr
      | sync sk => exact veq_float_syncT hπ hres hr
    | struct sn sfs => exact veq_float_structB hπ hres hr
    | interfaceDecl dn => exact veq_float_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_float_opaqueB hπ hres hr

private theorem veq_string_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_string_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {str : GoString} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_string {π : Renaming} (hπ : π.Injective) {ty : Ty} {str : GoString} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.string str) r) (valueEq ctx ty (.string str) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.string str) r, valueEq.eq_def ctx ty (.string str) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_string_bool hπ hres hr
      | int ik => exact veq_string_intT hπ hres hr
      | float fk => exact veq_string_floatT hπ hres hr
      | string => exact veq_string_stringT hπ hres hr
      | array an ae => exact veq_string_arrayT hπ hres hr
      | slice se => exact veq_string_sliceT hπ hres hr
      | map mk mv => exact veq_string_mapT hπ hres hr
      | chan cd ce => exact veq_string_chanT hπ hres hr
      | pointer pe => exact veq_string_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_string_funcT hπ hres hr
      | interface iid => exact veq_string_ifaceT hπ hres hr
      | defined di => exact veq_string_definedT hπ hres hr
      | unsupported uf => exact veq_string_unsupT hπ hres hr
      | sync sk => exact veq_string_syncT hπ hres hr
    | struct sn sfs => exact veq_string_structB hπ hres hr
    | interfaceDecl dn => exact veq_string_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_string_opaqueB hπ hres hr

private theorem veq_nil_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_nil_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_nil {π : Renaming} (hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty GoValue.nil r) (valueEq ctx ty GoValue.nil r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty GoValue.nil r, valueEq.eq_def ctx ty GoValue.nil r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_nil_bool hπ hres hr
      | int ik => exact veq_nil_intT hπ hres hr
      | float fk => exact veq_nil_floatT hπ hres hr
      | string => exact veq_nil_stringT hπ hres hr
      | array an ae => exact veq_nil_arrayT hπ hres hr
      | slice se => exact veq_nil_sliceT hπ hres hr
      | map mk mv => exact veq_nil_mapT hπ hres hr
      | chan cd ce => exact veq_nil_chanT hπ hres hr
      | pointer pe => exact veq_nil_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_nil_funcT hπ hres hr
      | interface iid => exact veq_nil_ifaceT hπ hres hr
      | defined di => exact veq_nil_definedT hπ hres hr
      | unsupported uf => exact veq_nil_unsupT hπ hres hr
      | sync sk => exact veq_nil_syncT hπ hres hr
    | struct sn sfs => exact veq_nil_structB hπ hres hr
    | interfaceDecl dn => exact veq_nil_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_nil_opaqueB hπ hres hr

private theorem veq_syncData_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_syncData_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {p : SyncPrim} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_syncData {π : Renaming} (hπ : π.Injective) {ty : Ty} {p : SyncPrim} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.syncData p) r) (valueEq ctx ty (.syncData p) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.syncData p) r, valueEq.eq_def ctx ty (.syncData p) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_syncData_bool hπ hres hr
      | int ik => exact veq_syncData_intT hπ hres hr
      | float fk => exact veq_syncData_floatT hπ hres hr
      | string => exact veq_syncData_stringT hπ hres hr
      | array an ae => exact veq_syncData_arrayT hπ hres hr
      | slice se => exact veq_syncData_sliceT hπ hres hr
      | map mk mv => exact veq_syncData_mapT hπ hres hr
      | chan cd ce => exact veq_syncData_chanT hπ hres hr
      | pointer pe => exact veq_syncData_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_syncData_funcT hπ hres hr
      | interface iid => exact veq_syncData_ifaceT hπ hres hr
      | defined di => exact veq_syncData_definedT hπ hres hr
      | unsupported uf => exact veq_syncData_unsupT hπ hres hr
      | sync sk => exact veq_syncData_syncT hπ hres hr
    | struct sn sfs => exact veq_syncData_structB hπ hres hr
    | interfaceDecl dn => exact veq_syncData_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_syncData_opaqueB hπ hres hr

private theorem veq_addr_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {ik : IntKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {fk : FloatKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {an : Nat} {ae : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {se : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {mk mv : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {pe : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {iid : TypeId} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {di : TypeIdx} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {uf : String} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {sk : GoCore.SyncKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {dn : TypeId} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_addr_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {on : TypeId} {ofe : String} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_addr {π : Renaming} (hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (hl : Loc.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.addr l) r) (valueEq ctx ty (.addr l') r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.addr l) r, valueEq.eq_def ctx ty (.addr l') r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_addr_bool hπ hl hres hr
      | int ik => exact veq_addr_intT hπ hl hres hr
      | float fk => exact veq_addr_floatT hπ hl hres hr
      | string => exact veq_addr_stringT hπ hl hres hr
      | array an ae => exact veq_addr_arrayT hπ hl hres hr
      | slice se => exact veq_addr_sliceT hπ hl hres hr
      | map mk mv => exact veq_addr_mapT hπ hl hres hr
      | chan cd ce => exact veq_addr_chanT hπ hl hres hr
      | pointer pe => exact veq_addr_pointerT hπ hl hres hr
      | funcType fps frs fva => exact veq_addr_funcT hπ hl hres hr
      | interface iid => exact veq_addr_ifaceT hπ hl hres hr
      | defined di => exact veq_addr_definedT hπ hl hres hr
      | unsupported uf => exact veq_addr_unsupT hπ hl hres hr
      | sync sk => exact veq_addr_syncT hπ hl hres hr
    | struct sn sfs => exact veq_addr_structB hπ hl hres hr
    | interfaceDecl dn => exact veq_addr_ifaceDeclB hπ hl hres hr
    | «opaque» on ofe => exact veq_addr_opaqueB hπ hl hres hr

private theorem veq_funcVal_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {ik : IntKind} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {fk : FloatKind} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {an : Nat} {ae : Ty} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {se : Ty} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {mk mv : Ty} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {pe : Ty} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {iid : TypeId} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {di : TypeIdx} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {uf : String} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {sk : GoCore.SyncKind} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {dn : TypeId} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_funcVal_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {on : TypeId} {ofe : String} {r r' : GoValue}
    (_hcs : renameList π cs = some cs') (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_funcVal {π : Renaming} (hπ : π.Injective) {ty : Ty} {fid : FuncId} {cs cs' : List GoValue} {r r' : GoValue}
    (hcs : renameList π cs = some cs') (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.funcVal fid cs) r) (valueEq ctx ty (.funcVal fid cs') r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.funcVal fid cs) r, valueEq.eq_def ctx ty (.funcVal fid cs') r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_funcVal_bool hπ hcs hres hr
      | int ik => exact veq_funcVal_intT hπ hcs hres hr
      | float fk => exact veq_funcVal_floatT hπ hcs hres hr
      | string => exact veq_funcVal_stringT hπ hcs hres hr
      | array an ae => exact veq_funcVal_arrayT hπ hcs hres hr
      | slice se => exact veq_funcVal_sliceT hπ hcs hres hr
      | map mk mv => exact veq_funcVal_mapT hπ hcs hres hr
      | chan cd ce => exact veq_funcVal_chanT hπ hcs hres hr
      | pointer pe => exact veq_funcVal_pointerT hπ hcs hres hr
      | funcType fps frs fva => exact veq_funcVal_funcT hπ hcs hres hr
      | interface iid => exact veq_funcVal_ifaceT hπ hcs hres hr
      | defined di => exact veq_funcVal_definedT hπ hcs hres hr
      | unsupported uf => exact veq_funcVal_unsupT hπ hcs hres hr
      | sync sk => exact veq_funcVal_syncT hπ hcs hres hr
    | struct sn sfs => exact veq_funcVal_structB hπ hcs hres hr
    | interfaceDecl dn => exact veq_funcVal_ifaceDeclB hπ hcs hres hr
    | «opaque» on ofe => exact veq_funcVal_opaqueB hπ hcs hres hr

private theorem veq_slice_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {ik : IntKind} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {fk : FloatKind} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {an : Nat} {ae : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {se : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {mk mv : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {pe : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {iid : TypeId} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {di : TypeIdx} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {uf : String} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {sk : GoCore.SyncKind} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {dn : TypeId} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

private theorem veq_slice_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {on : TypeId} {ofe : String} {r r' : GoValue}
    (_hb : renameOptLoc π sl.base = some b) (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> veq_close

theorem valueEq_sim_slice {π : Renaming} (hπ : π.Injective) {ty : Ty} {sl : SliceValue} {b : Option Loc} {r r' : GoValue}
    (hb : renameOptLoc π sl.base = some b) (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.slice sl) r) (valueEq ctx ty (.slice { sl with base := b }) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.slice sl) r, valueEq.eq_def ctx ty (.slice { sl with base := b }) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_slice_bool hπ hb hres hr
      | int ik => exact veq_slice_intT hπ hb hres hr
      | float fk => exact veq_slice_floatT hπ hb hres hr
      | string => exact veq_slice_stringT hπ hb hres hr
      | array an ae => exact veq_slice_arrayT hπ hb hres hr
      | slice se => exact veq_slice_sliceT hπ hb hres hr
      | map mk mv => exact veq_slice_mapT hπ hb hres hr
      | chan cd ce => exact veq_slice_chanT hπ hb hres hr
      | pointer pe => exact veq_slice_pointerT hπ hb hres hr
      | funcType fps frs fva => exact veq_slice_funcT hπ hb hres hr
      | interface iid => exact veq_slice_ifaceT hπ hb hres hr
      | defined di => exact veq_slice_definedT hπ hb hres hr
      | unsupported uf => exact veq_slice_unsupT hπ hb hres hr
      | sync sk => exact veq_slice_syncT hπ hb hres hr
    | struct sn sfs => exact veq_slice_structB hπ hb hres hr
    | interfaceDecl dn => exact veq_slice_ifaceDeclB hπ hb hres hr
    | «opaque» on ofe => exact veq_slice_opaqueB hπ hb hres hr

private theorem veq_mapNone_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {ik : IntKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fk : FloatKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {an : Nat} {ae : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {se : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {mk mv : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {pe : Ty} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {iid : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {di : TypeIdx} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {uf : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sk : GoCore.SyncKind} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {dn : TypeId} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapNone_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {on : TypeId} {ofe : String} {r r' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem valueEq_sim_mapNone {π : Renaming} (hπ : π.Injective) {ty : Ty} {r r' : GoValue}
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨none⟩) r) (valueEq ctx ty (.map ⟨none⟩) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.map ⟨none⟩) r, valueEq.eq_def ctx ty (.map ⟨none⟩) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_mapNone_bool hπ hres hr
      | int ik => exact veq_mapNone_intT hπ hres hr
      | float fk => exact veq_mapNone_floatT hπ hres hr
      | string => exact veq_mapNone_stringT hπ hres hr
      | array an ae => exact veq_mapNone_arrayT hπ hres hr
      | slice se => exact veq_mapNone_sliceT hπ hres hr
      | map mk mv => exact veq_mapNone_mapT hπ hres hr
      | chan cd ce => exact veq_mapNone_chanT hπ hres hr
      | pointer pe => exact veq_mapNone_pointerT hπ hres hr
      | funcType fps frs fva => exact veq_mapNone_funcT hπ hres hr
      | interface iid => exact veq_mapNone_ifaceT hπ hres hr
      | defined di => exact veq_mapNone_definedT hπ hres hr
      | unsupported uf => exact veq_mapNone_unsupT hπ hres hr
      | sync sk => exact veq_mapNone_syncT hπ hres hr
    | struct sn sfs => exact veq_mapNone_structB hπ hres hr
    | interfaceDecl dn => exact veq_mapNone_ifaceDeclB hπ hres hr
    | «opaque» on ofe => exact veq_mapNone_opaqueB hπ hres hr

private theorem veq_mapSome_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {ik : IntKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {fk : FloatKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {an : Nat} {ae : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {se : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {mk mv : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {pe : Ty} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {iid : TypeId} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {di : TypeIdx} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {uf : String} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {sk : GoCore.SyncKind} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {dn : TypeId} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem veq_mapSome_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {l l' : Loc} {on : TypeId} {ofe : String} {r r' : GoValue}
    (_hl : Loc.rename π l = some l') (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw
       obtain ⟨o⟩ := v
       cases o <;> simp only [renameOptLoc, Option.some.injEq, Option.map_eq_some_iff] at hw <;>
         first
           | (subst hw; first | exact Sim.pure rfl | exact Sim.of_stuck)
           | (obtain ⟨_, _, e⟩ := hw; subst e; first | exact Sim.pure rfl | exact Sim.of_stuck))

private theorem valueEq_sim_mapSome {π : Renaming} (hπ : π.Injective) {ty : Ty} {l l' : Loc} {r r' : GoValue}
    (hl : Loc.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨some l⟩) r) (valueEq ctx ty (.map ⟨some l'⟩) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.map ⟨some l⟩) r, valueEq.eq_def ctx ty (.map ⟨some l'⟩) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_mapSome_bool hπ hl hres hr
      | int ik => exact veq_mapSome_intT hπ hl hres hr
      | float fk => exact veq_mapSome_floatT hπ hl hres hr
      | string => exact veq_mapSome_stringT hπ hl hres hr
      | array an ae => exact veq_mapSome_arrayT hπ hl hres hr
      | slice se => exact veq_mapSome_sliceT hπ hl hres hr
      | map mk mv => exact veq_mapSome_mapT hπ hl hres hr
      | chan cd ce => exact veq_mapSome_chanT hπ hl hres hr
      | pointer pe => exact veq_mapSome_pointerT hπ hl hres hr
      | funcType fps frs fva => exact veq_mapSome_funcT hπ hl hres hr
      | interface iid => exact veq_mapSome_ifaceT hπ hl hres hr
      | defined di => exact veq_mapSome_definedT hπ hl hres hr
      | unsupported uf => exact veq_mapSome_unsupT hπ hl hres hr
      | sync sk => exact veq_mapSome_syncT hπ hl hres hr
    | struct sn sfs => exact veq_mapSome_structB hπ hl hres hr
    | interfaceDecl dn => exact veq_mapSome_ifaceDeclB hπ hl hres hr
    | «opaque» on ofe => exact veq_mapSome_opaqueB hπ hl hres hr

theorem valueEq_sim_map {π : Renaming} (hπ : π.Injective) {ty : Ty} {mb mb' : Option Loc}
    {r r' : GoValue} (hb : renameOptLoc π mb = some mb') (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.map ⟨mb⟩) r) (valueEq ctx ty (.map ⟨mb'⟩) r') := by
  cases mb with
  | none =>
    simp only [renameOptLoc, Option.some.injEq] at hb
    subst hb
    exact valueEq_sim_mapNone hπ hr
  | some l =>
    simp only [renameOptLoc, Option.map_eq_some_iff] at hb
    obtain ⟨l', hl, rfl⟩ := hb
    exact valueEq_sim_mapSome hπ hl hr

private theorem veq_chan_bool {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_intT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {ik : IntKind} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_floatT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {fk : FloatKind} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_stringT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_arrayT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {an : Nat} {ae : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_sliceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {se : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_mapT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {mk mv : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_chanT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {cd : ChanDir} {ce : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_pointerT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {pe : Ty} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_funcT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {fps frs : List Ty} {fva : Bool} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_ifaceT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {iid : TypeId} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_definedT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {di : TypeIdx} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_unsupT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {uf : String} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_syncT {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {sk : GoCore.SyncKind} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_structB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {sn : TypeId} {sfs : Array FieldDef} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_ifaceDeclB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {dn : TypeId} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

private theorem veq_chan_opaqueB {π : Renaming} (_hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {on : TypeId} {ofe : String} {r r' : GoValue}
    (_hb : renameOptLoc π cb = some cb') (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
  simp only [hres]
  rename_cases r hr <;> (try simp only []) <;> first
    | veq_close
    | (rename_i v w hw; exact sim_chan_chan _hπ _hb hw)

theorem valueEq_sim_chan {π : Renaming} (hπ : π.Injective) {ty : Ty} {cb cb' : Option Loc} {r r' : GoValue}
    (hb : renameOptLoc π cb = some cb') (hr : GoValue.rename π r = some r') :
    Sim Eq (valueEq ctx ty (.chan ⟨cb⟩) r) (valueEq ctx ty (.chan ⟨cb'⟩) r') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    rw [valueEq.eq_def ctx ty (.chan ⟨cb⟩) r, valueEq.eq_def ctx ty (.chan ⟨cb'⟩) r']
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact veq_chan_bool hπ hb hres hr
      | int ik => exact veq_chan_intT hπ hb hres hr
      | float fk => exact veq_chan_floatT hπ hb hres hr
      | string => exact veq_chan_stringT hπ hb hres hr
      | array an ae => exact veq_chan_arrayT hπ hb hres hr
      | slice se => exact veq_chan_sliceT hπ hb hres hr
      | map mk mv => exact veq_chan_mapT hπ hb hres hr
      | chan cd ce => exact veq_chan_chanT hπ hb hres hr
      | pointer pe => exact veq_chan_pointerT hπ hb hres hr
      | funcType fps frs fva => exact veq_chan_funcT hπ hb hres hr
      | interface iid => exact veq_chan_ifaceT hπ hb hres hr
      | defined di => exact veq_chan_definedT hπ hb hres hr
      | unsupported uf => exact veq_chan_unsupT hπ hb hres hr
      | sync sk => exact veq_chan_syncT hπ hb hres hr
    | struct sn sfs => exact veq_chan_structB hπ hb hres hr
    | interfaceDecl dn => exact veq_chan_ifaceDeclB hπ hb hres hr
    | «opaque» on ofe => exact veq_chan_opaqueB hπ hb hres hr

end GoLean.GoCore.Machine
