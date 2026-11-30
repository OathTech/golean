import GoLean.GoCore.RenameThrough
import GoLean.GoCore.DeadCell

/-!
# Renaming addresses: the strict operators

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `applyStrictOp` — every read, field access,
comparison, arithmetic operator and conversion of an expression — commutes with the renaming,
operator by operator. Each statement gives BOTH clauses the customer consumes (`Sim`): a success
on the left is a success on the right with the value renamed, and a panic on the left is the
same panic on the right. One direction, as everywhere in `Rename*.lean`.

No strict operator allocates or writes: the store returned is the store given, on both sides,
and the renaming is the same before and after (`StrictRel`).

THIS MODULE IS IN PROGRESS: the operators proved so far are listed at `applyStrictOp_sim_scalar`;
the ones that carry locations (equality, conversions, dereference, indexing, map lookup,
slicing, type assertion, literals) are the next increments.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## The relation: successes related, panics equal -/

/-- A success on the left is a success on the right at a related result, and a panic on the
left is the same panic on the right. Nothing is said of a refusal. -/
def Sim {α α' : Type} (R : α → α' → Prop) (x : Except Stop α) (x' : Except Stop α') : Prop :=
  (∀ a, x = .ok a → ∃ a', x' = .ok a' ∧ R a a') ∧ PanicSim x x'

theorem Sim.of_stuck {α α' : Type} {R : α → α' → Prop} {x' : Except Stop α'} {m : String} :
    Sim R (.error (.stuck m) : Except Stop α) x' :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Sim.of_unsupported {α α' : Type} {R : α → α' → Prop} {x' : Except Stop α'}
    {m : String} : Sim R (.error (.unsupported m) : Except Stop α) x' :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Sim.pure {α α' : Type} {R : α → α' → Prop} {a : α} {a' : α'} (h : R a a') :
    Sim R (Pure.pure a : Except Stop α) (Pure.pure a' : Except Stop α') :=
  ⟨fun b hb => by cases hb; exact ⟨a', rfl, h⟩, fun _ hm => (by cases hm)⟩

theorem Sim.ok {α α' : Type} {R : α → α' → Prop} {a : α} {a' : α'} (h : R a a') :
    Sim R (.ok a : Except Stop α) (.ok a' : Except Stop α') := Sim.pure h

/-- Sequencing. -/
theorem Sim.bind {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop}
    {x : Except Stop α} {x' : Except Stop α'} {f : α → Except Stop β}
    {f' : α' → Except Stop β'} (hx : Sim R x x')
    (hf : ∀ a a', R a a' → x = .ok a → Sim S (f a) (f' a')) : Sim S (x >>= f) (x' >>= f') := by
  refine ⟨fun b hb => ?_, ?_⟩
  · cases hxa : x with
    | error e => rw [hxa] at hb; cases hb
    | ok a =>
      rw [hxa] at hb
      obtain ⟨a', hx', hr⟩ := hx.1 a hxa
      obtain ⟨b', hb', hs⟩ := (hf a a' hr hxa).1 b hb
      exact ⟨b', by rw [hx']; exact hb', hs⟩
  · intro m hm
    cases hxa : x with
    | error e =>
      rw [hxa] at hm
      have he : e = Stop.panic m := Except.error.inj hm
      subst he
      rw [hx.2 m hxa]
      rfl
    | ok a =>
      rw [hxa] at hm
      obtain ⟨a', hx', hr⟩ := hx.1 a hxa
      rw [hx']
      exact (hf a a' hr hxa).2 m hm

/-- A head that is the same computation on both sides; the continuation sees what it
returned. -/
theorem Sim.bindSame {α β β' : Type} {S : β → β' → Prop} {x : Except Stop α}
    {f : α → Except Stop β} {f' : α → Except Stop β'}
    (hf : ∀ a, x = .ok a → Sim S (f a) (f' a)) : Sim S (x >>= f) (x >>= f') :=
  Sim.bind (R := Eq) ⟨fun a ha => ⟨a, ha, Eq.refl a⟩, PanicSim.rfl⟩
    (fun a _ h ha => h ▸ hf a ha)

/-- What a strict operator returns on the two sides: the value renamed, each side's own store
unchanged. (The access trace is not related: design note §6.) -/
def StrictRel (π : Renaming) (s s' : Store) (r r' : GoValue × Store × AccessTrace) : Prop :=
  GoValue.rename π r.1 = some r'.1 ∧ r.2.1 = s ∧ r'.2.1 = s'

/-! ## Scalar helpers return scalars

The arithmetic, bitwise, shift and comparison helpers return an integer, a float, a string or a
boolean: a value with no location in it, which is its own image. -/

/-- Walk a helper's body to its returns: each is a literal scalar. -/
local macro "scalar_post" : tactic => `(tactic|
  repeat' first
    | exact Post.pure rfl
    | exact Post.ok rfl
    | exact Post.stuck
    | exact Post.panic
    | exact Post.unsupported
    | exact Post.error
    | (refine Post.bind_any fun _ => ?_)
    | split
    | dsimp only)

theorem intBinaryResult_scalar (n : String) (f : Int → Int → Int) (l r : GoValue) :
    Post (intBinaryResult n f l r) fun x => GoValue.locSup x = 0 := by
  unfold intBinaryResult; scalar_post

theorem floatBinaryResult_scalar (n : String) (f g : Nat → Nat → Nat) (l r : GoValue) :
    Post (floatBinaryResult n f g l r) fun x => GoValue.locSup x = 0 := by
  unfold floatBinaryResult; scalar_post

theorem intShiftLeftResult_scalar (l r : GoValue) :
    Post (intShiftLeftResult l r) fun x => GoValue.locSup x = 0 := by
  unfold intShiftLeftResult; scalar_post

theorem intShiftRightResult_scalar (l r : GoValue) :
    Post (intShiftRightResult l r) fun x => GoValue.locSup x = 0 := by
  unfold intShiftRightResult; scalar_post

theorem intBitwiseBinaryResult_scalar (n : String) (f : Nat → Nat → Nat) (l r : GoValue) :
    Post (intBitwiseBinaryResult n f l r) fun x => GoValue.locSup x = 0 := by
  unfold intBitwiseBinaryResult; scalar_post

theorem intBitClearResult_scalar (l r : GoValue) :
    Post (intBitClearResult l r) fun x => GoValue.locSup x = 0 := by
  unfold intBitClearResult; scalar_post

theorem intBitNegResult_scalar (v : GoValue) :
    Post (intBitNegResult v) fun x => GoValue.locSup x = 0 := by
  unfold intBitNegResult; scalar_post

/-! ## The scalar operators -/

/-- The strict operators whose operands and result are scalars (integers, floats, strings,
booleans): arithmetic, bitwise, shifts, negation, ordering, rune decoding. -/
def StrictOp.scalarOnly : StrictOp → Bool
  | .add | .sub | .mul | .div | .mod | .shiftLeft | .shiftRight | .bitAnd | .bitOr | .bitXor
  | .bitClear | .bitNeg | .not | .neg | .floatLit _ _ _ | .atMostCmp | .atLeastCmp | .lessCmp
  | .greaterCmp | .stringFromRune | .runeAt | .runeSizeAt => true
  | _ => false

/-- Destructure a renamed value by the constructor of the original. -/
local macro "rename_cases " v:ident hv:ident : tactic => `(tactic|
  (cases $v:ident <;>
    simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at $hv:ident <;>
    first
      | (obtain ⟨_, _, rfl⟩ := $hv:ident)
      | subst $hv:ident))

/-- A scalar helper's result has no location in it. -/
local macro "scalar_db" : tactic => `(tactic| first
  | exact intBinaryResult_scalar _ _ _ _ _ (by assumption)
  | exact floatBinaryResult_scalar _ _ _ _ _ _ (by assumption)
  | exact intShiftLeftResult_scalar _ _ _ (by assumption)
  | exact intShiftRightResult_scalar _ _ _ (by assumption)
  | exact intBitwiseBinaryResult_scalar _ _ _ _ _ (by assumption)
  | exact intBitClearResult_scalar _ _ _ (by assumption)
  | exact intBitNegResult_scalar _ _ (by assumption))

/-- Walk the two sides of a scalar operator's arm in step. -/
local macro "strict_tail" : tactic => `(tactic|
  repeat' first
    | exact Sim.of_stuck
    | exact Sim.of_unsupported
    | (refine Sim.pure ⟨?_, rfl, rfl⟩
       first
         | rfl
         | (simp only [GoValue.rename]; done)
         | exact GoValue.rename_of_locSup_zero _ _ (by scalar_db))
    | (refine Sim.bindSame fun _ _ => ?_)
    | split
    | dsimp only)

theorem applyStrictOp_sim_add {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .add [l, r])
      (applyStrictOp ctx s' leafOf' .add [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_sub {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .sub [l, r])
      (applyStrictOp ctx s' leafOf' .sub [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_mul {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .mul [l, r])
      (applyStrictOp ctx s' leafOf' .mul [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_div {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .div [l, r])
      (applyStrictOp ctx s' leafOf' .div [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_mod {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .mod [l, r])
      (applyStrictOp ctx s' leafOf' .mod [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_shiftLeft {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .shiftLeft [l, r])
      (applyStrictOp ctx s' leafOf' .shiftLeft [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_shiftRight {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .shiftRight [l, r])
      (applyStrictOp ctx s' leafOf' .shiftRight [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_bitAnd {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .bitAnd [l, r])
      (applyStrictOp ctx s' leafOf' .bitAnd [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_bitOr {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .bitOr [l, r])
      (applyStrictOp ctx s' leafOf' .bitOr [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_bitXor {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .bitXor [l, r])
      (applyStrictOp ctx s' leafOf' .bitXor [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_bitClear {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .bitClear [l, r])
      (applyStrictOp ctx s' leafOf' .bitClear [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_atMostCmp {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .atMostCmp [l, r])
      (applyStrictOp ctx s' leafOf' .atMostCmp [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_atLeastCmp {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .atLeastCmp [l, r])
      (applyStrictOp ctx s' leafOf' .atLeastCmp [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_lessCmp {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .lessCmp [l, r])
      (applyStrictOp ctx s' leafOf' .lessCmp [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_greaterCmp {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .greaterCmp [l, r])
      (applyStrictOp ctx s' leafOf' .greaterCmp [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_runeAt {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .runeAt [l, r])
      (applyStrictOp ctx s' leafOf' .runeAt [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_runeSizeAt {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {l r l' r' : GoValue} (hl : GoValue.rename π l = some l') (hr : GoValue.rename π r = some r') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .runeSizeAt [l, r])
      (applyStrictOp ctx s' leafOf' .runeSizeAt [l', r']) := by
  rename_cases l hl <;> rename_cases r hr <;>
    simp only [applyStrictOp] <;> strict_tail

theorem applyStrictOp_sim_scalar {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {op : StrictOp} (hop : op.scalarOnly = true) {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf op vs)
      (applyStrictOp ctx s' leafOf' op vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · cases renameList_nil_inv hvs
    cases op <;> first
      | (cases hop; done)
      | (simp only [applyStrictOp]; strict_tail)
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    cases op <;> first
      | (cases hop; done)
      | (rename_cases l hl <;> simp only [applyStrictOp] <;>
          strict_tail)
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    cases op with
    | add => exact applyStrictOp_sim_add hl hr
    | sub => exact applyStrictOp_sim_sub hl hr
    | mul => exact applyStrictOp_sim_mul hl hr
    | div => exact applyStrictOp_sim_div hl hr
    | mod => exact applyStrictOp_sim_mod hl hr
    | shiftLeft => exact applyStrictOp_sim_shiftLeft hl hr
    | shiftRight => exact applyStrictOp_sim_shiftRight hl hr
    | bitAnd => exact applyStrictOp_sim_bitAnd hl hr
    | bitOr => exact applyStrictOp_sim_bitOr hl hr
    | bitXor => exact applyStrictOp_sim_bitXor hl hr
    | bitClear => exact applyStrictOp_sim_bitClear hl hr
    | atMostCmp => exact applyStrictOp_sim_atMostCmp hl hr
    | atLeastCmp => exact applyStrictOp_sim_atLeastCmp hl hr
    | lessCmp => exact applyStrictOp_sim_lessCmp hl hr
    | greaterCmp => exact applyStrictOp_sim_greaterCmp hl hr
    | runeAt => exact applyStrictOp_sim_runeAt hl hr
    | runeSizeAt => exact applyStrictOp_sim_runeSizeAt hl hr
    | _ =>
      first
        | (cases hop; done)
        | (simp only [applyStrictOp]; strict_tail)
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    obtain ⟨x', r3, rfl, hx, h3⟩ := renameList_cons_inv h2
    cases op <;> first
      | (cases hop; done)
      | (simp only [applyStrictOp]; strict_tail)

end GoLean.GoCore.Machine
