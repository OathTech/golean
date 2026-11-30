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

/-- The same error on both sides. -/
theorem Sim.sameError {α α' : Type} {R : α → α' → Prop} {e : Stop} :
    Sim R (.error e : Except Stop α) (.error e : Except Stop α') :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩

/-- The same computation on both sides, at equality. -/
theorem Sim.rflEq {α : Type} {x : Except Stop α} : Sim Eq x x :=
  ⟨fun a h => ⟨a, h, Eq.refl a⟩, PanicSim.rfl⟩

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

/-- Destructure a renamed value by the constructor of the original: in each case the image is
substituted by its form (the same scalar, or the constructor over renamed parts, whose renaming
facts stay in the context). -/
macro "rename_cases " v:ident hv:ident : tactic => `(tactic|
  (cases $v:ident <;>
    simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at $hv:ident <;>
    first
      | (obtain ⟨_, _, h⟩ := $hv:ident; subst h)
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

/-! ## Operators that carry locations: addresses, fields, dereference, literals -/

/-- Reading an operand as a location: an address gives its renamed location, `nil` is the same
nil-dereference panic on both sides, anything else refuses on the left. -/
theorem valueAsLoc_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (fun l l' => Loc.rename π l = some l') (valueAsLoc v) (valueAsLoc v') := by
  cases v with
  | addr l =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨l', hl, rfl⟩ := hv
    exact Sim.pure hl
  | nil =>
    simp only [GoValue.rename, Option.some.injEq] at hv
    subst hv
    exact ⟨fun _ h => (by cases h), PanicSim.rfl⟩
  | _ => exact Sim.of_stuck

/-- A load, both clauses. -/
theorem loadLoc_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') :
    Sim (fun v v' => GoValue.rename π v = some v') (loadLoc ctx s l) (loadLoc ctx s' l') :=
  ⟨fun v hv => by
      obtain ⟨v', hv', hl'⟩ := loadLoc_rename h hl hv
      exact ⟨v', hl', hv'⟩,
    loadLoc_panicSim h hl⟩

/-- The retag of a value read through a converted struct pointer commutes with the renaming. -/
theorem retagStruct_rename {π : Renaming} (types : TypeEnv) (name : TypeId) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    GoValue.rename π (retagStruct types name v) = some (retagStruct types name v') := by
  cases v with
  | struct actual fields =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs', hfs, rfl⟩ := hv
    simp only [retagStruct]
    split <;> simp only [GoValue.rename, hfs, Option.map_some]
  | _ =>
    cases v' <;> first
      | exact hv
      | (simp [GoValue.rename] at hv; done)
      | (simp only [GoValue.rename, Option.map_eq_some_iff] at hv
         obtain ⟨_, -, hx⟩ := hv
         cases hx)

theorem derefRetag_rename {π : Renaming} (ty : Ty) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    GoValue.rename π (derefRetag ctx ty v) = some (derefRetag ctx ty v') := by
  unfold derefRetag
  split
  · exact retagStruct_rename _ _ hv
  · exact hv

theorem applyStrictOp_sim_addrOfDeref {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .addrOfDeref [v])
      (applyStrictOp ctx s' leafOf' .addrOfDeref [v']) := by
  simp only [applyStrictOp]
  exact Sim.bind (valueAsLoc_sim hv) fun l l' hl _ =>
    Sim.pure ⟨by simp only [GoValue.rename, hl, Option.map_some], rfl, rfl⟩

theorem applyStrictOp_sim_fieldAddr {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {tid : TypeId} {f : String} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.fieldAddr tid f) [v])
      (applyStrictOp ctx s' leafOf' (.fieldAddr tid f) [v']) := by
  simp only [applyStrictOp]
  exact Sim.bind (valueAsLoc_sim hv) fun l l' hl _ =>
    Sim.pure ⟨by simp only [GoValue.rename, Loc.rename, hl, Option.map_some], rfl, rfl⟩

theorem applyStrictOp_sim_deref {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {ty : Ty} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.deref ty) [v])
      (applyStrictOp ctx s' leafOf' (.deref ty) [v']) := by
  simp only [applyStrictOp, Mem.loadFor]
  refine Sim.bind (valueAsLoc_sim hv) fun l l' hl _ => ?_
  refine Sim.bind (R := fun r r' => GoValue.rename π r.1 = some r'.1)
    (Sim.bind (loadLoc_sim h hl) fun x x' hx _ => Sim.pure hx) fun r r' hr _ => ?_
  exact Sim.pure ⟨derefRetag_rename ty hr, rfl, rfl⟩

theorem applyStrictOp_sim_fieldGet {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {tid : TypeId} {f : String} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.fieldGet tid f) [v])
      (applyStrictOp ctx s' leafOf' (.fieldGet tid f) [v']) := by
  cases v with
  | struct actual fields =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs', hfs, rfl⟩ := hv
    simp only [applyStrictOp]
    have hrel := StructFields.lookup_rename hfs f
    split
    · exact Sim.bindSame fun _ _ => by
        cases hlk : StructFields.lookup fields f with
        | none => exact Sim.of_stuck
        | some w =>
          rw [hlk] at hrel
          cases hlk' : StructFields.lookup fs'.toArray f with
          | none => rw [hlk'] at hrel; exact hrel.elim
          | some w' => rw [hlk'] at hrel; exact Sim.pure ⟨hrel, rfl, rfl⟩
    · cases hlk : StructFields.lookup fields f with
      | none => exact Sim.of_stuck
      | some w =>
        rw [hlk] at hrel
        cases hlk' : StructFields.lookup fs'.toArray f with
        | none => rw [hlk'] at hrel; exact hrel.elim
        | some w' => rw [hlk'] at hrel; exact Sim.pure ⟨hrel, rfl, rfl⟩
  | _ => simp only [applyStrictOp]; exact Sim.of_stuck

theorem applyStrictOp_sim_funcValOf {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {fid : FuncId} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.funcValOf fid) vs)
      (applyStrictOp ctx s' leafOf' (.funcValOf fid) vs') := by
  simp only [applyStrictOp]
  exact Sim.pure ⟨by simp only [GoValue.rename, hvs, Option.map_some], rfl, rfl⟩

theorem applyStrictOp_sim_defaultValueOf {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {ty : Ty} :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.defaultValueOf ty) [])
      (applyStrictOp ctx s' leafOf' (.defaultValueOf ty) []) := by
  simp only [applyStrictOp]
  exact Sim.bindSame fun x hx => Sim.pure ⟨defaultValue_rename π hx, rfl, rfl⟩

theorem applyStrictOp_sim_toInterface {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {target dynamic : Ty} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.toInterface target dynamic) [v])
      (applyStrictOp ctx s' leafOf' (.toInterface target dynamic) [v']) := by
  simp only [applyStrictOp]
  refine Sim.bindSame fun dynTy _ => ?_
  split
  · exact Sim.pure ⟨hv, rfl, rfl⟩
  · exact Sim.pure ⟨by simp only [GoValue.rename, hv, Option.map_some], rfl, rfl⟩

/-! ## Payload cells, and `len` / `cap` -/

theorem renameEntries_length {π : Renaming} :
    ∀ {es es' : List (Nat × GoValue × GoValue)}, renameEntries π es = some es' →
      es'.length = es.length
  | [], _, h => by
    simp only [renameEntries, Option.some.injEq] at h
    subst h; rfl
  | (i, k, v) :: es, es', h => by
    simp only [renameEntries] at h
    cases hk : GoValue.rename π k with
    | none => rw [hk] at h; cases h
    | some k' =>
      cases hv : GoValue.rename π v with
      | none => rw [hk, hv] at h; cases h
      | some v' =>
        cases hes : renameEntries π es with
        | none => rw [hk, hv, hes] at h; cases h
        | some ws =>
          rw [hk, hv, hes] at h
          cases h
          simp only [List.length_cons, renameEntries_length hes]

/-- A map's payload cell, read on both sides: the entries renamed, the counter equal. -/
theorem mapPayload?_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {loc loc' : Loc}
    (hl : Loc.rename π loc = some loc') :
    Sim (fun p p' => renameEntries π p.1.toList = some p'.1.toList ∧ p'.2 = p.2)
      (mapPayload? s loc) (mapPayload? s' loc') := by
  cases loc with
  | base a =>
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ha
    obtain ⟨i⟩ := a
    obtain ⟨i'⟩ := a'
    simp only [mapPayload?, Heap.lookup, hc, hc']
    cases c with
    | mapPayload es n =>
      simp only [HeapCell.rename, Option.map_eq_some_iff] at hcc
      obtain ⟨es', hes, rfl⟩ := hcc
      exact Sim.pure ⟨by simpa using hes, rfl⟩
    | value ty v => exact Sim.of_stuck
    | chanPayload b cap cl => exact Sim.of_stuck
    | dead => exact Sim.of_stuck
  | field b t f => exact Sim.of_stuck
  | index b i => exact Sim.of_stuck

/-- A channel's payload cell, read on both sides: the buffer renamed, capacity and closed flag
equal. -/
theorem chanPayload?_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {loc loc' : Loc}
    (hl : Loc.rename π loc = some loc') :
    Sim (fun p p' => renameList π p.1.toList = some p'.1.toList ∧ p'.1.size = p.1.size
        ∧ p'.2 = p.2)
      (chanPayload? s loc) (chanPayload? s' loc') := by
  cases loc with
  | base a =>
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', ha, rfl⟩ := hl
    obtain ⟨c, c', hc, hc', hcc⟩ := h a a' ha
    obtain ⟨i⟩ := a
    obtain ⟨i'⟩ := a'
    simp only [chanPayload?, Heap.lookup, hc, hc']
    cases c with
    | chanPayload b cap cl =>
      simp only [HeapCell.rename, Option.map_eq_some_iff] at hcc
      obtain ⟨vs', hvs, rfl⟩ := hcc
      exact Sim.pure ⟨by simpa using hvs, by simpa using renameList_length hvs, rfl⟩
    | value ty v => exact Sim.of_stuck
    | mapPayload es n => exact Sim.of_stuck
    | dead => exact Sim.of_stuck
  | field b t f => exact Sim.of_stuck
  | index b i => exact Sim.of_stuck

theorem applyStrictOp_sim_lengthOf {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {typ : Option Ty} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.lengthOf typ) [v])
      (applyStrictOp ctx s' leafOf' (.lengthOf typ) [v']) := by
  simp only [applyStrictOp]
  split
  · -- a pointer to an array: the length is the type's
    cases v with
    | addr l =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨l', -, rfl⟩ := hv
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | nil =>
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | _ => exact Sim.of_stuck
  · cases v with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨vs', hvs, rfl⟩ := hv
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      simp only [hlen]
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | addr l =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨l', hl, rfl⟩ := hv
      refine Sim.bind (loadLoc_sim h hl) fun x x' hx _ => ?_
      cases x with
      | array values =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at hx
        obtain ⟨vs', hvs, rfl⟩ := hx
        have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
        simp only [hlen]
        exact Sim.pure ⟨rfl, rfl, rfl⟩
      | _ => exact Sim.of_unsupported
    | string value =>
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | slice sl =>
      obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hv
      cases hsl'
      simp only [validateSlice_renamed hsr, hsr.2.2.1]
      exact Sim.bindSame fun _ _ => Sim.pure ⟨rfl, rfl, rfl⟩
    | map m =>
      obtain ⟨mb⟩ := m
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      cases mb with
      | none =>
        simp only [renameOptLoc, Option.some.injEq] at hb
        subst hb
        exact Sim.pure ⟨rfl, rfl, rfl⟩
      | some loc =>
        simp only [renameOptLoc, Option.map_eq_some_iff] at hb
        obtain ⟨loc', hloc, rfl⟩ := hb
        simp only [Mem.mapRead]
        refine Sim.bind (R := fun r r' => r'.1.1.size = r.1.1.size)
          (Sim.bind (mapPayload?_sim h hloc) fun p p' hp _ =>
            Sim.pure (by simpa using renameEntries_length hp.1)) fun r r' hr _ => ?_
        simp only [hr]
        exact Sim.pure ⟨rfl, rfl, rfl⟩
    | chan c =>
      obtain ⟨cb⟩ := c
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      cases cb with
      | none =>
        simp only [renameOptLoc, Option.some.injEq] at hb
        subst hb
        exact Sim.pure ⟨rfl, rfl, rfl⟩
      | some loc =>
        simp only [renameOptLoc, Option.map_eq_some_iff] at hb
        obtain ⟨loc', hloc, rfl⟩ := hb
        dsimp only
        refine Sim.bind (chanPayload?_sim h hloc) fun p p' hp _ => ?_
        simp only [hp.2.1]
        exact Sim.pure ⟨rfl, rfl, rfl⟩
    | _ => exact Sim.of_unsupported

theorem applyStrictOp_sim_capacityOf {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {typ : Option Ty} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.capacityOf typ) [v])
      (applyStrictOp ctx s' leafOf' (.capacityOf typ) [v']) := by
  simp only [applyStrictOp]
  split
  · -- a pointer to an array: the length is the type's
    cases v with
    | addr l =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨l', -, rfl⟩ := hv
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | nil =>
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | _ => exact Sim.of_stuck
  · cases v with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨vs', hvs, rfl⟩ := hv
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      simp only [hlen]
      exact Sim.pure ⟨rfl, rfl, rfl⟩
    | addr l =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨l', hl, rfl⟩ := hv
      refine Sim.bind (loadLoc_sim h hl) fun x x' hx _ => ?_
      cases x with
      | array values =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at hx
        obtain ⟨vs', hvs, rfl⟩ := hx
        have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
        simp only [hlen]
        exact Sim.pure ⟨rfl, rfl, rfl⟩
      | _ => exact Sim.of_unsupported
    | slice sl =>
      obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hv
      cases hsl'
      simp only [validateSlice_renamed hsr, hsr.2.2.2]
      exact Sim.bindSame fun _ _ => Sim.pure ⟨rfl, rfl, rfl⟩
    | chan c =>
      obtain ⟨cb⟩ := c
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      cases cb with
      | none =>
        simp only [renameOptLoc, Option.some.injEq] at hb
        subst hb
        exact Sim.pure ⟨rfl, rfl, rfl⟩
      | some loc =>
        simp only [renameOptLoc, Option.map_eq_some_iff] at hb
        obtain ⟨loc', hloc, rfl⟩ := hb
        dsimp only
        refine Sim.bind (chanPayload?_sim h hloc) fun p p' hp _ => ?_
        simp only [hp.2.2]
        exact Sim.pure ⟨rfl, rfl, rfl⟩
    | _ => exact Sim.of_unsupported

/-! ## Indexing -/

/-- The same computation on both sides, when it never succeeds: its panics are its own. -/
theorem Sim.of_not_ok {α α' : Type} {R : α → α' → Prop} {x : Except Stop α}
    {x' : Except Stop α'} (hx : ∀ a, x ≠ .ok a) (hp : PanicSim x x') : Sim R x x' :=
  ⟨fun a ha => absurd ha (hx a), hp⟩

theorem indexOutOfRangePanic_sim {α α' : Type} {R : α → α' → Prop} (i : Int) (n : Nat) :
    Sim R (indexOutOfRangePanic i n : Except Stop α) (indexOutOfRangePanic i n) := by
  unfold indexOutOfRangePanic
  split <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩

/-- The element location of a slice index: the backing's renamed location at the same offset;
an index out of range is the same panic. -/
theorem sliceIndexLoc_sim {π : Renaming} {sl sl' : SliceValue}
    (hsr : SliceValue.Renamed π sl sl') (i : Int) :
    Sim (fun l l' => Loc.rename π l = some l') (sliceIndexLoc sl i) (sliceIndexLoc sl' i) := by
  have hval := validateSlice_renamed hsr
  obtain ⟨hb, ho, hl, hc⟩ := hsr
  unfold sliceIndexLoc
  rw [hval, hl, ho]
  refine Sim.bindSame fun _ _ => ?_
  refine Sim.bindSame fun k _ => ?_
  split
  · cases hsb : sl.base with
    | none => exact Sim.of_stuck
    | some b =>
      rw [hsb] at hb
      simp only [renameOptLoc, Option.map_eq_some_iff] at hb
      obtain ⟨b', hb', hb''⟩ := hb
      rw [← hb'']
      exact Sim.pure (by simp only [Loc.rename, hb', Option.map_some])
  · exact indexOutOfRangePanic_sim _ _

/-- An integer operand, both clauses. -/
theorem valueAsInt_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim Eq (valueAsInt v) (valueAsInt v') :=
  ⟨valueAsInt_ok_rename hv, PanicSim.of_noPanic (valueAsInt_noPanic v)⟩

/-- The element location an index expression addresses. -/
theorem indexTargetLoc_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {b b' i i' : GoValue} (hb : GoValue.rename π b = some b')
    (hi : GoValue.rename π i = some i') :
    Sim (fun l l' => Loc.rename π l = some l') (indexTargetLoc ctx s b i)
      (indexTargetLoc ctx s' b' i') := by
  unfold indexTargetLoc
  refine Sim.bind (valueAsInt_sim hi) fun n n' hn _ => ?_
  subst hn
  cases b with
  | slice sl =>
    obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hb
    cases hsl'
    exact sliceIndexLoc_sim hsr n
  | nil =>
    simp only [GoValue.rename, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ hx => (by cases hx), PanicSim.rfl⟩
  | addr l =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hb
    obtain ⟨l', hl, rfl⟩ := hb
    refine Sim.bind (loadLoc_sim h hl) fun x x' hx _ => ?_
    cases x with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hx
      obtain ⟨vs', hvs, rfl⟩ := hx
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      have hidx : arrayIndexNat vs'.toArray n = arrayIndexNat values n := by
        simp only [arrayIndexNat, hlen]
      simp only [hidx]
      exact Sim.bindSame fun _ _ => Sim.pure (by simp only [Loc.rename, hl, Option.map_some])
    | slice sl =>
      obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hx
      cases hsl'
      exact sliceIndexLoc_sim hsr n
    | _ => exact Sim.of_stuck
  | _ => exact Sim.of_stuck

theorem applyStrictOp_sim_indexAddr {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {b b' i i' : GoValue} (hb : GoValue.rename π b = some b')
    (hi : GoValue.rename π i = some i') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .indexAddr [b, i])
      (applyStrictOp ctx s' leafOf' .indexAddr [b', i']) := by
  simp only [applyStrictOp]
  exact Sim.bind (indexTargetLoc_sim h hb hi) fun l l' hl _ =>
    Sim.pure ⟨by simp only [GoValue.rename, hl, Option.map_some], rfl, rfl⟩

/-! ## Slicing, index reads, nil literals -/

theorem sliceFromSlice_sim {π : Renaming} {sl sl' : SliceValue}
    (hsr : SliceValue.Renamed π sl sl') (lo hi : Int) (m : Option Int) :
    Sim (fun v v' => GoValue.rename π v = some v') (sliceFromSlice sl lo hi m)
      (sliceFromSlice sl' lo hi m) := by
  have hval := validateSlice_renamed hsr
  obtain ⟨hb, ho, hl, hc⟩ := hsr
  unfold sliceFromSlice
  rw [hval, ho, hc]
  refine Sim.bindSame fun _ _ => ?_
  cases m with
  | none =>
    exact Sim.bindSame fun _ _ =>
      Sim.pure (by simp only [GoValue.rename, hb, Option.map_some])
  | some mx =>
    exact Sim.bindSame fun _ _ => Sim.bindSame fun _ _ =>
      Sim.pure (by simp only [GoValue.rename, hb, Option.map_some])

theorem sliceFromArray_sim {π : Renaming} {base base' : Loc}
    (hl : Loc.rename π base = some base') (length : Nat) (lo hi : Int) (m : Option Int) :
    Sim (fun v v' => GoValue.rename π v = some v') (sliceFromArray base length lo hi m)
      (sliceFromArray base' length lo hi m) := by
  unfold sliceFromArray
  cases m with
  | none =>
    exact Sim.bindSame fun _ _ =>
      Sim.pure (by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])
  | some mx =>
    exact Sim.bindSame fun _ _ => Sim.bindSame fun _ _ =>
      Sim.pure (by simp only [GoValue.rename, renameOptLoc, hl, Option.map_some])

/-- A slice expression: over a string, a slice, or the array or slice a pointer names. -/
theorem applySlice_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {b b' : GoValue}
    (hb : GoValue.rename π b = some b') (lo hi : Int) (m : Option Int) :
    Sim (fun r r' => GoValue.rename π r.1 = some r'.1 ∧ r.2 = s ∧ r'.2 = s')
      (applySlice ctx s b lo hi m) (applySlice ctx s' b' lo hi m) := by
  unfold applySlice
  cases b with
  | string value =>
    simp only [GoValue.rename, Option.some.injEq] at hb
    subst hb
    refine Sim.bindSame fun x hx => Sim.pure ⟨?_, rfl, rfl⟩
    -- a string slice is a string
    unfold stringSlice at hx
    simp only [bind, Except.bind] at hx
    split at hx
    · cases hx
    · split at hx
      · cases hx
      · cases hx; rfl
  | slice sl =>
    obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hb
    cases hsl'
    exact Sim.bind (sliceFromSlice_sim hsr lo hi m) fun x x' hx _ => Sim.pure ⟨hx, rfl, rfl⟩
  | nil =>
    simp only [GoValue.rename, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ hx => (by cases hx), PanicSim.rfl⟩
  | addr l =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hb
    obtain ⟨l', hl, rfl⟩ := hb
    refine Sim.bind (loadLoc_sim h hl) fun x x' hx _ => ?_
    cases x with
    | array values =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hx
      obtain ⟨vs', hvs, rfl⟩ := hx
      have hlen : vs'.toArray.size = values.size := by simpa using renameList_length hvs
      simp only [hlen]
      exact Sim.bind (sliceFromArray_sim hl values.size lo hi m) fun y y' hy _ =>
        Sim.pure ⟨hy, rfl, rfl⟩
    | slice sl =>
      obtain ⟨sl', hsl', hsr⟩ := SliceValue.renamed_of_rename hx
      cases hsl'
      exact Sim.bind (sliceFromSlice_sim hsr lo hi m) fun y y' hy _ => Sim.pure ⟨hy, rfl, rfl⟩
    | _ => exact Sim.of_stuck
  | array values => exact Sim.of_unsupported
  | _ => exact Sim.of_stuck

theorem applyStrictOp_sim_sliceExpr2 {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {b b' lo lo' hi hi' : GoValue}
    (hb : GoValue.rename π b = some b') (hlo : GoValue.rename π lo = some lo')
    (hhi : GoValue.rename π hi = some hi') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.sliceExpr false) [b, lo, hi])
      (applyStrictOp ctx s' leafOf' (.sliceExpr false) [b', lo', hi']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsInt_sim hlo) fun n n' hn _ => ?_
  subst hn
  refine Sim.bind (valueAsInt_sim hhi) fun k k' hk _ => ?_
  subst hk
  exact Sim.bind (applySlice_sim h hb n k none) fun r r' hr _ => Sim.pure hr

theorem applyStrictOp_sim_sliceExpr3 {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {leafOf leafOf' : Loc → Loc} {b b' lo lo' hi hi' mx mx' : GoValue}
    (hb : GoValue.rename π b = some b') (hlo : GoValue.rename π lo = some lo')
    (hhi : GoValue.rename π hi = some hi') (hmx : GoValue.rename π mx = some mx') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.sliceExpr true) [b, lo, hi, mx])
      (applyStrictOp ctx s' leafOf' (.sliceExpr true) [b', lo', hi', mx']) := by
  simp only [applyStrictOp]
  refine Sim.bind (valueAsInt_sim hlo) fun n n' hn _ => ?_
  subst hn
  refine Sim.bind (valueAsInt_sim hhi) fun k k' hk _ => ?_
  subst hk
  refine Sim.bind (valueAsInt_sim hmx) fun j j' hj _ => ?_
  subst hj
  exact Sim.bind (applySlice_sim h hb n k (some j)) fun r r' hr _ => Sim.pure hr

end GoLean.GoCore.Machine
