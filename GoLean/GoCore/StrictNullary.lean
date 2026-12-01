import GoLean.GoCore.StepFnFacts

/-!
# A strict operator applied to no operand never panics

[AGENT lane core/strict-nullary-1201], 2026-12-01 (the raft-proofs session's request, relayed;
the [USER]'s go-ahead the same day). `applyStrictOp_nil_noPanic`: at an EMPTY operand list every
strict operator answers a value or refuses — it never raises a Go panic. The operators that take
no operand are the literals (`floatLit`, `defaultValueOf`, `nilLit`, and `structLit`, `arrayLit`,
`funcValOf` at no element); every other operator refuses an empty list as an arity error. So the
`.evalE` arm of the step that applies an operand-free strict expression never takes its panic
branch, and `evalE_strict_nullary` / `evalE_strict_nullary_error` (`Equations.lean`) are the
whole of that arm.

Beneath it, for any arguments: `TypeEnv.resolve_noPanic`, `buildStructValue_noPanic`,
`buildArrayValue_noPanic`, and the loop rule `NoPanic.forIn_list`.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- A loop whose body never panics never panics. -/
theorem NoPanic.forIn_list {α β : Type} {f : α → β → Except Stop (ForInStep β)}
    (hf : ∀ a b, NoPanic (f a b)) : ∀ (l : List α) (b : β), NoPanic (forIn l b f)
  | [], b => NoPanic.pure b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine NoPanic.bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact NoPanic.pure b'
    | yield b' => exact NoPanic.forIn_list hf l b'

theorem TypeEnv.resolve_noPanic (types : TypeEnv) :
    ∀ (bound : Nat) (ty : Ty), NoPanic (TypeEnv.resolve types bound ty)
  | bound, ty => by
    unfold TypeEnv.resolve
    split
    · split
      · exact NoPanic.unsupported _
      · rename_i bound'
        split
        · exact NoPanic.unsupported _
        · exact NoPanic.pure _
        · exact TypeEnv.resolve_noPanic types bound' _
        · exact NoPanic.pure _
        · exact NoPanic.pure _
    · exact NoPanic.pure _

theorem buildStructFields_noPanic :
    ∀ (fields : List FieldDef) (vs : List GoValue), NoPanic (buildStructFields ctx fields vs)
  | [], [] => by simp only [buildStructFields]; exact NoPanic.pure _
  | f :: fs, v :: vs => by
    simp only [buildStructFields]
    refine NoPanic.bind (normalizeValueForTy_noPanic _ _) fun _ => ?_
    exact NoPanic.bind (buildStructFields_noPanic fs vs) fun _ => NoPanic.pure _
  | [], _ :: _ => by simp only [buildStructFields]; exact NoPanic.internal _
  | _ :: _, [] => by simp only [buildStructFields]; exact NoPanic.internal _

/-- A struct literal never panics: it answers or refuses. -/
theorem buildStructValue_noPanic (ty : Ty) (args : Array GoValue) :
    NoPanic (buildStructValue ctx ty args) := by
  unfold buildStructValue
  have hres := TypeEnv.resolve_noPanic ctx.types ctx.types.size ty
  cases hr : ctx.types.resolve ctx.types.size ty with
  | error e =>
    intro m hm
    cases hm
    exact hres m hr
  | ok body =>
    cases body with
    | struct name fields =>
      dsimp only
      split
      · exact NoPanic.bind (NoPanic.stuck _) fun _ =>
          NoPanic.map _ (buildStructFields_noPanic _ _)
      · exact NoPanic.map _ (buildStructFields_noPanic _ _)
    | interfaceDecl name => exact NoPanic.unsupported _
    | «opaque» name feature => exact NoPanic.unsupported _
    | plain t => cases t <;> exact NoPanic.unsupported _

/-- An array literal never panics: it answers or refuses. -/
theorem buildArrayValue_noPanic (n : Nat) (elem : Ty) (args : Array (Int × GoValue)) :
    NoPanic (buildArrayValue ctx n elem args) := by
  unfold buildArrayValue
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine NoPanic.bind (NoPanic.forIn_list (fun _ _ =>
    NoPanic.bind (defaultValue_noPanic _) fun _ => NoPanic.pure _) _ _) fun values => ?_
  rw [← Array.forIn_toList]
  refine NoPanic.bind (NoPanic.forIn_list (fun a b => ?_) _ _) fun _ => NoPanic.pure _
  obtain ⟨key, value⟩ := a
  dsimp only
  split
  · exact NoPanic.stuck _
  · split
    · exact NoPanic.stuck _
    · split
      · exact NoPanic.bind (normalizeValueForTy_noPanic _ _) fun _ => NoPanic.pure _
      · exact NoPanic.stuck _

/-- **A strict operator applied to no operand never panics.** -/
theorem applyStrictOp_nil_noPanic (s : Store) (leafOf : Loc → Loc) (op : StrictOp) :
    NoPanic (applyStrictOp ctx s leafOf op []) := by
  cases op with
  | floatLit num den kind =>
    simp only [applyStrictOp]
    split
    · exact NoPanic.stuck _
    · exact NoPanic.pure _
  | defaultValueOf ty =>
    simp only [applyStrictOp]
    exact NoPanic.bind (defaultValue_noPanic _) fun _ => NoPanic.pure _
  | nilLit typ =>
    simp only [applyStrictOp]
    repeat' first
      | exact NoPanic.pure _
      | exact NoPanic.stuck _
      | exact NoPanic.unsupported _
      | exact NoPanic.bind (defaultValue_noPanic _) fun _ => NoPanic.pure _
      | split
  | structLit ty =>
    simp only [applyStrictOp]
    exact NoPanic.bind (buildStructValue_noPanic _ _) fun _ => NoPanic.pure _
  | arrayLit n elem keys =>
    simp only [applyStrictOp]
    split
    · exact NoPanic.bind (NoPanic.stuck _) fun _ =>
        NoPanic.bind (buildArrayValue_noPanic _ _ _) fun _ => NoPanic.pure _
    · exact NoPanic.bind (buildArrayValue_noPanic _ _ _) fun _ => NoPanic.pure _
  | funcValOf fid => simp only [applyStrictOp]; exact NoPanic.pure _
  | _ => first
    | exact NoPanic.stuck _
    | exact NoPanic.internal _
    | (simp only [applyStrictOp]; first | exact NoPanic.stuck _ | exact NoPanic.internal _)

end GoLean.GoCore.Machine
