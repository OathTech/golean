import GoLean.GoCore.Machine
import GoLean.GoCore.StateWf
import GoLean.GoCore.StepFnFacts

/-!
# The wide operators' VALUE forms (raft-proofs' request of 2026-11-27)

[AGENT] lane core/wide-value-1127, 2026-11-27, on the [USER] approval of the same day (the
request is the raft-proofs session's: its next lifting layer takes a local whose address is
never taken out of the store, so a wide operator's target may have no cell to store into).
Single-sourced 2026-11-28 ([USER] direction, backlog row 66, lane core/wide-single-source-1128).

Seven wide-operator arms take their TARGET as an address operand and end by storing a computed
value into it: `allocNew`, `makeSlice`, `makeMap`, `makeChan`, `copySlice` (the count),
`appendSlice` (in place and spilling) and `randIntn` in its targeted form. None uses the target
for anything but that last store, and none reads the target's current value (`append` takes the
slice as its own operand). Each arm is stated WITHOUT the store, in `Machine.lean`:

* `applyStmtOpValue.plan` — the validate phase on the operands MINUS the target, returning a
  commit that performs the operator's own writes (the backing array's or payload's allocation,
  the in-place element writes) and returns the VALUE the machine stores into the target, with
  the store after those writes, the choice stream, the picks and the trace so far;
* `storeValue` — the store that was left out, on one result: `Mem.store` of that value into the
  target, its trace appended; `storeValueInto` is `storeValue` after a commit;
* `applyStmtOp_plan_eq_value` (here) — the machine's own `applyStmtOp.plan` at a target that IS
  an address equals the value plan followed by `storeValueInto`; `applyStmtOp_eq_value` is the
  un-split form.

THE MACHINE RUNS THIS TEXT. There is one text per operator, `applyStmtOpValueCore.planWith` and
`applyStmtOpValue.planWith`, parameterised by a check that runs where the arm examines its
target. The value form is that text with no check (`pure ()`). The machine's arm
(`applyStmtOpCore.plan`, `applyStmtOp.plan`) is that text with the target's `valueAsLoc` as the
check, followed by the store into the target (`applyStmtOpCore.targeted`,
`applyStmtOp.targeted`). So the equations below are short: an address passes its check, and the
store commutes with the lift beside the stream. Before 2026-11-28 the value forms were a second
text beside the machine's, tied to it by these equations; the plans are the same functions as
then (`docs/evidence/2026-11-28_wide-single-source/`).

What the equation does NOT say. (1) It is stated for a target `.addr loc`. The machine checks
its target with `valueAsLoc` inside the validate phase, at a position that differs per arm (a
nil target is the nil-dereference panic, any other non-address is `stuck`); with the target an
address the check cannot fail, and the value form has no target to check. (2) «The value» is
the OPERAND of the final `Mem.store`, which normalizes at the target cell's declared type and
can refuse; a consumer holding the value outside a cell applies `normalizeValueForTy` at the
variable's type itself. (3) The operators with no target — `mapAssign`, `mapDelete`,
`clearMap`, `clearSlice`, `sortSlice`, `print` — have no value form: `applyStmtOpValue.plan`
refuses them by name (`applyStmtOpValue_plan_of_not_hasValueForm`), and `StmtOp.hasValueForm`
says which are covered. (4) `randIntn` has two machine forms, with a target (`[target, bound]`)
and without (`[bound]`, the draw discarded). The value form's operand list `[bound]` is the
targeted list minus its target AND the untargeted list as it is; it makes the draw — the
machine's, with the same stream and pick record in both forms — and returns the pick. The
targeted form is `applyStmtOp_plan_eq_value`'s; the untargeted one is the value form with the
value dropped (`applyStmtOp_plan_randIntn_untargeted`); which case a statement is in is read
off its lowering (`stmtPlan_targets`). (5) Nothing here concerns the stores that are not a wide
operator's: a channel receive's targets, a select's, a try-lock's result, an atomic's, a call's
results — those deliver through `enterRecvTargets` / the `tgtOpK` spine / `storeTarget` with the
value explicit in the configuration, and the comma-ok forms are `applyRhsOp`'s, which already
returns values.

What holds of the value forms standing alone — that a successful machine apply had an address
for its target, their strictness and no-panic commits, `NoDead`, the effect on the store (the
value's shape, the frame, well-formedness), agreement under table slices, and the `stepFn`
equations at the apply position — is `WideValueFacts.lean`.
-/

namespace GoLean.GoCore.Machine
open GoLean
variable {ctx : ProgramCtx}

/-! ## The equation: the machine's plan at an address target is the value plan, then the store

Since 2026-11-28 the machine's seven targeted arms ARE the value forms' text run with the
target's check and followed by the store (`applyStmtOpCore.targeted`, `applyStmtOp.targeted`),
so each equation is: an address passes its check (`targetCheck`), and the store commutes with
the lift beside the stream (`storeValueInto_valueWithStream`). -/

/-- A stream-free targeted head: the machine's plan is the core's, lifted; the core's is the
value form's with the store; the store commutes with the lift. -/
theorem applyStmtOp_plan_eq_value_of_core {s : Store} {choices : Choices} {op : StmtOp} {nt : Nat}
    {loc : Loc} {vs : List GoValue} (hop : ∀ e, op ≠ .appendSlice e) (hri : op ≠ .randIntn)
    (hcore : applyStmtOpCore.plan ctx s op (.addr loc :: vs)
      = applyStmtOpCore.targeted ctx (.addr loc)
          (applyStmtOpValueCore.planWith ctx (pure ()) s op vs))
    (hval : applyStmtOpValue.plan ctx s choices op nt vs
      = applyStmtOpValueCore.planWith ctx (pure ()) s op vs
          >>= fun c => pure (Commit.valueWithStream choices [] c)) :
    applyStmtOp.plan ctx s choices op nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices op nt vs := by
  rw [applyStmtOp_plan_eq_core hop hri, hcore, hval, applyStmtOpCore.targeted_of_loc (loc := loc) rfl]
  cases applyStmtOpValueCore.planWith ctx (pure ()) s op vs with
  | error e => rfl
  | ok c => exact congrArg Except.ok (storeValueInto_valueWithStream loc _ _ c).symm

local macro "wv_core" : tactic => `(tactic|
  exact applyStmtOp_plan_eq_value_of_core (by intro e h; cases h) (by intro h; cases h) rfl rfl)

theorem applyStmtOp_plan_eq_value_allocNew {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} {typ : Ty} :
    applyStmtOp.plan ctx s choices (.allocNew typ) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.allocNew typ) nt vs := by
  wv_core

theorem applyStmtOp_plan_eq_value_makeMap {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} {hasSpace : Bool} :
    applyStmtOp.plan ctx s choices (.makeMap hasSpace) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.makeMap hasSpace) nt vs := by
  wv_core

theorem applyStmtOp_plan_eq_value_makeSlice {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} {elem : Ty} {hasCap : Bool} :
    applyStmtOp.plan ctx s choices (.makeSlice elem hasCap) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.makeSlice elem hasCap) nt vs := by
  wv_core

theorem applyStmtOp_plan_eq_value_makeChan {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} {elem : Ty} {hasCap : Bool} :
    applyStmtOp.plan ctx s choices (.makeChan elem hasCap) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.makeChan elem hasCap) nt vs := by
  wv_core

theorem applyStmtOp_plan_eq_value_copySlice {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue}  :
    applyStmtOp.plan ctx s choices (.copySlice) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.copySlice) nt vs := by
  wv_core

theorem applyStmtOp_plan_eq_value_appendSlice {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} {elem : Ty} :
    applyStmtOp.plan ctx s choices (.appendSlice elem) nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices (.appendSlice elem) nt vs := by
  unfold applyStmtOp.plan
  exact applyStmtOp.targeted_of_loc (loc := loc) rfl _

theorem applyStmtOp_plan_eq_value_randIntn {s : Store} {choices : Choices} {nt : Nat} {loc : Loc}
    {vs : List GoValue} :
    applyStmtOp.plan ctx s choices .randIntn nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices .randIntn nt vs := by
  unfold applyStmtOp.plan
  rcases vs with _ | ⟨v, rest⟩
  · exact applyStmtOp.targeted_of_loc (loc := loc) rfl _
  · exact applyStmtOp.targeted_of_loc (loc := loc) rfl _

/-- **The machine's wide operator at an address target is its value form, then the store.**
For each of the seven targeted operators (`StmtOp.hasValueForm`): the validate phase of
`applyStmtOp.plan` on `.addr loc :: vs` is `applyStmtOpValue.plan`'s on `vs` — the same
refusals and panics in the same order, the same consultations of the choice stream — and its
commit is the value form's commit followed by `Mem.store` of the returned value into `loc`,
the store's trace appended (`storeValueInto`). -/
theorem applyStmtOp_plan_eq_value {s : Store} {choices : Choices} {op : StmtOp} {nt : Nat}
    {loc : Loc} {vs : List GoValue} (h : op.hasValueForm = true) :
    applyStmtOp.plan ctx s choices op nt (.addr loc :: vs)
      = storeValueInto ctx loc <$> applyStmtOpValue.plan ctx s choices op nt vs := by
  cases op with
  | allocNew typ => exact applyStmtOp_plan_eq_value_allocNew
  | makeSlice elem hasCap => exact applyStmtOp_plan_eq_value_makeSlice
  | makeMap hasSpace => exact applyStmtOp_plan_eq_value_makeMap
  | makeChan elem hasCap => exact applyStmtOp_plan_eq_value_makeChan
  | copySlice => exact applyStmtOp_plan_eq_value_copySlice
  | appendSlice elem => exact applyStmtOp_plan_eq_value_appendSlice
  | randIntn => exact applyStmtOp_plan_eq_value_randIntn
  | _ => cases h

/-- The un-split form: the machine's wide apply at an address target is the value form's apply,
then the store of its value into the target. -/
theorem applyStmtOp_eq_value {s : Store} {choices : Choices} {op : StmtOp} {nt : Nat}
    {loc : Loc} {vs : List GoValue} (h : op.hasValueForm = true) :
    applyStmtOp ctx s choices op nt (.addr loc :: vs)
      = applyStmtOpValue ctx s choices op nt vs >>= storeValue ctx loc := by
  unfold applyStmtOp applyStmtOpValue
  rw [applyStmtOp_plan_eq_value h]
  cases applyStmtOpValue.plan ctx s choices op nt vs with
  | error e => rfl
  | ok c => rfl

/-! ## The other cases: no target

A wide statement has at most one target (`stmtPlan_targets`). With one, the equations above
apply. With none, either the operator computes no value at all (`StmtOp.hasValueForm = false`:
the value form refuses, `applyStmtOpValue_plan_of_not_hasValueForm`), or it is `randIntn`
whose draw is discarded: the machine's untargeted form is the value form with the value
dropped (`applyStmtOp_plan_randIntn_untargeted`). -/

/-- A one-operand `randIntn` whose operand is not an `int` bound: the machine reads it as a
target with nothing after it, the value form as a malformed bound — the same refusal. -/
local macro "wv_untargeted_refused" : tactic => `(tactic| (
  show applyStmtOp.targeted ctx _ (.error _) = dropValue <$> .error _
  rfl))

/-- **`randIntn` without a target** is the value form with the pick dropped: the same refusals,
the same draw from the stream, the same pick record, the store untouched. -/
theorem applyStmtOp_plan_randIntn_untargeted {s : Store} {choices : Choices} {nt : Nat}
    {v : GoValue} :
    applyStmtOp.plan ctx s choices .randIntn nt [v]
      = dropValue <$> applyStmtOpValue.plan ctx s choices .randIntn nt [v] := by
  unfold applyStmtOp.plan
  cases v with
  | int n k => cases k <;> first | rfl | wv_untargeted_refused
  | _ => wv_untargeted_refused

/-- The un-split form: the machine's untargeted `randIntn` is the value form's apply with the
value dropped. -/
theorem applyStmtOp_randIntn_untargeted {s : Store} {choices : Choices} {nt : Nat}
    {v : GoValue} :
    applyStmtOp ctx s choices .randIntn nt [v]
      = (fun r => r.2) <$> applyStmtOpValue ctx s choices .randIntn nt [v] := by
  unfold applyStmtOp applyStmtOpValue
  rw [applyStmtOp_plan_randIntn_untargeted]
  cases applyStmtOpValue.plan ctx s choices .randIntn nt [v] with
  | error e => rfl
  | ok c => rfl

/-- An operator that stores into no target has no value form: the value plan refuses, by name. -/
theorem applyStmtOpValue_plan_of_not_hasValueForm {s : Store} {choices : Choices} {op : StmtOp}
    {nt : Nat} {vs : List GoValue} (h : op.hasValueForm = false) :
    ∃ msg, applyStmtOpValue.plan ctx s choices op nt vs = .error (.stuck msg) := by
  cases op <;> first
    | exact ⟨_, by simp only [applyStmtOpValue.plan, applyStmtOpValue.planWith, applyStmtOpValueCore.planWith]; rfl⟩
    | cases h

/-- **What the lowering hands a wide operator**: at most one target, first in the operand list;
one exactly when the statement has a target, and then the operator has a value form. So a
consumer reads the case — targeted, untargeted `randIntn`, or no value — off the statement. -/
theorem stmtPlan_targets {stmt : Stmt} {op : StmtOp} {nt : Nat} {es : List Expr}
    (h : stmtPlan stmt = some (op, nt, es)) :
    (nt = 0 ∨ nt = 1)
      ∧ (nt = 1 → op.hasValueForm = true ∧ ∃ te rest, es = te :: rest)
      ∧ (nt = 0 → op.hasValueForm = true → op = .randIntn ∧ ∃ n, es = [n]) := by
  cases stmt <;> simp only [stmtPlan, reduceCtorEq] at h
  all_goals (try simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h)
  all_goals first
    | (obtain ⟨te, (_ : assigneeExpr _ = some te), h1, h2, h3⟩ := h
       subst h1 h2 h3
       simp [StmtOp.hasValueForm])
    | (obtain ⟨h1, h2, h3⟩ := h
       subst h1 h2 h3
       simp [StmtOp.hasValueForm])
    | skip
  case randIntn t n =>
    cases t with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [StmtOp.hasValueForm]
    | some target =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨te, _, h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [StmtOp.hasValueForm]
  case print nl args =>
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [StmtOp.hasValueForm]

end GoLean.GoCore.Machine
