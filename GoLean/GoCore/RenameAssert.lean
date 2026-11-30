import GoLean.GoCore.RenameConv

/-!
# Renaming addresses: type assertion

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). The `typeAssert` strict operator commutes with
the renaming, both clauses. Its panic text is built from the asserted value — the place the
customer flagged — and it is the same text on both sides: the text names the value's DYNAMIC
TYPE, never its payload.

A NAMED OBSERVATION, not a dependence in this operator: `dynamicTypeNameForMessage` renders a
value that is neither `nil` nor an interface box with `repr`, which would print an address. In
`typeAssert` that arm is unreachable — `typeAssertValue` refuses such an operand as
`unsupported` before any text is built — so the statement below needs no exclusion. Any other
caller of `dynamicTypeNameForMessage` has to be checked where it is reached.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- The assertion's panic text does not read an interface box's payload. -/
theorem typeAssertPanicMessage_payload (d : Ty) (x y : GoValue) (target : Ty)
    (source : Option Ty) (missing : Option String) :
    typeAssertPanicMessage ctx (.interface d x) target source missing
      = typeAssertPanicMessage ctx (.interface d y) target source missing := by
  unfold typeAssertPanicMessage
  cases d <;> cases target <;> rfl

/-- The assertion's value and verdict, both clauses. -/
theorem typeAssertValue_sim {π : Renaming} {v v' : GoValue} (target : Ty)
    (hv : GoValue.rename π v = some v') :
    Sim (fun r r' => GoValue.rename π r.1 = some r'.1 ∧ r'.2 = r.2)
      (typeAssertValue ctx v target) (typeAssertValue ctx v' target) := by
  unfold typeAssertValue
  refine Sim.bindSame fun failed hf => ?_
  have hfailed := defaultValue_rename π hf
  cases v with
  | nil =>
    simp only [GoValue.rename, Option.some.injEq] at hv
    subst hv
    exact Sim.pure ⟨hfailed, rfl⟩
  | interface d inner =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨inner', hin, rfl⟩ := hv
    cases target <;> simp only [] <;>
      repeat' first
        | exact Sim.pure ⟨hfailed, rfl⟩
        | exact Sim.pure ⟨hin, rfl⟩
        | exact Sim.pure ⟨by simp only [GoValue.rename, hin, Option.map_some], rfl⟩
        | (refine Sim.bindSame fun _ _ => ?_)
        | split
  | _ => exact Sim.of_unsupported

theorem applyStrictOp_sim_typeAssert {π : Renaming} {s s' : Store}
    {leafOf leafOf' : Loc → Loc} {target : Ty} {source : Option Ty} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.typeAssert target source) [v])
      (applyStrictOp ctx s' leafOf' (.typeAssert target source) [v']) := by
  simp only [applyStrictOp]
  refine Sim.bind (typeAssertValue_sim target hv) fun r r' hr hrun => ?_
  obtain ⟨hr1, hr2⟩ := hr
  rw [hr2]
  split
  · exact Sim.pure ⟨hr1, rfl, rfl⟩
  · -- the assertion fails: the operand is `nil` or a box, and the text names its dynamic type
    cases v with
    | nil =>
      simp only [GoValue.rename, Option.some.injEq] at hv
      subst hv
      cases target <;> exact Sim.bindSame fun _ _ => Sim.bindSame fun _ _ => Sim.sameError
    | interface d inner =>
      simp only [GoValue.rename, Option.map_eq_some_iff] at hv
      obtain ⟨inner', hin, rfl⟩ := hv
      simp only [typeAssertPanicMessage_payload d inner inner']
      cases target <;> exact Sim.bindSame fun _ _ => Sim.bindSame fun _ _ => Sim.sameError
    | _ =>
      exact absurd hrun (by
        unfold typeAssertValue
        cases defaultValue ctx target <;> simp [bind, Except.bind, unsupported_def])

end GoLean.GoCore.Machine
