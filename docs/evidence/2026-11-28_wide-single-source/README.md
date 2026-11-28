# The wide operators' plans before and after the single-source redefinition are equal — lane core/wide-single-source-1128 (2026-11-28)

**Conclusion.** For every operator, store, choice stream and operand list, the machine's wide
plans `applyStmtOpCore.plan` and `applyStmtOp.plan` as they were on main at d103936c equal the
plans as redefined through the value forms' text (`oldCore_eq`, `oldPlan_eq`), and the value
forms' plans `applyStmtOpValueCore.plan` and `applyStmtOpValue.plan` as they were equal the
plans as they are (`oldVCore_eq`, `oldVPlan_eq`). The composed `applyStmtOp`, `applyStmtOpCore`
and `applyStmtOpValue` are their plan followed by its commit on the store, a wrapper the
redefinition did not touch, so they are equal too. `oldPlan_eq` (which uses `oldCore_eq`) and
`oldVPlan_eq` (which uses `oldVCore_eq`) depend on `propext`, `Classical.choice` and
`Quot.sound` only; the file prints those two axiom lines.

Outside the equation: `StmtOp.hasValueForm`, `applyStmtOpValue`, `storeValue`,
`storeValueInto` and `dropValue` moved from `WideValue.lean` to `Machine.lean` with their text
unchanged (compare `git show d103936c:GoLean/GoCore/WideValue.lean`); no theorem here covers
that move.

This is why the record is committed: the former text is not in the tree after the
redefinition, and the claim «the trusted interpreter's behaviour is unchanged» in the changelog
row and backlog row 66 rests on this equation as well as on the gate's fresh differential run.

**The file.** `OldPlanEq.lean` holds the four former definitions, copied from d103936c with
only their names changed (`oldCore`, `oldPlan`, `oldVCore`, `oldVPlan`), and the proofs. It is
not a module of the build and is in no gate.

**The command** (from the repo root, after `lake build GoLean` at the lane's commit):

    lake env lean docs/evidence/2026-11-28_wide-single-source/OldPlanEq.lean

It prints the two `#print axioms` lines and nothing else. To check the copies against the
former text: `git show d103936c:GoLean/GoCore/Machine.lean` (`applyStmtOpCore.plan`,
`applyStmtOp.plan`) and `git show d103936c:GoLean/GoCore/WideValue.lean`
(`applyStmtOpValueCore.plan`, `applyStmtOpValue.plan`).

**Toolchain.** Lean `leanprover/lean4:v4.35.0` (`lean-toolchain`); no Go run is involved.

**Commit.** Proved against the tree of the lane's commit (the commit that adds this file);
the former text is d103936c's.

**Provenance.** [AGENT] 2026-11-28. The redefinition is the [USER]'s direction of 2026-11-28;
proving the equation with the former text, and committing it, is [AGENT]'s.

**Cited by.** `docs/2026-10-12_release-readiness.md` row 66; `docs/changelog/9b84b590-WINDOW.md`
(train `core/wide-single-source-1128`); the docstrings of `applyStmtOpCore.plan` in
`GoLean/GoCore/Machine.lean` and the header of `GoLean/GoCore/WideValue.lean`.
