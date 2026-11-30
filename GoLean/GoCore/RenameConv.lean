import GoLean.GoCore.RenameStrictMore

/-!
# Renaming addresses: conversions

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). `convertValueToTy` — the `T(x)` conversions — and
the `convert` strict operator commute with the renaming, both clauses. A conversion reads the
resolved target type and the operand's constructor and scalar payload; where it keeps a value
that holds locations (a pointer, a slice, a struct's fields, an array normalized at its type) it
keeps it whole.

One small lemma per resolved target type, as in `RenameEq.lean`.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-- Close one case of a conversion at a resolved type and an operand constructor. -/
local macro "conv_close" : tactic => `(tactic| (repeat' first
  | exact Sim.of_stuck
  | exact Sim.of_unsupported
  | exact Sim.sameError
  | exact Sim.pure rfl
  | exact Sim.pure (by simp only [GoValue.rename, Option.map_some, *])
  | exact normalizeValueForTy_sim _ (by simp only [GoValue.rename, Option.map_some, *])
  | split))

private theorem conv_bool {π : Renaming} {ty : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .bool))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_intT {π : Renaming} {ty : Ty} {ik : IntKind} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.int ik)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_floatT {π : Renaming} {ty : Ty} {fk : FloatKind} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.float fk)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_stringT {π : Renaming} {ty : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain .string))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_arrayT {π : Renaming} {ty : Ty} {an : Nat} {ae : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.array an ae)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_sliceT {π : Renaming} {ty : Ty} {se : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.slice se)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_mapT {π : Renaming} {ty : Ty} {mk mv : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.map mk mv)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_chanT {π : Renaming} {ty : Ty} {cd : ChanDir} {ce : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.chan cd ce)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_pointerT {π : Renaming} {ty : Ty} {pe : Ty} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.pointer pe)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  cases pe <;> rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_funcT {π : Renaming} {ty : Ty} {fps frs : List Ty} {fva : Bool} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.funcType fps frs fva)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_ifaceT {π : Renaming} {ty : Ty} {iid : TypeId} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.interface iid)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_definedT {π : Renaming} {ty : Ty} {di : TypeIdx} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.defined di)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_unsupT {π : Renaming} {ty : Ty} {uf : String} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.unsupported uf)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_syncT {π : Renaming} {ty : Ty} {sk : GoCore.SyncKind} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.plain (.sync sk)))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_structB {π : Renaming} {ty : Ty} {sn : TypeId} {sfs : Array FieldDef} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.struct sn sfs))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_ifaceDeclB {π : Renaming} {ty : Ty} {dn : TypeId} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.interfaceDecl dn))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

private theorem conv_opaqueB {π : Renaming} {ty : Ty} {on : TypeId} {ofe : String} {v v' : GoValue}
    (hres : ctx.types.resolve ctx.types.size ty = .ok (.opaque on ofe))
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  unfold convertValueToTy
  simp only [hres]
  rename_cases v hv <;> (try simp only []) <;> conv_close

/-- **A conversion commutes with the renaming.** -/
theorem convertValueToTy_sim {π : Renaming} (ty : Ty) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    Sim (fun w w' => GoValue.rename π w = some w') (convertValueToTy ctx ty v)
      (convertValueToTy ctx ty v') := by
  cases hres : ctx.types.resolve ctx.types.size ty with
  | error e =>
    unfold convertValueToTy
    simp only [hres]
    exact Sim.sameError
  | ok body =>
    cases body with
    | plain t =>
      cases t with
      | bool => exact conv_bool hres hv
      | int ik => exact conv_intT hres hv
      | float fk => exact conv_floatT hres hv
      | string => exact conv_stringT hres hv
      | array an ae => exact conv_arrayT hres hv
      | slice se => exact conv_sliceT hres hv
      | map mk mv => exact conv_mapT hres hv
      | chan cd ce => exact conv_chanT hres hv
      | pointer pe => exact conv_pointerT hres hv
      | funcType fps frs fva => exact conv_funcT hres hv
      | interface iid => exact conv_ifaceT hres hv
      | defined di => exact conv_definedT hres hv
      | unsupported uf => exact conv_unsupT hres hv
      | sync sk => exact conv_syncT hres hv
    | struct sn sfs => exact conv_structB hres hv
    | interfaceDecl dn => exact conv_ifaceDeclB hres hv
    | «opaque» on ofe => exact conv_opaqueB hres hv

theorem applyStrictOp_sim_convert {π : Renaming} {s s' : Store} {leafOf leafOf' : Loc → Loc}
    {ty : Ty} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.convert ty) [v])
      (applyStrictOp ctx s' leafOf' (.convert ty) [v']) := by
  simp only [applyStrictOp]
  exact Sim.bind (convertValueToTy_sim ty hv) fun w w' hw _ => Sim.pure ⟨hw, rfl, rfl⟩

end GoLean.GoCore.Machine
