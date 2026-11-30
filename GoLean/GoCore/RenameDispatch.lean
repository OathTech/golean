import GoLean.GoCore.RenameSync

/-!
# Renaming addresses: call resolution

[AGENT lane core/symbolic-resolve-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). The RESOLUTION half of a frame entry — what
function a call lands in and with which arguments, before any cell is allocated — commutes with
the renaming, both clauses: dynamic dispatch through an interface (`dynamicDispatch?`), a
promoted method expression (`promotedCallee`), and the receiver walk beneath both
(`receiverAt`). The store is only read: the renaming is unchanged and no store is returned.

The same function is selected on both sides and the adjusted arguments are the left ones renamed
(`Dispatched.rename`). The frame entry's panic-text choice reads the arguments, and reads only a
NIL payload's dynamic type: `nilValueMethodText?`, `nilValueMethodWidth` and `entryPanicText` are
EQUAL on renamed arguments.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## The receiver walk -/

/-- A walk cursor renamed: the value in hand, or the cell reached. -/
def WalkCursor.Renamed (π : Renaming) : WalkCursor → WalkCursor → Prop
  | .val v, .val v' => GoValue.rename π v = some v'
  | .cell l, .cell l' => Loc.rename π l = some l'
  | _, _ => False

theorem structFieldValue_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v')
    (tid : TypeId) (f : String) :
    Sim (fun w w' => GoValue.rename π w = some w') (structFieldValue ctx v tid f)
      (structFieldValue ctx v' tid f) := by
  cases v with
  | struct actual fields =>
    simp only [GoValue.rename, Option.map_eq_some_iff] at hv
    obtain ⟨fs', hfs, rfl⟩ := hv
    simp only [structFieldValue]
    have hrel := StructFields.lookup_rename hfs f
    split
    · exact Sim.of_stuck
    · cases hlk : StructFields.lookup fields f with
      | none => exact Sim.of_stuck
      | some w =>
        rw [hlk] at hrel
        cases hlk' : StructFields.lookup fs'.toArray f with
        | none => rw [hlk'] at hrel; exact hrel.elim
        | some w' => rw [hlk'] at hrel; exact Sim.pure hrel
  | _ => exact Sim.of_stuck

theorem promotionHop_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {cur cur' : WalkCursor} (hc : WalkCursor.Renamed π cur cur') (hop : PromotionHop) :
    Sim (fun r r' => WalkCursor.Renamed π r.1 r'.1) (promotionHop ctx s cur hop)
      (promotionHop ctx s' cur' hop) := by
  have hcell : ∀ {l l' : Loc}, Loc.rename π l = some l' →
      Sim (fun r r' => WalkCursor.Renamed π r.1 r'.1)
        (do
          let fl := Loc.field l hop.owner hop.field
          if hop.ptr then
            let (pv, tr) ← Mem.load ctx s fl
            return (WalkCursor.val pv, tr)
          else
            return (WalkCursor.cell fl, []))
        (do
          let fl := Loc.field l' hop.owner hop.field
          if hop.ptr then
            let (pv, tr) ← Mem.load ctx s' fl
            return (WalkCursor.val pv, tr)
          else
            return (WalkCursor.cell fl, [])) := by
    intro l l' hl
    have hfl : Loc.rename π (Loc.field l hop.owner hop.field)
        = some (Loc.field l' hop.owner hop.field) := by
      simp only [Loc.rename, hl, Option.map_some]
    dsimp only
    split
    · exact Sim.bind (Mem.load_sim h hfl) fun r r' hr _ => Sim.pure hr
    · exact Sim.pure hfl
  cases cur with
  | cell l =>
    cases cur' with
    | cell l' => simp only [promotionHop]; exact hcell hc
    | val v' => exact hc.elim
  | val v =>
    cases cur' with
    | cell l' => exact hc.elim
    | val v' =>
      have hv : GoValue.rename π v = some v' := hc
      cases v with
      | struct tid fields =>
        obtain ⟨fs', hfs, rfl⟩ : ∃ fs', renameFields π fields.toList = some fs'
            ∧ v' = .struct tid fs'.toArray := by
          simp only [GoValue.rename, Option.map_eq_some_iff] at hv
          obtain ⟨fs', hfs, rfl⟩ := hv
          exact ⟨fs', hfs, rfl⟩
        simp only [promotionHop]
        exact Sim.bind (structFieldValue_sim hv hop.owner hop.field) fun w w' hw _ => Sim.pure hw
      | addr l =>
        simp only [GoValue.rename, Option.map_eq_some_iff] at hv
        obtain ⟨l', hl, rfl⟩ := hv
        simp only [promotionHop]
        exact hcell hl
      | nil =>
        simp only [GoValue.rename, Option.some.injEq] at hv
        subst hv
        simp only [promotionHop]
        exact Sim.sameError
      | _ => simp only [promotionHop]; exact Sim.of_stuck

theorem promotionWalk_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') :
    ∀ (hops : List PromotionHop) {cur cur' : WalkCursor}, WalkCursor.Renamed π cur cur' →
      Sim (fun r r' => WalkCursor.Renamed π r.1 r'.1) (promotionWalk ctx s cur hops)
        (promotionWalk ctx s' cur' hops)
  | [], cur, cur', hc => by
    simp only [promotionWalk]
    exact Sim.pure hc
  | hop :: hops, cur, cur', hc => by
    simp only [promotionWalk]
    refine Sim.bind (promotionHop_sim h hc hop) fun r r' hr _ => ?_
    exact Sim.bind (promotionWalk_sim h hops hr) fun r₂ r₂' hr₂ _ => Sim.pure hr₂

/-- **The receiver at the end of a resolution's path**, both clauses: the receiver renamed; a
nil dereference on the way is the same panic. -/
theorem receiverAt_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    {root root' : GoValue} (hr : GoValue.rename π root = some root')
    (path : Array PromotionHop) (adjust : PromotionAdjust) :
    Sim (fun r r' => GoValue.rename π r.1 = some r'.1) (receiverAt ctx s root path adjust)
      (receiverAt ctx s' root' path adjust) := by
  unfold receiverAt
  refine Sim.bind (promotionWalk_sim h path.toList (cur := .val root) (cur' := .val root') hr)
    fun r r' hc _ => ?_
  obtain ⟨cur, tr⟩ := r
  obtain ⟨cur', tr'⟩ := r'
  dsimp only at hc ⊢
  cases cur with
  | cell l =>
    cases cur' with
    | val v' => exact hc.elim
    | cell l' =>
      have hl : Loc.rename π l = some l' := hc
      cases adjust with
      | asIs => exact Sim.bind (Mem.load_sim h hl) fun x x' hx _ => Sim.pure hx
      | deref => exact Sim.of_stuck
      | addr => exact Sim.pure (by simp only [GoValue.rename, hl, Option.map_some])
  | val v =>
    cases cur' with
    | cell l' => exact hc.elim
    | val v' =>
      have hv : GoValue.rename π v = some v' := hc
      cases adjust with
      | asIs => exact Sim.pure hv
      | addr => exact Sim.of_stuck
      | deref =>
        cases v with
        | addr l =>
          simp only [GoValue.rename, Option.map_eq_some_iff] at hv
          obtain ⟨l', hl, rfl⟩ := hv
          exact Sim.bind (Mem.load_sim h hl) fun x x' hx _ => Sim.pure hx
        | nil =>
          simp only [GoValue.rename, Option.some.injEq] at hv
          subst hv
          exact Sim.sameError
        | _ => exact Sim.of_stuck

/-- The receiver's retag at a method's receiver type commutes with the renaming. -/
theorem receiverRetag_rename {π : Renaming} (f : Func) (adjust : PromotionAdjust)
    {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    GoValue.rename π (receiverRetag ctx f adjust v) = some (receiverRetag ctx f adjust v') := by
  unfold receiverRetag
  split
  · exact derefRetag_rename _ hv
  · exact hv

/-! ## Dispatch -/

/-- A resolved callee renamed: the same function, the argument values renamed. -/
def Dispatched.rename (π : Renaming) : Dispatched → Option Dispatched
  | .target f args => (renameList π args.toList).map fun a => .target f a.toArray
  | .again fid args => (renameList π args.toList).map fun a => .again fid a.toArray

/-- An optional resolved callee on the two sides: none on both, or the left one renamed. -/
def DispatchRel (π : Renaming) : Option Dispatched → Option Dispatched → Prop
  | none, none => True
  | some d, some d' => Dispatched.rename π d = some d'
  | _, _ => False

/-- A refusal on the left: no clause applies. -/
theorem Sim.of_refusal {α α' : Type} {R : α → α' → Prop} {x' : Except Stop α'} {e : Stop}
    (he : ∀ m, e ≠ Stop.panic m) : Sim R (.error e : Except Stop α) x' :=
  ⟨fun _ h => (by cases h), fun m h => absurd (Except.error.inj h) (he m)⟩

theorem dispatched_set_rename {π : Renaming} {args args' : Array GoValue}
    (hargs : renameList π args.toList = some args'.toList) {v v' : GoValue}
    (hv : GoValue.rename π v = some v') :
    renameList π (args.set! 0 v).toList = some (args'.set! 0 v').toList :=
  ArrRel.setIfInBounds (π := π) hargs 0 hv

/-- **Dynamic dispatch commutes with the renaming**: the same method body is selected, the
receiver is the left receiver renamed, and a nil receiver is the same panic. -/
theorem dynamicDispatch?_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (func : Func) {args args' : Array GoValue}
    (hargs : renameList π args.toList = some args'.toList) :
    Sim (fun r r' => DispatchRel π r.1 r'.1) (dynamicDispatch? ctx s func args)
      (dynamicDispatch? ctx s' func args') := by
  unfold dynamicDispatch?
  cases hm : methodInfoByFuncId? ctx func.id with
  | none => exact Sim.pure trivial
  | some method =>
    dsimp only
    cases hi : methodRecvInterfaceName? method with
    | none => exact Sim.pure trivial
    | some iname =>
      dsimp only
      cases h0 : args[0]? with
      | none =>
        have : args'[0]? = none := by
          have hlen : args'.size = args.size := by simpa using renameList_length hargs
          simp only [Array.getElem?_eq_none_iff] at h0 ⊢
          omega
        rw [this]
        exact Sim.pure trivial
      | some v =>
        obtain ⟨v', h0', hv⟩ := renameList_getElem? hargs 0 v (by simpa using h0)
        have : args'[0]? = some v' := by simpa using h0'
        rw [this]
        cases v with
        | interface dynTy inner =>
          simp only [GoValue.rename, Option.map_eq_some_iff] at hv
          obtain ⟨inner', hin, rfl⟩ := hv
          dsimp only
          cases hres : resolveMethod? ctx dynTy method.id with
          | none =>
            dsimp only
            refine Sim.of_refusal ?_
            intro m hm'
            split at hm' <;> cases hm'
          | some r =>
            dsimp only
            cases hu : r.unsupported with
            | some cause =>
              dsimp only
              cases inner with
              | nil =>
                simp only [GoValue.rename, Option.some.injEq] at hin
                subst hin
                cases dynTy <;> first
                  | exact Sim.of_unsupported
                  | (dsimp only; split <;> first | exact Sim.of_unsupported | exact Sim.sameError)
              | _ => cases dynTy <;> exact Sim.of_unsupported
            | none =>
              dsimp only
              split
              · cases htgt : r.target with
                | method f =>
                  dsimp only
                  cases hf : findFunctionIn? ctx.functions f with
                  | none => exact Sim.of_stuck
                  | some tf =>
                    dsimp only
                    refine Sim.bind (receiverAt_sim h hin r.path r.adjust) fun x x' hx _ => ?_
                    exact Sim.pure (by
                      simp only [DispatchRel, Dispatched.rename,
                        dispatched_set_rename hargs (receiverRetag_rename tf r.adjust hx),
                        Option.map_some, Array.toArray_toList])
                | iface i => exact Sim.of_stuck
              · refine Sim.bind (receiverAt_sim h hin r.path r.adjust) fun x x' hx _ => ?_
                cases htgt : r.target with
                | method f =>
                  dsimp only
                  cases hf : findFunctionIn? ctx.functions f with
                  | none => exact Sim.of_unsupported
                  | some tf =>
                    exact Sim.pure (by
                      simp only [DispatchRel, Dispatched.rename,
                        dispatched_set_rename hargs (receiverRetag_rename tf r.adjust hx),
                        Option.map_some, Array.toArray_toList])
                | iface i =>
                  exact Sim.pure (by
                    simp only [DispatchRel, Dispatched.rename, dispatched_set_rename hargs hx,
                      Option.map_some, Array.toArray_toList])
        | nil =>
          simp only [GoValue.rename, Option.some.injEq] at hv
          subst hv
          exact Sim.sameError
        | _ =>
          simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at hv
          first
            | (obtain ⟨_, _, e⟩ := hv; subst e; exact Sim.pure trivial)
            | (subst hv; exact Sim.pure trivial)

/-- **A promoted method expression's callee commutes with the renaming.** -/
theorem promotedCallee_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (fid : FuncId) (p : Promotion) {args args' : List GoValue}
    (hargs : renameList π args = some args') :
    Sim (fun r r' => Dispatched.rename π r.1 = some r'.1) (promotedCallee ctx s fid p args)
      (promotedCallee ctx s' fid p args') := by
  have hlen : args'.length = args.length := renameList_length hargs
  unfold promotedCallee
  cases hu : p.unsupported with
  | some cause => exact Sim.of_unsupported
  | none =>
    dsimp only
    cases htgt : p.target with
    | method f =>
      dsimp only
      cases hf : findFunctionIn? ctx.functions f with
      | none => exact Sim.of_unsupported
      | some tf =>
        dsimp only
        rw [hlen]
        split
        · exact Sim.of_stuck
        · cases args with
          | nil => cases renameList_nil_inv hargs; exact Sim.of_stuck
          | cons root rest =>
            obtain ⟨root', rest', rfl, hroot, hrest⟩ := renameList_cons_inv hargs
            dsimp only
            refine Sim.bind (receiverAt_sim h hroot p.path p.adjust) fun x x' hx _ => ?_
            exact Sim.pure (by
              simp only [Dispatched.rename, renameList,
                receiverRetag_rename tf p.adjust hx, hrest, Option.map_some])
    | iface i =>
      dsimp only
      cases hf : findFunctionIn? ctx.functions (methodFuncId i.key p.member) with
      | none => exact Sim.of_stuck
      | some anchor =>
        dsimp only
        rw [hlen]
        split
        · exact Sim.of_stuck
        · cases args with
          | nil => cases renameList_nil_inv hargs; exact Sim.of_stuck
          | cons root rest =>
            obtain ⟨root', rest', rfl, hroot, hrest⟩ := renameList_cons_inv hargs
            dsimp only
            refine Sim.bind (receiverAt_sim h hroot p.path p.adjust) fun x x' hx _ => ?_
            exact Sim.pure (by
              simp only [Dispatched.rename, renameList, hx, hrest, Option.map_some])

/-! ## The frame entry's panic text -/

/-- The alternative panic text of a frame entry reads the first argument only as far as «an
interface box of a pointer type holding nil»: it is the SAME on renamed arguments. -/
theorem nilValueMethodText?_rename {π : Renaming} (fid : FuncId) {args args' : List GoValue}
    (hargs : renameList π args = some args') :
    nilValueMethodText? ctx fid args' = nilValueMethodText? ctx fid args := by
  have hlen : args'.length = args.length := renameList_length hargs
  unfold nilValueMethodText?
  cases findFunctionIn? ctx.functions fid with
  | none => rfl
  | some func =>
    dsimp only
    rw [hlen]
    split
    · rfl
    · cases methodInfoByFuncId? ctx func.id with
      | none => rfl
      | some method =>
        dsimp only
        cases methodRecvInterfaceName? method with
        | none => rfl
        | some iname =>
          dsimp only
          cases args with
          | nil => cases renameList_nil_inv hargs; rfl
          | cons v rest =>
            obtain ⟨v', rest', rfl, hv, -⟩ := renameList_cons_inv hargs
            simp only [List.head?_cons]
            cases v with
            | interface d inner =>
              simp only [GoValue.rename, Option.map_eq_some_iff] at hv
              obtain ⟨w, hw, rfl⟩ := hv
              cases d with
              | pointer e =>
                cases inner <;>
                  simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at hw <;>
                  first
                    | (subst hw; rfl)
                    | (obtain ⟨_, _, e'⟩ := hw; subst e'; rfl)
              | _ => rfl
            | _ =>
              simp only [GoValue.rename, Option.map_eq_some_iff, Option.some.injEq] at hv
              first
                | (subst hv; rfl)
                | (obtain ⟨_, _, e'⟩ := hv; subst e'; rfl)

/-- The frame entry's consult width is the same on renamed arguments. -/
theorem nilValueMethodWidth_rename {π : Renaming} (fid : FuncId) {args args' : List GoValue}
    (hargs : renameList π args = some args') :
    nilValueMethodWidth ctx fid args' = nilValueMethodWidth ctx fid args := by
  unfold nilValueMethodWidth
  rw [nilValueMethodText?_rename fid hargs]

/-- The frame entry's panic text is the same on renamed arguments: it never prints an
address. -/
theorem entryPanicText_rename {π : Renaming} (fid : FuncId) {args args' : List GoValue}
    (hargs : renameList π args = some args') (msg : String) (pick : Nat) :
    entryPanicText ctx fid args' msg pick = entryPanicText ctx fid args msg pick := by
  unfold entryPanicText
  rw [nilValueMethodText?_rename fid hargs]

end GoLean.GoCore.Machine
