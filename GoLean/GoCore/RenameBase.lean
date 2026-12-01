import GoLean.GoCore.RenamePick
import GoLean.GoCore.RenameDispatch

/-!
# Renaming addresses: the base case, and small facts for a consumer

[AGENT lane core/symbolic-customer-1201], 2026-12-01
(`docs/2026-11-28_symbolic-memory-design.md` §8; the customer's report of 2026-12-01, relayed).

* **The base case** (`Store.Rel.idBelow`): a store with no dead cell whose locations are all
  below its size is related to ITSELF under the identity renaming on its addresses
  (`Renaming.idBelow`), which is injective and fixes every address below the size — the globals
  among them. This is the witness that the statements of this development are not vacuous.
* A cell pushed on ONE side only, outside the renaming, keeps the stores related
  (`Store.Rel.allocCell_right`, `_left`).
* Small operators: `unseqReadTarget_sim`, `valueAsBool_sim`, `deferrableCallee_rename`,
  `loadRoot_sim`, `TargetRef.rename_mono`; the wide operators' value forms as one `Sim`
  (`applyStmtOpValue_sim`).
* Two functions that read only WHICH names an environment binds: `pinResultLocs_ok_iff`,
  `unseqEntryCheck?_congr`.
* The one-cell store through an assignment target (`Mem.storeThrough_single_rename`): on a store
  that is a single value cell, with the cell's value and the stored value renamed and the cell's
  own address NOT in the renaming.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

/-! ## The base case -/

/-- The identity on the addresses below `n`. -/
def Renaming.idBelow (n : Nat) : Renaming := fun a => if a.id < n then some a else none

theorem Renaming.idBelow_of_lt {n : Nat} {a : Addr} (h : a.id < n) :
    Renaming.idBelow n a = some a := by
  simp only [Renaming.idBelow, h, ↓reduceIte]

theorem Renaming.idBelow_injective (n : Nat) : (Renaming.idBelow n).Injective := by
  intro a b c ha hb
  simp only [Renaming.idBelow] at ha hb
  split at ha
  · split at hb
    · cases ha; cases hb; rfl
    · cases hb
  · cases ha

/-- A location below the bound is its own image. -/
theorem Loc.rename_idBelow {n : Nat} : ∀ {l : Loc}, Loc.locSup l ≤ n →
    Loc.rename (Renaming.idBelow n) l = some l
  | .base a, h => by
    simp only [Loc.locSup, Loc.rootBase] at h
    simp only [Loc.rename, Renaming.idBelow_of_lt (show a.id < n by omega), Option.map_some]
  | .field b t f, h => by
    simp only [Loc.locSup, Loc.rootBase] at h
    simp only [Loc.rename, Loc.rename_idBelow (l := b) (by simpa only [Loc.locSup] using h),
      Option.map_some]
  | .index b i, h => by
    simp only [Loc.locSup, Loc.rootBase] at h
    simp only [Loc.rename, Loc.rename_idBelow (l := b) (by simpa only [Loc.locSup] using h),
      Option.map_some]

theorem renameOptLoc_idBelow {n : Nat} {o : Option Loc} (h : optLocSup o ≤ n) :
    renameOptLoc (Renaming.idBelow n) o = some o := by
  cases o with
  | none => rfl
  | some l => simp only [renameOptLoc, Loc.rename_idBelow (l := l) h, Option.map_some]

mutual

/-- A value whose locations are all below the bound is its own image. -/
theorem GoValue.rename_idBelow {n : Nat} :
    ∀ (v : GoValue), GoValue.locSup v ≤ n → GoValue.rename (Renaming.idBelow n) v = some v
  | .unit, _ | .bool _, _ | .int _ _, _ | .float _ _, _ | .string _, _ | .nil, _
  | .syncData _, _ => by simp only [GoValue.rename]
  | .addr l, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, Loc.rename_idBelow h, Option.map_some]
  | .interface d v, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, GoValue.rename_idBelow v h, Option.map_some]
  | .struct t fields, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameFields_idBelow fields.toList h, Option.map_some,
      Array.toArray_toList]
  | .array values, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameList_idBelow values.toList h, Option.map_some,
      Array.toArray_toList]
  | .slice s, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameOptLoc_idBelow h, Option.map_some]
  | .map m, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameOptLoc_idBelow h, Option.map_some]
  | .chan c, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameOptLoc_idBelow h, Option.map_some]
  | .funcVal fid captured, h => by
    simp only [GoValue.locSup] at h
    simp only [GoValue.rename, renameList_idBelow captured h, Option.map_some]

theorem renameList_idBelow {n : Nat} :
    ∀ (vs : List GoValue), goValueListSup vs ≤ n →
      renameList (Renaming.idBelow n) vs = some vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [goValueListSup] at h
    have h1 : GoValue.locSup v ≤ n := by omega
    have h2 : goValueListSup vs ≤ n := by omega
    simp only [renameList, GoValue.rename_idBelow v h1, renameList_idBelow vs h2]

theorem renameFields_idBelow {n : Nat} :
    ∀ (fs : List (String × GoValue)), goValueFieldsSup fs ≤ n →
      renameFields (Renaming.idBelow n) fs = some fs
  | [], _ => rfl
  | (x, v) :: fs, h => by
    simp only [goValueFieldsSup] at h
    have h1 : GoValue.locSup v ≤ n := by omega
    have h2 : goValueFieldsSup fs ≤ n := by omega
    simp only [renameFields, GoValue.rename_idBelow v h1, renameFields_idBelow fs h2]

end

theorem renameEntries_idBelow {n : Nat} :
    ∀ (es : List (Nat × GoValue × GoValue)), goValueEntriesSup es ≤ n →
      renameEntries (Renaming.idBelow n) es = some es
  | [], _ => rfl
  | (i, k, v) :: es, h => by
    simp only [goValueEntriesSup] at h
    have h1 : GoValue.locSup k ≤ n := by omega
    have h2 : GoValue.locSup v ≤ n := by omega
    have h3 : goValueEntriesSup es ≤ n := by omega
    simp only [renameEntries, GoValue.rename_idBelow k h1, GoValue.rename_idBelow v h2,
      renameEntries_idBelow es h3]

/-- A live cell whose locations are all below the bound is its own image. -/
theorem HeapCell.rename_idBelow {n : Nat} {c : HeapCell} (hlive : c ≠ .dead)
    (h : HeapCell.locSup c ≤ n) : HeapCell.rename (Renaming.idBelow n) c = some c := by
  cases c with
  | dead => exact absurd rfl hlive
  | value ty v =>
    simp only [HeapCell.locSup] at h
    simp only [HeapCell.rename, GoValue.rename_idBelow v h, Option.map_some]
  | mapPayload entries next =>
    simp only [HeapCell.locSup] at h
    simp only [HeapCell.rename, renameEntries_idBelow entries.toList h, Option.map_some,
      Array.toArray_toList]
  | chanPayload buf cap closed =>
    simp only [HeapCell.locSup] at h
    simp only [HeapCell.rename, renameList_idBelow buf.toList h, Option.map_some,
      Array.toArray_toList]

theorem heapCellsSup_mem : ∀ {cs : List HeapCell} {c : HeapCell}, c ∈ cs →
    HeapCell.locSup c ≤ heapCellsSup cs
  | c₀ :: cs, c, hm => by
    simp only [heapCellsSup]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := heapCellsSup_mem hm
      omega

/-- **The base case.** A store with no dead cell, every location in it below its size (the heap
clause of `StateWf`), is related to itself under the identity on its addresses. With
`Renaming.idBelow_injective` and `Renaming.idBelow_of_lt` (every address below the size is fixed,
so every global is) this is an instance of the premises of every statement in this development:
they are not vacuous. `runProgramSetupM_noDead` gives the first premise after setup. -/
theorem Store.Rel.idBelow {s : Store} (hnd : s.NoDead) (hb : Heap.locSup s.heap ≤ s.heap.size) :
    Store.Rel (Renaming.idBelow s.heap.size) s s := by
  intro a a' ha
  simp only [Renaming.idBelow] at ha
  split at ha
  · rename_i hlt
    cases ha
    have hc : s.heap[a.id]? = some s.heap[a.id] := Array.getElem?_eq_getElem hlt
    have hmem : s.heap[a.id] ∈ s.heap.toList := by simp
    refine ⟨_, _, hc, hc, HeapCell.rename_idBelow (hnd _ hmem) ?_⟩
    exact Nat.le_trans (heapCellsSup_mem hmem) hb
  · cases ha

/-! ## A cell pushed on one side only -/

/-- A cell allocated on the RIGHT only (outside the renaming) keeps the stores related. -/
theorem Store.Rel.allocCell_right {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (c : HeapCell) : Store.Rel π s (s'.allocCell c).2 := by
  intro a a' ha
  obtain ⟨c₁, c₁', hc, hc', hcc⟩ := h a a' ha
  refine ⟨c₁, c₁', hc, ?_, hcc⟩
  have hlt := (h.bounds ha).2
  simp only [Store.allocCell, Array.getElem?_push]
  rw [ite_eq_right (by omega)]
  exact hc'

/-- A cell allocated on the LEFT only (outside the renaming) keeps the stores related. -/
theorem Store.Rel.allocCell_left {π : Renaming} {s s' : Store} (h : Store.Rel π s s')
    (c : HeapCell) : Store.Rel π (s.allocCell c).2 s' := by
  intro a a' ha
  obtain ⟨c₁, c₁', hc, hc', hcc⟩ := h a a' ha
  refine ⟨c₁, c₁', ?_, hc', hcc⟩
  have hlt := (h.bounds ha).1
  simp only [Store.allocCell, Array.getElem?_push]
  rw [ite_eq_right (by omega)]
  exact hc

/-! ## Small operators -/

theorem TargetRef.rename_mono {π π' : Renaming} (h : π.le π') {r r' : TargetRef}
    (hr : TargetRef.rename π r = some r') : TargetRef.rename π' r = some r' := by
  cases r with
  | chain anchor idxs steps =>
    simp only [TargetRef.rename] at hr ⊢
    split at hr
    · rename_i a' i' ha hi
      cases hr
      simp only [GoValue.rename_mono h ha, renameList_mono h hi]
    · cases hr
  | mapElem b k kt vt =>
    simp only [TargetRef.rename] at hr ⊢
    split at hr
    · rename_i b' k' hb hk
      cases hr
      simp only [GoValue.rename_mono h hb, GoValue.rename_mono h hk]
    · cases hr

/-- A boolean operand: the same boolean. (Forward form: the refusal prints the value.) -/
theorem valueAsBool_sim {π : Renaming} {v v' : GoValue} (hv : GoValue.rename π v = some v') :
    Sim Eq (valueAsBool v) (valueAsBool v') := by
  cases v with
  | bool b =>
    simp only [GoValue.rename, Option.some.injEq] at hv
    subst hv
    exact Sim.pure rfl
  | _ => exact Sim.of_stuck

/-- Whether a value can be deferred or spawned is read off its constructor. -/
theorem deferrableCallee_rename {π : Renaming} {v v' : GoValue}
    (hv : GoValue.rename π v = some v') : deferrableCallee v' = deferrableCallee v := by
  rename_cases v hv <;> rfl

/-- The read of a binding cell (a root location). -/
theorem loadRoot_sim {π : Renaming} {s s' : Store} (h : Store.Rel π s s') {l l' : Loc}
    (hl : Loc.rename π l = some l') :
    Sim (fun v v' => GoValue.rename π v = some v') (loadRoot ctx s l) (loadRoot ctx s' l') := by
  cases l with
  | base a =>
    have hl0 := hl
    simp only [Loc.rename, Option.map_eq_some_iff] at hl
    obtain ⟨a', -, rfl⟩ := hl
    exact loadLoc_sim h hl0
  | field b t f => exact Sim.of_internal
  | index b i => exact Sim.of_internal

/-- **The unsequenced scheduler's read through a frozen target** (a chain's load, or a map
element's lookup): the value renamed; a panic the same panic. -/
theorem unseqReadTarget_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (h : Store.Rel π s s') {r r' : TargetRef} (hr : TargetRef.rename π r = some r') :
    Sim (fun x x' => GoValue.rename π x.1 = some x'.1) (unseqReadTarget ctx s r)
      (unseqReadTarget ctx s' r') := by
  cases r with
  | chain anchor idxs steps =>
    simp only [TargetRef.rename] at hr
    split at hr
    · rename_i a' i' ha hi
      cases hr
      simp only [unseqReadTarget]
      refine Sim.bind (resolveChain_sim h steps ha hi) fun v v' hv _ => ?_
      refine Sim.bind (valueAsLoc_sim hv) fun l l' hl _ => ?_
      exact Mem.load_sim h hl
    · cases hr
  | mapElem b k kt vt =>
    simp only [TargetRef.rename] at hr
    split at hr
    · rename_i b' k' hb hk
      cases hr
      simp only [unseqReadTarget]
      refine Sim.bind (valueAsMap_sim hb) fun m m' hm _ => ?_
      refine Sim.bind (normalizeValueForTy_sim kt hk) fun key key' hkey _ => ?_
      refine Sim.bind (mapLookupValue_sim hπ h hm hkey kt vt) fun p p' hp _ => ?_
      obtain ⟨pair, tr⟩ := p
      obtain ⟨pair', tr'⟩ := p'
      exact Sim.pure hp.1
    · cases hr

/-- **A wide operator's value form, both clauses in one statement**: `applyStmtOpValue_rename`
and `applyStmtOpValue_rename_panic` together. -/
theorem applyStmtOpValue_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {vs vs' : List GoValue} (hvs : renameList π vs = some vs')
    (ch : Choices) (op : StmtOp) (nt : Nat) :
    Sim (fun r r' => r'.2.2.1 = r.2.2.1 ∧ r'.2.2.2.1 = r.2.2.2.1
        ∧ WideRel π s s' r.1 r'.1 r.2.1 r'.2.1)
      (applyStmtOpValue ctx s ch op nt vs) (applyStmtOpValue ctx s' ch op nt vs') := by
  refine ⟨fun r hr => ?_, fun m hm => applyStmtOpValue_rename_panic hrel hvs hm⟩
  obtain ⟨v, s₁, ch₁, ps, tr⟩ := r
  obtain ⟨v', s₁', tr', hr', hw⟩ := applyStmtOpValue_rename hrel hπ hvs hr
  exact ⟨(v', s₁', ch₁, ps, tr'), hr', rfl, rfl, hw⟩

/-! ## Functions that read only which names are bound -/

/-- **Pinning the result cells succeeds exactly when every result name is bound**, and then it
answers the bound locations in order. -/
theorem pinResultLocs_ok_iff (env : LocalEnv) :
    ∀ (ps : List Param) (ls : List Loc),
      pinResultLocs env ps = .ok ls ↔ ps.map (fun p => env.lookup p.id) = ls.map some
  | [], ls => by
    simp only [pinResultLocs, pure_eq_ok, Except.ok.injEq, List.map_nil]
    constructor
    · rintro rfl; rfl
    · intro h; cases ls with
      | nil => rfl
      | cons l ls => cases h
  | p :: ps, ls => by
    simp only [pinResultLocs, List.map_cons]
    cases hl : env.lookup p.id with
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases ls with
        | nil => cases h
        | cons l ls => simp at h
    | some l =>
      simp only [bind_eq_ok, pure_eq_ok, Except.ok.injEq]
      constructor
      · rintro ⟨rest, hrest, rfl⟩
        simp only [List.map_cons, (pinResultLocs_ok_iff env ps rest).mp hrest]
      · intro h
        cases ls with
        | nil => cases h
        | cons l₁ rest =>
          simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          exact ⟨rest, (pinResultLocs_ok_iff env ps rest).mpr hrest, rfl⟩

/-- **The unsequenced entry check reads only which names the environment binds**: two
environments binding the same names answer the same. -/
theorem unseqEntryCheck?_congr (g : UnseqGraph) {env env' : LocalEnv}
    (h : ∀ x, (env'.lookup x).isSome = (env.lookup x).isSome) :
    unseqEntryCheck? g env' = unseqEntryCheck? g env := by
  have hn : ∀ x, (env'.lookup x).isNone = (env.lookup x).isNone := by
    intro x
    have := h x
    cases h1 : env'.lookup x <;> cases h2 : env.lookup x <;> simp_all
  unfold unseqEntryCheck?
  simp only [h, hn]

/-! ## The one-cell store through an assignment target -/

/-- A store that is one value cell. -/
abbrev Store.single (ty : Ty) (v : GoValue) : Store := { heap := #[.value ty v] }

theorem cellLeafTy_single {ty : Ty} {v : GoValue} {l : Loc} (hroot : (Loc.rootPath l).1 = ⟨0⟩) :
    cellLeafTy ctx (Store.single ty v) l
      = cellLeafTyFrom ctx ctx.types.size ty (Loc.rootPath l).2 := by
  unfold cellLeafTy
  simp only [hroot, Heap.lookup]
  rfl

/-- The strict store into a one-cell store IS the value-level write. -/
theorem storeLoc_single {ty : Ty} {old w : GoValue} {l : Loc}
    (hroot : (Loc.rootPath l).1 = ⟨0⟩) :
    storeLoc ctx (Store.single ty old) l w
      = (Store.single ty ·) <$> writeAt ctx ctx.types.size ty old (Loc.rootPath l).2 w := by
  unfold storeLoc Store.updateCell
  simp only [hroot]
  rw [dite_eq_left (by simp)]
  show (do let cell ← (HeapCell.value ty ·) <$> writeAt ctx ctx.types.size ty old (Loc.rootPath l).2 w
           pure ({ heap := #[HeapCell.value ty old].set 0 cell (by simp) } : Store)) = _
  cases writeAt ctx ctx.types.size ty old (Loc.rootPath l).2 w <;> rfl

/-- The strict store into a one-cell store, on a renamed cell value and a renamed stored value:
it answers on both sides or on neither, with the written cell renamed. -/
theorem storeLoc_single_rename {π ρ : Renaming} (hinv : π.IsInv ρ) {ty : Ty}
    {old old' w w' : GoValue} {l : Loc} (hroot : (Loc.rootPath l).1 = ⟨0⟩)
    (hold : GoValue.rename π old = some old') (hw : GoValue.rename π w = some w') :
    (∀ s₁, storeLoc ctx (Store.single ty old) l w = .ok s₁ →
      ∃ out out', s₁ = Store.single ty out
        ∧ storeLoc ctx (Store.single ty old') l w' = .ok (Store.single ty out')
        ∧ GoValue.rename π out = some out')
    ∧ (∀ e, storeLoc ctx (Store.single ty old) l w = .error e →
      ∃ e', storeLoc ctx (Store.single ty old') l w' = .error e') := by
  rw [storeLoc_single hroot, storeLoc_single hroot]
  constructor
  · intro s₁ h
    cases hwr : writeAt ctx ctx.types.size ty old (Loc.rootPath l).2 w with
    | error e => rw [hwr] at h; cases h
    | ok out =>
      rw [hwr] at h
      cases h
      obtain ⟨out', hout, hwr'⟩ := writeAt_rename hw _ _ _ _ _ _ hold hwr
      exact ⟨out, out', rfl, by rw [hwr']; rfl, hout⟩
  · intro e h
    cases hwr' : writeAt ctx ctx.types.size ty old' (Loc.rootPath l).2 w' with
    | error e' => exact ⟨e', rfl⟩
    | ok out' =>
      obtain ⟨out, -, hwr⟩ := writeAt_rename (GoValue.rename_inv hinv hw) _ _ _ _ _ _
        (GoValue.rename_inv hinv hold) hwr'
      rw [hwr] at h
      cases h

/-- **The store through an assignment target, on a one-cell store.** The store is the single
cell `.value ty old` (address 0); the cell's value and the stored value are renamed, and the
cell's own address is NOT assumed to be in the renaming (so this is not an instance of
`Mem.storeThrough_rename`). When the left side answers, the right side answers with the written
cell renamed and the same trace: it takes the same branch — the strict store, or, where the
strict store refuses on both sides, the store of the retagged value. -/
theorem Mem.storeThrough_single_rename {π ρ : Renaming} (hinv : π.IsInv ρ) {ty : Ty}
    {old old' w w' : GoValue} {l : Loc} (hroot : (Loc.rootPath l).1 = ⟨0⟩)
    (hold : GoValue.rename π old = some old') (hw : GoValue.rename π w = some w')
    {s₁ : Store} {tr : AccessTrace}
    (h : Mem.storeThrough ctx (Store.single ty old) l w = .ok (s₁, tr)) :
    ∃ out out', s₁ = Store.single ty out
      ∧ Mem.storeThrough ctx (Store.single ty old') l w' = .ok (Store.single ty out', tr)
      ∧ GoValue.rename π out = some out' := by
  have hstrict := storeLoc_single_rename (ctx := ctx) hinv (ty := ty) hroot hold hw
  unfold Mem.storeThrough Mem.store at h ⊢
  cases hs : storeLoc ctx (Store.single ty old) l w with
  | ok s₂ =>
    obtain ⟨out, out', rfl, hs', hout⟩ := hstrict.1 s₂ hs
    rw [hs] at h
    cases h
    exact ⟨out, out', rfl, by rw [hs']; rfl, hout⟩
  | error e =>
    obtain ⟨e', hs'⟩ := hstrict.2 e hs
    rw [hs] at h
    rw [hs']
    have hrt : OptRel π (cellRetag? ctx (Store.single ty old) l w)
        (cellRetag? ctx (Store.single ty old') l w') :=
      cellRetag?_rename_of_leafTy (by rw [cellLeafTy_single hroot, cellLeafTy_single hroot]) hw
    cases hr : cellRetag? ctx (Store.single ty old) l w with
    | none => rw [hr] at h; cases h
    | some v₂ =>
      cases hr' : cellRetag? ctx (Store.single ty old') l w' with
      | none => rw [hr, hr'] at hrt; exact absurd hrt (by simp [OptRel])
      | some v₂' =>
        rw [hr, hr'] at hrt
        rw [hr] at h
        have hv₂ : GoValue.rename π v₂ = some v₂' := hrt
        have hretag := storeLoc_single_rename (ctx := ctx) hinv (ty := ty) hroot hold hv₂
        have h' : (storeLoc ctx (Store.single ty old) l v₂ >>= fun s' =>
            (pure (s', [MemEvent.access .write (.data l.canon)]) :
              Except Stop (Store × AccessTrace))) = .ok (s₁, tr) := h
        cases hs₂ : storeLoc ctx (Store.single ty old) l v₂ with
        | error e₂ => rw [hs₂] at h'; cases h'
        | ok s₃ =>
          obtain ⟨out, out', rfl, hs₂', hout⟩ := hretag.1 s₃ hs₂
          rw [hs₂] at h'
          cases h'
          refine ⟨out, out', rfl, ?_, hout⟩
          show (storeLoc ctx (Store.single ty old') l v₂' >>= fun s' =>
            (pure (s', [MemEvent.access .write (.data l.canon)]) :
              Except Stop (Store × AccessTrace))) = _
          rw [hs₂']
          rfl

/-! ## The emitting store from the raw one -/

/-- The converse of `Mem.store_eq`: where the raw store answers, the emitting store answers the
same store with its one write event. -/
theorem Mem.store_of_storeLoc {s s' : Store} {l : Loc} {v : GoValue}
    (h : storeLoc ctx s l v = .ok s') :
    Mem.store ctx s l v = .ok (s', [.access .write (.data l.canon)]) := by
  unfold Mem.store
  rw [h]
  rfl

/-! ## Structural equality reads no address

Handed over by the raft-proofs session (2026-12-01, relayed; its file
`Proofs/GoLeanRename.lean`, proofs as it wrote them): `GoValue.eqb` — the `BEq GoValue` instance,
structural identity and NOT Go's `==` — answers the same on two values and on their images under
a renaming that has an inverse. The machine's own uses are the panic-payload comparisons
(`preprintCollide`, `repanicEqualNext`). -/

theorem GoValue.rename_injective {π ρ : Renaming} (inv : π.IsInv ρ) {a b c : GoValue}
    (ha : GoValue.rename π a = some c) (hb : GoValue.rename π b = some c) : a = b :=
  Option.some.inj ((GoValue.rename_inv inv ha).symm.trans (GoValue.rename_inv inv hb))

/-! ## GoLean's structural equality on renamed values -/

theorem GoString.beq_refl (s : GoString) : (s == s) = true := by
  cases s
  exact beq_self_eq_true (α := Array UInt8) _

theorem SliceValue.beq_refl (s : SliceValue) : (s == s) = true := by
  obtain ⟨b, o, l, c⟩ := s
  show (b == b && (o == o && (l == l && c == c))) = true
  simp

theorem MapValue.beq_refl (m : MapValue) : (m == m) = true := by
  cases m
  exact beq_self_eq_true (α := Option Loc) _

theorem ChanValue.beq_refl (c : ChanValue) : (c == c) = true := by
  cases c
  exact beq_self_eq_true (α := Option Loc) _

theorem SyncPrim.beq_refl (p : SyncPrim) : (p == p) = true := by
  cases p with
  | mutex x => exact beq_self_eq_true (α := Bool) x
  | rwmutex x y z => show (x == x && (y == y && z == z)) = true; simp
  | waitGroup x y => show (x == x && y == y) = true; simp
  | once x y => show (x == x && y == y) = true; simp

mutual

/-- GoLean's structural equality is reflexive. -/
theorem GoValue.eqb_refl : ∀ v : GoValue, GoValue.eqb v v = true
  | .unit | .nil => by simp only [GoValue.eqb]
  | .bool b => by simp [GoValue.eqb]
  | .int v k => by simp [GoValue.eqb, GoCore.IntKind.beq_refl]
  | .float b k => by simp [GoValue.eqb, GoCore.FloatKind.beq_refl]
  | .string s => by simp [GoValue.eqb, GoString.beq_refl]
  | .addr l => by simp [GoValue.eqb]
  | .interface t v => by simp [GoValue.eqb, Ty.eqb_refl, GoValue.eqb_refl v]
  | .struct id ⟨fs⟩ => by simp [GoValue.eqb, GoValue.eqbFieldList_refl fs]
  | .array ⟨vs⟩ => by simp [GoValue.eqb, GoValue.eqbList_refl vs]
  | .slice s => by simp [GoValue.eqb, SliceValue.beq_refl]
  | .map m => by simp [GoValue.eqb, MapValue.beq_refl]
  | .chan c => by simp [GoValue.eqb, ChanValue.beq_refl]
  | .funcVal id c => by simp [GoValue.eqb, GoValue.eqbList_refl c]
  | .syncData p => by simp [GoValue.eqb, SyncPrim.beq_refl]

theorem GoValue.eqbList_refl : ∀ vs : List GoValue, GoValue.eqbList vs vs = true
  | [] => by simp only [GoValue.eqbList]
  | v :: vs => by simp [GoValue.eqbList, GoValue.eqb_refl v, GoValue.eqbList_refl vs]

theorem GoValue.eqbFieldList_refl : ∀ fs : List (String × GoValue), GoValue.eqbFieldList fs fs = true
  | [] => by simp only [GoValue.eqbFieldList]
  | (n, v) :: fs => by simp [GoValue.eqbFieldList, GoValue.eqb_refl v, GoValue.eqbFieldList_refl fs]

end

/-- GoLean's structural equality decides equality. -/
theorem GoValue.eqb_iff {a b : GoValue} : GoValue.eqb a b = true ↔ a = b :=
  ⟨GoValue.eqb_sound, fun h => h ▸ GoValue.eqb_refl a⟩

/-- **Structural equality reads no address.** Under a renaming that has an
inverse, two values compare as their images do. -/
theorem GoValue.eqb_rename {π ρ : Renaming} (inv : π.IsInv ρ) {a b a' b' : GoValue}
    (ha : GoValue.rename π a = some a') (hb : GoValue.rename π b = some b') :
    GoValue.eqb a' b' = GoValue.eqb a b := by
  cases same : GoValue.eqb a b
  · cases same' : GoValue.eqb a' b'
    · rfl
    · cases GoValue.eqb_sound same'
      rw [GoValue.eqb_iff.mpr (GoValue.rename_injective inv ha hb)] at same
      cases same
  · cases GoValue.eqb_sound same
    exact GoValue.eqb_iff.mpr (Option.some.inj (ha.symm.trans hb))


end GoLean.GoCore.Machine
