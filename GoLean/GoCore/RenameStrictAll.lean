import GoLean.GoCore.RenameArrayLit

/-!
# Renaming addresses: every strict operator

[AGENT lane core/symbolic-strict-1130], 2026-11-30
(`docs/2026-11-28_symbolic-memory-design.md`). The closing statement for `applyStrictOp`:
ONE theorem quantified over the operator, proved by an exhaustive match with no default arm, so
that an operator added to `StrictOp` later breaks this proof rather than being silently
uncovered. It is the form a consumer with one rule for every strict operator needs.
-/

namespace GoLean.GoCore.Machine

open GoLean

variable {ctx : ProgramCtx}

private theorem all_eqCmp {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (ty : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.eqCmp ty) vs)
    (applyStrictOp ctx s' leafOf' (.eqCmp ty) vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    exact applyStrictOp_sim_eqCmp hπ hl hr
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_neqCmp {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (ty : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.neqCmp ty) vs)
    (applyStrictOp ctx s' leafOf' (.neqCmp ty) vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    exact applyStrictOp_sim_neqCmp hπ hl hr
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_convert {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (ty : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.convert ty) vs)
    (applyStrictOp ctx s' leafOf' (.convert ty) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_convert hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_stringFromByteSlice {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .stringFromByteSlice vs)
    (applyStrictOp ctx s' leafOf' .stringFromByteSlice vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_stringFromByteSlice hrel hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_deref {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (ty : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.deref ty) vs)
    (applyStrictOp ctx s' leafOf' (.deref ty) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_deref hrel hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_addrOfDeref {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .addrOfDeref vs)
    (applyStrictOp ctx s' leafOf' .addrOfDeref vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_addrOfDeref hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_fieldGet {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (tid : _) (f : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.fieldGet tid f) vs)
    (applyStrictOp ctx s' leafOf' (.fieldGet tid f) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_fieldGet hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_fieldAddr {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (tid : _) (f : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.fieldAddr tid f) vs)
    (applyStrictOp ctx s' leafOf' (.fieldAddr tid f) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_fieldAddr hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_toInterface {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (target : _) (dynamic : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.toInterface target dynamic) vs)
    (applyStrictOp ctx s' leafOf' (.toInterface target dynamic) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_toInterface hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_typeAssert {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (target : _) (source : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.typeAssert target source) vs)
    (applyStrictOp ctx s' leafOf' (.typeAssert target source) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_typeAssert hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_indexGet {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .indexGet vs)
    (applyStrictOp ctx s' leafOf' .indexGet vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    exact applyStrictOp_sim_indexGet hrel hl hr
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_indexAddr {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .indexAddr vs)
    (applyStrictOp ctx s' leafOf' .indexAddr vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    exact applyStrictOp_sim_indexAddr hrel hl hr
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_mapGet {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (keyTy : _) (valueTy : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.mapGet keyTy valueTy) vs)
    (applyStrictOp ctx s' leafOf' (.mapGet keyTy valueTy) vs') := by
  rcases vs with _ | ⟨l, _ | ⟨r, _ | ⟨x, rest⟩⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨l', r1, rfl, hl, h1⟩ := renameList_cons_inv hvs
    obtain ⟨r', r2, rfl, hr, h2⟩ := renameList_cons_inv h1
    cases renameList_nil_inv h2
    exact applyStrictOp_sim_mapGet hπ hrel hl hr
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_sliceExpr {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (hasMax : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.sliceExpr hasMax) vs)
    (applyStrictOp ctx s' leafOf' (.sliceExpr hasMax) vs') := by
  cases hasMax with
  | false =>
    rcases vs with _ | ⟨b, _ | ⟨lo, _ | ⟨hi, _ | ⟨x, rest⟩⟩⟩⟩
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
      obtain ⟨lo', r2, rfl, hlo, h2⟩ := renameList_cons_inv h1
      obtain ⟨hi', r3, rfl, hhi, h3⟩ := renameList_cons_inv h2
      cases renameList_nil_inv h3
      exact applyStrictOp_sim_sliceExpr2 hrel hb hlo hhi
    · simp only [applyStrictOp]; exact Sim.of_stuck
  | true =>
    rcases vs with _ | ⟨b, _ | ⟨lo, _ | ⟨hi, _ | ⟨mx, _ | ⟨x, rest⟩⟩⟩⟩⟩
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · simp only [applyStrictOp]; exact Sim.of_stuck
    · obtain ⟨b', r1, rfl, hb, h1⟩ := renameList_cons_inv hvs
      obtain ⟨lo', r2, rfl, hlo, h2⟩ := renameList_cons_inv h1
      obtain ⟨hi', r3, rfl, hhi, h3⟩ := renameList_cons_inv h2
      obtain ⟨mx', r4, rfl, hmx, h4⟩ := renameList_cons_inv h3
      cases renameList_nil_inv h4
      exact applyStrictOp_sim_sliceExpr3 hrel hb hlo hhi hmx
    · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_lengthOf {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (typ : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.lengthOf typ) vs)
    (applyStrictOp ctx s' leafOf' (.lengthOf typ) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_lengthOf hrel hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_capacityOf {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (typ : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.capacityOf typ) vs)
    (applyStrictOp ctx s' leafOf' (.capacityOf typ) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_capacityOf hrel hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_defaultValueOf {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (ty : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.defaultValueOf ty) vs)
    (applyStrictOp ctx s' leafOf' (.defaultValueOf ty) vs') := by
  rcases vs with _ | ⟨v, r⟩
  · cases renameList_nil_inv hvs
    exact applyStrictOp_sim_defaultValueOf
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_nilLit {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (typ : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.nilLit typ) vs)
    (applyStrictOp ctx s' leafOf' (.nilLit typ) vs') := by
  rcases vs with _ | ⟨v, r⟩
  · cases renameList_nil_inv hvs
    exact applyStrictOp_sim_nilLit
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_minOf {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .minOf vs)
    (applyStrictOp ctx s' leafOf' .minOf vs') := by
  rcases vs with _ | ⟨v, vs⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · exact applyStrictOp_sim_minOf hvs

private theorem all_maxOf {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .maxOf vs)
    (applyStrictOp ctx s' leafOf' .maxOf vs') := by
  rcases vs with _ | ⟨v, vs⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · exact applyStrictOp_sim_maxOf hvs

private theorem all_stringFromRuneSlice {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs')  :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf .stringFromRuneSlice vs)
    (applyStrictOp ctx s' leafOf' .stringFromRuneSlice vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_stringFromRuneSlice hrel hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

private theorem all_floatBits {π : Renaming} (_hπ : π.Injective) {s s' : Store}
    (_hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (fop : _) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf (.floatBits fop) vs)
    (applyStrictOp ctx s' leafOf' (.floatBits fop) vs') := by
  rcases vs with _ | ⟨v, _ | ⟨x, r⟩⟩
  · simp only [applyStrictOp]; exact Sim.of_stuck
  · obtain ⟨v', r1, rfl, hv, h1⟩ := renameList_cons_inv hvs
    cases renameList_nil_inv h1
    exact applyStrictOp_sim_floatBits hv
  · simp only [applyStrictOp]; exact Sim.of_stuck

/-- **Every strict operator commutes with an injective renaming of addresses.** In related
stores, on operands renamed:

* a success on the left is a success on the right, the value renamed, and each side's store is
  the store it was given (no strict operator writes or allocates, so the renaming is unchanged);
* a recoverable panic on the left is the same panic, with the same text, on the right.

Nothing is said of a refusal, and the two access traces are not related (so `leafOf` and
`leafOf'`, which only choose where a dereference's read is recorded, are arbitrary).

No operator is excluded and none needs a further premise; in particular no premise about
globals is needed here, because no strict operator produces a global's address (that is the
step's evaluation of a global reference). Two operators are covered trivially: `bytesFromString`
and `runesFromString` are refused outright by `applyStrictOp` (as `.internal`: they run through
`applyStrictOpPick`, which draws a capacity), so for them the real statement is that
function's. -/
theorem applyStrictOp_sim {π : Renaming} (hπ : π.Injective) {s s' : Store}
    (hrel : Store.Rel π s s') {leafOf leafOf' : Loc → Loc} {vs vs' : List GoValue}
    (hvs : renameList π vs = some vs') (op : StrictOp) :
    Sim (StrictRel π s s') (applyStrictOp ctx s leafOf op vs)
      (applyStrictOp ctx s' leafOf' op vs') := by
  cases op with
  | add => exact applyStrictOp_sim_scalar rfl hvs
  | sub => exact applyStrictOp_sim_scalar rfl hvs
  | mul => exact applyStrictOp_sim_scalar rfl hvs
  | div => exact applyStrictOp_sim_scalar rfl hvs
  | mod => exact applyStrictOp_sim_scalar rfl hvs
  | shiftLeft => exact applyStrictOp_sim_scalar rfl hvs
  | shiftRight => exact applyStrictOp_sim_scalar rfl hvs
  | bitAnd => exact applyStrictOp_sim_scalar rfl hvs
  | bitOr => exact applyStrictOp_sim_scalar rfl hvs
  | bitXor => exact applyStrictOp_sim_scalar rfl hvs
  | bitClear => exact applyStrictOp_sim_scalar rfl hvs
  | bitNeg => exact applyStrictOp_sim_scalar rfl hvs
  | not => exact applyStrictOp_sim_scalar rfl hvs
  | neg => exact applyStrictOp_sim_scalar rfl hvs
  | floatLit _ _ _ => exact applyStrictOp_sim_scalar rfl hvs
  | atMostCmp => exact applyStrictOp_sim_scalar rfl hvs
  | atLeastCmp => exact applyStrictOp_sim_scalar rfl hvs
  | lessCmp => exact applyStrictOp_sim_scalar rfl hvs
  | greaterCmp => exact applyStrictOp_sim_scalar rfl hvs
  | stringFromRune => exact applyStrictOp_sim_scalar rfl hvs
  | runeAt => exact applyStrictOp_sim_scalar rfl hvs
  | runeSizeAt => exact applyStrictOp_sim_scalar rfl hvs
  | eqCmp ty => exact all_eqCmp hπ hrel hvs ty
  | neqCmp ty => exact all_neqCmp hπ hrel hvs ty
  | convert ty => exact all_convert hπ hrel hvs ty
  | bytesFromString lit => simp only [applyStrictOp]; exact Sim.of_internal
  | stringFromByteSlice => exact all_stringFromByteSlice hπ hrel hvs 
  | deref ty => exact all_deref hπ hrel hvs ty
  | addrOfDeref => exact all_addrOfDeref hπ hrel hvs 
  | fieldGet tid f => exact all_fieldGet hπ hrel hvs tid f
  | fieldAddr tid f => exact all_fieldAddr hπ hrel hvs tid f
  | structLit ty => exact applyStrictOp_sim_structLit hvs
  | arrayLit n elem keys => exact applyStrictOp_sim_arrayLit hvs
  | toInterface target dynamic => exact all_toInterface hπ hrel hvs target dynamic
  | typeAssert target source => exact all_typeAssert hπ hrel hvs target source
  | indexGet => exact all_indexGet hπ hrel hvs 
  | indexAddr => exact all_indexAddr hπ hrel hvs 
  | mapGet keyTy valueTy => exact all_mapGet hπ hrel hvs keyTy valueTy
  | sliceExpr hasMax => exact all_sliceExpr hπ hrel hvs hasMax
  | lengthOf typ => exact all_lengthOf hπ hrel hvs typ
  | capacityOf typ => exact all_capacityOf hπ hrel hvs typ
  | defaultValueOf ty => exact all_defaultValueOf hπ hrel hvs ty
  | nilLit typ => exact all_nilLit hπ hrel hvs typ
  | funcValOf fid => exact applyStrictOp_sim_funcValOf hvs
  | minOf => exact all_minOf hπ hrel hvs 
  | maxOf => exact all_maxOf hπ hrel hvs 
  | runesFromString lit => simp only [applyStrictOp]; exact Sim.of_internal
  | stringFromRuneSlice => exact all_stringFromRuneSlice hπ hrel hvs 
  | floatBits fop => exact all_floatBits hπ hrel hvs fop

end GoLean.GoCore.Machine
