import GoLean.GoCore
import GoLean.GoCore.WideValue
import GoLean.GoCore.WideValueFacts
import GoLean.CLI
-- The UNTRUSTED dedup engine, explicitly: the certificate-mutation
-- regression tests below manufacture a real certificate with it and
-- then assert only about the verified checker. Tests are a CLI-side
-- consumer, outside the engine-isolation clause's scope (core/proofs);
-- the import is spelled out rather than inherited through CLI so that
-- dependency is legible.
import GoLean.EnumDedup
-- `native-json-run --choice-report=full` (F1 of the 2026-10-13 fail-closed pass) is the tracer's
-- pass (`GoLean.ChoiceTrace.consumptionReport`); its pins below call it directly, and the default
-- count's pins compare against the tracer's own count (`ChoiceTrace.traceProgram`).
import GoLean.ChoiceTrace
import Tests.FloatVectors

namespace Tests.GoCoreEval
/-- B6 (2026-09-30): hand-built programs name their locals by SPELLING; `vid`
interns a spelling injectively into a `VarId` (its UTF-8 bytes as a base-256
numeral) so a declaration and its uses agree without a name table. -/
def vid (s : String) : GoLean.GoCore.VarId := s.toUTF8.foldl (fun n b => n * 256 + b.toNat) 0

/-- The old `({} : ExecState)` of the hand-built fixtures, as a context (B7):
every table empty — fail closed on every carrier query, the marker on every
display. -/
def emptyCtx : GoLean.GoCore.ProgramCtx := GoLean.GoCore.ProgramCtx.ofTables (types := #[])

open GoLean

private def coreParam (id : String) : GoCore.Param :=
  { id := vid id, typ := .int }

private def coreBoolParam (id : String) : GoCore.Param :=
  { id := vid id, typ := .bool }

private def coreAddExpr : GoCore.Expr :=
  .add (.var (vid "x")) (.var (vid "y"))

private def coreStringLit (value : String) : GoCore.Expr :=
  .stringLit (GoString.fromLeanString value)

private def coreStringByteLit (bytes : Array Nat) : GoCore.Expr :=
  .stringLit { bytes := bytes.map UInt8.ofNat }

private def coreAddFunction : GoCore.Func := {
  id := ⟨"add_F"⟩,
  args := #[coreParam "x", coreParam "y"],
  results := #[coreParam "z"],
  body := .assign (.var (vid "z")) coreAddExpr
}

private def corePointerIdentityFunction : GoCore.Func := {
  id := ⟨"pointer_identity_F"⟩,
  args := #[],
  results := #[coreBoolParam "same"],
  body := .block
    #[
      { id := vid "v", typ := .int },
      { id := vid "ar", typ := .pointer .int },
      { id := vid "br", typ := .pointer .int },
      { id := vid "arr", typ := .pointer (.pointer .int) },
      { id := vid "brr", typ := .pointer (.pointer .int) }
    ]
    #[
      .assign (.var (vid "v")) (.intLit 42),
      .assign (.var (vid "ar")) (.ref (vid "v")),
      .assign (.var (vid "br")) (.ref (vid "v")),
      .assign (.var (vid "arr")) (.ref (vid "ar")),
      .assign (.var (vid "brr")) (.ref (vid "br")),
      .assign (.var (vid "same")) (.eqCmp (.pointer (.pointer .int)) (.var (vid "arr")) (.var (vid "brr")))
    ]
}

-- Hand-built tables carry no reserved prefix (no runtime error or
-- `struct{}` is exercised here); `cell` is index 0 (C2).
private def coreCellTypes : GoCore.TypeEnv :=
  #[(⟨"cell"⟩, .struct #[{ name := "valA", typ := .int }])]

private def coreStructFunction : GoCore.Func := {
  id := ⟨"struct_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .defined 0 }]
    #[
      .assign (.var (vid "x")) (.structLit (.defined 0) #[.intLit 42]),
      .assign (.addr (.fieldAddr (.ref (vid "x")) ⟨"cell"⟩ "valA")) (.intLit 17),
      .assign (.var (vid "z")) (.fieldGet (.deref (.ref (vid "x")) (.defined 0)) ⟨"cell"⟩ "valA")
    ]
}

private def coreSetCellFunction : GoCore.Func := {
  id := ⟨"setCell_F"⟩,
  args := #[
    { id := vid "p", typ := .pointer (.defined 0) },
    { id := vid "v", typ := .int }
  ],
  results := #[],
  body := .assign
    (.addr (.fieldAddr (.var (vid "p")) ⟨"cell"⟩ "valA"))
    (.var (vid "v"))
}

private def coreCallFunction : GoCore.Func := {
  id := ⟨"call_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .defined 0 }]
    #[
      .assign (.var (vid "x")) (.structLit (.defined 0) #[.intLit 42]),
      .call #[] ⟨"setCell_F"⟩ #[.ref (vid "x"), .intLit 9],
      .assign (.var (vid "z")) (.fieldGet (.var (vid "x")) ⟨"cell"⟩ "valA")
    ]
}

private def coreScalarFunction : GoCore.Func := {
  id := ⟨"scalars_F"⟩,
  args := #[coreParam "x", coreParam "y"],
  results := #[coreParam "z"],
  body := .seqn #[
      .assign (.var (vid "z")) (.sub (.var (vid "x")) (.var (vid "y")))
    ]
}

private def coreInt8WrapFunction : GoCore.Func := {
  id := ⟨"int8_wrap_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int .int8 }]
    #[
      .assign (.var (vid "x")) (.intLit 127),
      .assign (.var (vid "x")) (.add (.var (vid "x")) (.intLit 1)),
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

private def coreByteConversionFunction : GoCore.Func := {
  id := ⟨"byte_conversion_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "big", typ := .int .int32 }, { id := vid "b", typ := .int .uint8 }]
    #[
      .assign (.var (vid "big")) (.intLit 300),
      .assign (.var (vid "b")) (.convert (.int .uint8) (.var (vid "big"))),
      .assign (.var (vid "z")) (.var (vid "b"))
    ]
}

private def coreUnsupportedConversionFunction : GoCore.Func := {
  id := ⟨"unsupported_conversion_F"⟩,
  args := #[],
  results := #[{ id := vid "z", typ := .string }],
  body := .assign (.var (vid "z")) (.convert .string (.intLit 65))
}

private def coreShiftFunction : GoCore.Func := {
  id := ⟨"shift_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int .uint8 }, { id := vid "y", typ := .int .int8 }]
    #[
      .assign (.var (vid "x")) (.intLit 1),
      .assign (.var (vid "x")) (.shiftLeft (.var (vid "x")) (.intLit 8)),
      .assign (.var (vid "y")) (.intLit (-3)),
      .assign (.var (vid "y")) (.shiftRight (.var (vid "y")) (.intLit 1)),
      .assign (.var (vid "z")) (.add (.mul (.convert .int (.var (vid "x"))) (.intLit 10)) (.convert .int (.var (vid "y"))))
    ]
}

private def coreNegativeShiftFunction : GoCore.Func := {
  id := ⟨"negative_shift_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .assign (.var (vid "z")) (.shiftLeft (.intLit 1) (.intLit (-1)))
}

private def coreBitwiseFunction : GoCore.Func := {
  id := ⟨"bitwise_F"⟩,
  args := #[],
  results := #[
    { id := vid "a", typ := .int .uint8 },
    { id := vid "b", typ := .int .uint8 },
    { id := vid "c", typ := .int .uint8 },
    { id := vid "d", typ := .int .uint8 },
    { id := vid "e", typ := .int .uint8 },
    { id := vid "f", typ := .int .int8 }
  ],
  body := .block
    #[
      { id := vid "x", typ := .int .uint8 },
      { id := vid "y", typ := .int .uint8 },
      { id := vid "zero", typ := .int .uint8 },
      { id := vid "signedZero", typ := .int .int8 }
    ]
    #[
      .assign (.var (vid "x")) (.intLit 15),
      .assign (.var (vid "y")) (.intLit 5),
      .assign (.var (vid "zero")) (.intLit 0),
      .assign (.var (vid "signedZero")) (.intLit 0),
      .assign (.var (vid "a")) (.bitAnd (.var (vid "x")) (.var (vid "y"))),
      .assign (.var (vid "b")) (.bitOr (.var (vid "x")) (.var (vid "y"))),
      .assign (.var (vid "c")) (.bitXor (.var (vid "x")) (.var (vid "y"))),
      .assign (.var (vid "d")) (.bitClear (.var (vid "x")) (.var (vid "y"))),
      .assign (.var (vid "e")) (.bitNeg (.var (vid "zero"))),
      .assign (.var (vid "f")) (.bitNeg (.var (vid "signedZero")))
    ]
}

private def coreArrayFunction : GoCore.Func := {
  id := ⟨"arrays_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "a", typ := .array 3 .int }]
    #[
      .assign (.var (vid "a")) (.arrayLit 3 .int #[(0, .intLit 1), (1, .intLit 2), (2, .intLit 3)]),
      .assign (.var (vid "z")) (.add (.indexGet (.var (vid "a")) (.intLit 0)) (.indexGet (.var (vid "a")) (.intLit 2))),
      .assign (.addr (.indexAddr (.ref (vid "a")) (.intLit 1))) (.intLit 7),
      .assign (.var (vid "z")) (.add (.var (vid "z")) (.indexGet (.var (vid "a")) (.intLit 1)))
    ]
}

private def coreArrayLenCapFunction : GoCore.Func := {
  id := ⟨"array_len_cap_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "a", typ := .array 3 .int }]
    #[
      .assign (.var (vid "a")) (.arrayLit 3 .int #[(0, .intLit 1), (1, .intLit 2), (2, .intLit 3)]),
      .assign (.var (vid "z")) (.add (.length (.var (vid "a"))) (.capacity (.var (vid "a"))))
    ]
}

private def coreArrayDefaultFunction : GoCore.Func := {
  id := ⟨"array_default_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "a", typ := .array 2 .int }]
    #[
      .assign (.var (vid "a")) (.defaultValue (.array 2 .int)),
      .assign (.var (vid "z")) (.add (.indexGet (.var (vid "a")) (.intLit 0)) (.indexGet (.var (vid "a")) (.intLit 1)))
    ]
}

private def corePointerArrayFunction : GoCore.Func := {
  id := ⟨"pointer_array_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := .array 2 .int },
      { id := vid "p", typ := .pointer (.array 2 .int) }
    ]
    #[
      .assign (.var (vid "a")) (.arrayLit 2 .int #[(0, .intLit 4), (1, .intLit 5)]),
      .assign (.var (vid "p")) (.ref (vid "a")),
      .assign (.var (vid "z")) (.indexGet (.deref (.var (vid "p")) (.array 2 .int)) (.intLit 1)),
      .assign (.addr (.indexAddr (.var (vid "p")) (.intLit 0))) (.intLit 9),
      .assign (.var (vid "z")) (.add (.var (vid "z")) (.indexGet (.var (vid "a")) (.intLit 0)))
    ]
}

private def coreNilSliceLenCapFunction : GoCore.Func := {
  id := ⟨"nil_slice_len_cap_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "s", typ := .slice .int }]
    #[
      .assign (.var (vid "z")) (.add (.length (.var (vid "s"))) (.capacity (.var (vid "s"))))
    ]
}

private def coreArraySliceAliasFunction : GoCore.Func := {
  id := ⟨"array_slice_alias_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := .array 3 .int },
      { id := vid "s", typ := .slice .int }
    ]
    #[
      .assign (.var (vid "a")) (.arrayLit 3 .int #[(0, .intLit 1), (1, .intLit 2), (2, .intLit 3)]),
      .assign (.var (vid "s")) (.slice (.ref (vid "a")) (.intLit 1) (.intLit 3) none),
      .assign (.addr (.indexAddr (.var (vid "s")) (.intLit 0))) (.intLit 9),
      .assign (.var (vid "z"))
        (.add
          (.add (.indexGet (.var (vid "a")) (.intLit 1))
            (.mul (.length (.var (vid "s"))) (.intLit 10)))
          (.mul (.capacity (.var (vid "s"))) (.intLit 100)))
    ]
}

private def coreSliceResliceFunction : GoCore.Func := {
  id := ⟨"slice_reslice_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := .array 4 .int },
      { id := vid "s", typ := .slice .int },
      { id := vid "t", typ := .slice .int }
    ]
    #[
      .assign (.var (vid "a")) (.arrayLit 4 .int #[
        (0, .intLit 1), (1, .intLit 2), (2, .intLit 3), (3, .intLit 4)
      ]),
      .assign (.var (vid "s")) (.slice (.ref (vid "a")) (.intLit 1) (.intLit 4) none),
      .assign (.var (vid "t")) (.slice (.var (vid "s")) (.intLit 1) (.intLit 2) none),
      .assign (.var (vid "z"))
        (.add
          (.add (.indexGet (.var (vid "t")) (.intLit 0))
            (.mul (.length (.var (vid "t"))) (.intLit 10)))
          (.mul (.capacity (.var (vid "t"))) (.intLit 100)))
    ]
}

private def coreSliceExtendToCapacityFunction : GoCore.Func := {
  id := ⟨"slice_extend_to_capacity_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "s", typ := .slice .int },
      { id := vid "t", typ := .slice .int }
    ]
    #[
      .makeSlice (.var (vid "s")) .int (.intLit 3) (some (.intLit 4)),
      .assign (.var (vid "t")) (.slice (.var (vid "s")) (.intLit 0) (.intLit 4) none),
      .assign (.var (vid "z"))
        (.add
          (.add
            (.mul (.length (.var (vid "s"))) (.intLit 1000))
            (.mul (.capacity (.var (vid "s"))) (.intLit 100)))
          (.add
            (.mul (.length (.var (vid "t"))) (.intLit 10))
            (.capacity (.var (vid "t")))))
    ]
}

private def coreFullSliceFunction : GoCore.Func := {
  id := ⟨"full_slice_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := .array 4 .int },
      { id := vid "s", typ := .slice .int }
    ]
    #[
      .assign (.var (vid "a")) (.arrayLit 4 .int #[
        (0, .intLit 1), (1, .intLit 2), (2, .intLit 3), (3, .intLit 4)
      ]),
      .assign (.var (vid "s")) (.slice (.ref (vid "a")) (.intLit 1) (.intLit 3) (some (.intLit 4))),
      .assign (.var (vid "z")) (.add (.length (.var (vid "s"))) (.capacity (.var (vid "s"))))
    ]
}

private def coreMakeSliceFunction : GoCore.Func := {
  id := ⟨"make_slice_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "s", typ := .slice .int }]
    #[
      .makeSlice (.var (vid "s")) .int (.intLit 3) (some (.intLit 5)),
      .assign (.addr (.indexAddr (.var (vid "s")) (.intLit 0))) (.intLit 7),
      .assign (.var (vid "z"))
        (.add
          (.add (.indexGet (.var (vid "s")) (.intLit 0))
            (.mul (.length (.var (vid "s"))) (.intLit 10)))
          (.mul (.capacity (.var (vid "s"))) (.intLit 100)))
    ]
}

/-! ### Channel statements (channels arc slice 1): make/send/recv/close/
len/cap FIFO behavior, the deadlocked terminal, the nil-close panic, and
deterministic select (one-ready; default fallthrough). -/

private def coreChanBasicFunction : GoCore.Func := {
  id := ⟨"chanBasic_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "chv", typ := .chan .both .int },
      { id := vid "a", typ := .int },
      { id := vid "b", typ := .int },
      { id := vid "okv", typ := .bool },
      { id := vid "score", typ := .int }
    ]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 2)),
      .chanSend (.var (vid "chv")) (.intLit 7) .int,
      .chanSend (.var (vid "chv")) (.intLit 8) .int,
      -- len 2, cap 2 while queued
      .assign (.var (vid "score"))
        (.add (.mul (.length (.var (vid "chv")) (some (.chan .both .int))) (.intLit 10))
          (.capacity (.var (vid "chv")) (some (.chan .both .int)))),
      .chanRecv #[.var (vid "a"), .var (vid "okv")] (.var (vid "chv")) .int,
      .closeChan (.var (vid "chv")),
      -- close does not drain: the queued 8 still arrives, FIFO
      .chanRecv #[.var (vid "b")] (.var (vid "chv")) .int,
      -- closed-and-drained: zero value, ok = false
      .chanRecv #[.var (vid "z"), .var (vid "okv")] (.var (vid "chv")) .int,
      .ifThenElse (.var (vid "okv"))
        (.assign (.var (vid "z")) (.intLit 999))
        (.assign (.var (vid "z"))
          (.add (.mul (.var (vid "score")) (.intLit 100))
            (.add (.mul (.var (vid "a")) (.intLit 10)) (.var (vid "b")))))
    ]
}

private def coreChanDeadlockFunction : GoCore.Func := {
  id := ⟨"chanDeadlock_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      -- unbuffered self-send: blocks; the sequential driver classifies
      -- the blocked configuration as the deadlocked run
      .chanSend (.var (vid "chv")) (.intLit 1) .int
    ]
}

private def coreChanCloseNilFunction : GoCore.Func := {
  id := ⟨"chanCloseNil_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[.closeChan (.var (vid "chv"))]
}

private def coreChanSelectFunction : GoCore.Func := {
  id := ⟨"chanSelect_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "chv", typ := .chan .both .int },
      { id := vid "nilv", typ := .chan .both .int },
      { id := vid "rv", typ := .int },
      { id := vid "okv", typ := .bool }
    ]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 1)),
      .chanSend (.var (vid "chv")) (.intLit 5) .int,
      .selectStmt #[
        (.recv #[.var (vid "rv"), .var (vid "okv")] (.var (vid "nilv")) .int,
          .assign (.var (vid "z")) (.intLit 111)),
        (.recv #[.var (vid "rv"), .var (vid "okv")] (.var (vid "chv")) .int,
          .assign (.var (vid "z")) (.mul (.var (vid "rv")) (.intLit 3)))
      ] none
    ]
}

private def coreChanSelectDefaultFunction : GoCore.Func := {
  id := ⟨"chanSelectDefault_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "chv", typ := .chan .both .int },
      { id := vid "rv", typ := .int }
    ]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 1)),
      .selectStmt #[
        (.recv #[.var (vid "rv")] (.var (vid "chv")) .int,
          .assign (.var (vid "z")) (.intLit 333))
      ] (some (.assign (.var (vid "z")) (.intLit 444)))
    ]
}

/-! ### The ThreadPool (channels arc slice 2): spawn + rendezvous,
multi-goroutine deadlock, main-exit kills goroutines (D6), close-wake,
and the nil-spawn fail-closed refusal — hand-built Programs run on the
pool driver (`runProgramPoolM`). -/

private def poolWorkerSendFunction : GoCore.Func := {
  id := ⟨"poolWorkerSend_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.chanSend (.var (vid "ch")) (.intLit 42) .int]
}

private def poolSpawnMainFunction : GoCore.Func := {
  id := ⟨"poolSpawnMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"poolWorkerSend_F"⟩ #[]) #[.var (vid "chv")],
      -- main parks; the worker's arriving send pairs with it (rendezvous)
      .chanRecv #[.var (vid "z")] (.var (vid "chv")) .int
    ]
}

private def poolWorkerRecvFunction : GoCore.Func := {
  id := ⟨"poolWorkerRecv_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.chanRecv #[] (.var (vid "ch")) .int]
}

private def poolDeadlockMainFunction : GoCore.Func := {
  id := ⟨"poolDeadlockMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "av", typ := .chan .both .int },
      { id := vid "bv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "av")) .int none,
      .makeChan (.var (vid "bv")) .int none,
      .goStmt (.funcVal ⟨"poolWorkerRecv_F"⟩ #[]) #[.var (vid "av")],
      -- worker parks on a, main parks on b: ALL goroutines asleep
      .chanRecv #[.var (vid "z")] (.var (vid "bv")) .int
    ]
}

private def poolMainExitFunction : GoCore.Func := {
  id := ⟨"poolMainExit_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"poolWorkerRecv_F"⟩ #[]) #[.var (vid "chv")],
      -- main returns with the worker parked forever: program exits with
      -- main's outcome (D6), the leaked goroutine unobserved
      .assign (.var (vid "z")) (.intLit 7)
    ]
}

private def poolCloseWakeWorkerFunction : GoCore.Func := {
  id := ⟨"poolCloseWakeWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int },
            { id := vid "done", typ := .chan .both .int }],
  results := #[],
  body := .block
    #[{ id := vid "v", typ := .int }, { id := vid "okv", typ := .bool }]
    #[
      .chanRecv #[.var (vid "v"), .var (vid "okv")] (.var (vid "ch")) .int,
      .ifThenElse (.var (vid "okv"))
        (.chanSend (.var (vid "done")) (.intLit 999) .int)
        (.chanSend (.var (vid "done")) (.intLit 55) .int)
    ]
}

private def poolCloseWakeMainFunction : GoCore.Func := {
  id := ⟨"poolCloseWakeMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"poolCloseWakeWorker_F"⟩ #[]) #[.var (vid "chv"), .var (vid "donev")],
      -- close wakes the parked receiver into the drained zero (ok=false)
      .closeChan (.var (vid "chv")),
      .chanRecv #[.var (vid "z")] (.var (vid "donev")) .int
    ]
}

private def poolNilSpawnFunction : GoCore.Func := {
  id := ⟨"poolNilSpawn_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  -- gc: "fatal error: go of nil func value" at the spawn — the fatal
  -- class is unmodeled; the pool refuses fail-closed (probed
  -- 2026-08-07, refuting the child-panic analysis)
  body := .seqn #[.goStmt (.nil none) #[]]
}

private def poolProgram : GoCore.Program := {
  funcs := #[poolWorkerSendFunction, poolSpawnMainFunction,
    poolWorkerRecvFunction, poolDeadlockMainFunction, poolMainExitFunction,
    poolCloseWakeWorkerFunction, poolCloseWakeMainFunction,
    poolNilSpawnFunction]
}


/-! ### The D5-precision poller family (slice-5 audit response, MAJOR):
the DISCRIMINATING record for the stream-vs-branch distinction. Main
spawns a sender on `done` and a select-default POLLER on `poll` (which
never fires), then receives from `done`. EVERY finite stream terminates
main-`.normal` 42 — but the minimum fuel grows without bound in the
stream length (probed: ≈9n+21 for streams `[2]*n`, which keep picking
the poller), so NO uniform fuel bound exists and `TerminatesNormallyC`
is FALSE for this program even though "no (finite) stream diverges"
holds. ∀-stream facts quantify only the eventually-canonical branches
of the pick tree; the exact `TerminatesNormallyC` characterization is
the FINITE PICK TREE (docs/2026-08-07_fairness-precision-note.md §1).
The two pins fix one fuel and exhibit the growth: the shorter stream
completes, the longer one exhausts the same fuel. -/

private def pollerSendOneFunction : GoCore.Func := {
  id := ⟨"pollerSendOne_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.chanSend (.var (vid "ch")) (.intLit 42) .int]
}

private def pollerLoopFunction : GoCore.Func := {
  id := ⟨"pollerLoop_F"⟩,
  args := #[{ id := vid "poll", typ := .chan .both .int }],
  results := #[],
  body := .while (.boolLit true)
    (.selectStmt #[(.recv #[] (.var (vid "poll")) .int, .seqn #[])]
      (some (.seqn #[])))
}

private def pollerMainFunction : GoCore.Func := {
  id := ⟨"pollerMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "pollv", typ := .chan .both .int },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "pollv")) .int none,
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"pollerSendOne_F"⟩ #[]) #[.var (vid "donev")],
      .goStmt (.funcVal ⟨"pollerLoop_F"⟩ #[]) #[.var (vid "pollv")],
      .chanRecv #[.var (vid "z")] (.var (vid "donev")) .int
    ]
}

private def pollerProgram : GoCore.Program := {
  funcs := #[pollerSendOneFunction, pollerLoopFunction, pollerMainFunction]
}

/-! ### Waiter-queue priority (S2 audit response, major findings):
gc consults parked waiters BEFORE the buffer. Stream-pinned pool runs
— deterministic given the stream — discriminate handoff/refill from
the old buffer-transit model; go-run oracle values recorded per pin.
Streams [1,1] drive the worker to park FIRST (pick the worker at the
two scheduling points); [] leaves the worker unstarted at main's
decision point. -/

private def prioRecvOutWorkerFunction : GoCore.Func := {
  id := ⟨"prioRecvOutWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int },
            { id := vid "out", typ := .chan .both .int }],
  results := #[],
  body := .block
    #[{ id := vid "v", typ := .int }]
    #[
      .chanRecv #[.var (vid "v")] (.var (vid "ch")) .int,
      .chanSend (.var (vid "out")) (.var (vid "v")) .int
    ]
}

-- go oracle (handoff): parked receiver + buffered send -> DIRECT
-- handoff, len stays 0 => 1*100 + 0*10 = 100 (old model buffered:
-- len 1 => 110).
private def prioSendHandoffMainFunction : GoCore.Func := {
  id := ⟨"prioSendHandoffMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "outv", typ := .chan .both .int },
      { id := vid "l", typ := .int },
      { id := vid "r", typ := .int }]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 2)),
      .makeChan (.var (vid "outv")) .int (some (.intLit 1)),
      .goStmt (.funcVal ⟨"prioRecvOutWorker_F"⟩ #[]) #[.var (vid "chv"), .var (vid "outv")],
      .chanSend (.var (vid "chv")) (.intLit 1) .int,
      .assign (.var (vid "l")) (.length (.var (vid "chv")) (some (.chan .both .int))),
      .chanRecv #[.var (vid "r")] (.var (vid "outv")) .int,
      .assign (.var (vid "z"))
        (.add (.mul (.var (vid "r")) (.intLit 100)) (.mul (.var (vid "l")) (.intLit 10)))
    ]
}

private def prioSendSendWorkerFunction : GoCore.Func := {
  id := ⟨"prioSendSendWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int },
            { id := vid "out", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .chanSend (.var (vid "ch")) (.intLit 9) .int,
    .chanSend (.var (vid "out")) (.intLit 1) .int
  ]
}

-- go oracle (refill): receive against a parked sender over a FULL
-- buffer takes the head AND refills from the sender in one step —
-- len stays 1 => 5*1000 + 1*100 + 9*10 + 1 = 5191 (old model: len 0
-- until the sender's separate room-wake => 5091).
private def prioRecvRefillMainFunction : GoCore.Func := {
  id := ⟨"prioRecvRefillMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "outv", typ := .chan .both .int },
      { id := vid "l", typ := .int },
      { id := vid "r", typ := .int },
      { id := vid "r2", typ := .int },
      { id := vid "o", typ := .int }]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 1)),
      .makeChan (.var (vid "outv")) .int (some (.intLit 1)),
      .chanSend (.var (vid "chv")) (.intLit 5) .int,
      .goStmt (.funcVal ⟨"prioSendSendWorker_F"⟩ #[]) #[.var (vid "chv"), .var (vid "outv")],
      .chanRecv #[.var (vid "r")] (.var (vid "chv")) .int,
      .assign (.var (vid "l")) (.length (.var (vid "chv")) (some (.chan .both .int))),
      .chanRecv #[.var (vid "r2")] (.var (vid "chv")) .int,
      .chanRecv #[.var (vid "o")] (.var (vid "outv")) .int,
      .assign (.var (vid "z"))
        (.add (.mul (.var (vid "r")) (.intLit 1000))
          (.add (.mul (.var (vid "l")) (.intLit 100))
            (.add (.mul (.var (vid "r2")) (.intLit 10)) (.var (vid "o")))))
    ]
}

private def prioSendSevenWorkerFunction : GoCore.Func := {
  id := ⟨"prioSendSevenWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.chanSend (.var (vid "ch")) (.intLit 7) .int]
}

-- go oracle: a select WITH default sees a parked sender (selectgo
-- consults the sudog queues) => communication case, 7. Old model:
-- cell-blind readiness took default => 99.
private def prioSelectDefaultRecvMainFunction : GoCore.Func := {
  id := ⟨"prioSelectDefaultRecvMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"prioSendSevenWorker_F"⟩ #[]) #[.var (vid "chv")],
      .selectStmt #[
        (.recv #[.var (vid "z")] (.var (vid "chv")) .int, .seqn #[])
      ] (some (.assign (.var (vid "z")) (.intLit 99)))
    ]
}

private def prioRecvForwardWorkerFunction : GoCore.Func := {
  id := ⟨"prioRecvForwardWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int },
            { id := vid "out", typ := .chan .both .int }],
  results := #[],
  body := .block
    #[{ id := vid "v", typ := .int }]
    #[
      .chanRecv #[.var (vid "v")] (.var (vid "ch")) .int,
      .chanSend (.var (vid "out")) (.var (vid "v")) .int
    ]
}

-- go oracle: a select WITH default sees a parked receiver on its SEND
-- clause => communication case, worker forwards 3 => 10 + 3 = 13.
-- Old model: default => 99.
private def prioSelectDefaultSendMainFunction : GoCore.Func := {
  id := ⟨"prioSelectDefaultSendMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "outv", typ := .chan .both .int },
      { id := vid "o", typ := .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .makeChan (.var (vid "outv")) .int (some (.intLit 1)),
      .goStmt (.funcVal ⟨"prioRecvForwardWorker_F"⟩ #[]) #[.var (vid "chv"), .var (vid "outv")],
      .selectStmt #[
        (.send (.var (vid "chv")) (.intLit 3) .int,
          .seqn #[
            .chanRecv #[.var (vid "o")] (.var (vid "outv")) .int,
            .assign (.var (vid "z")) (.add (.intLit 10) (.var (vid "o")))
          ])
      ] (some (.assign (.var (vid "z")) (.intLit 99)))
    ]
}

-- S2 convergence round (CRITICAL): an arriving SELECT must take the
-- closed CELL semantics, never a pairing — gc checks closed before any
-- waiter dequeue. Stream [1,1] parks the worker BEFORE main closes and
-- selects (the schedule the strict lane's four streams never realize).

private def closedRecvWorkerFunction : GoCore.Func := {
  id := ⟨"closedRecvWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .block
    #[{ id := vid "v", typ := .int }, { id := vid "okv", typ := .bool }]
    #[.chanRecv #[.var (vid "v"), .var (vid "okv")] (.var (vid "ch")) .int]
}

-- go oracle: close precedes the select in program order => the send
-- clause panics "send on closed channel" under EVERY schedule (probed
-- 200000/200000). The waiter-blind bug paired with the parked receiver
-- instead => 103.
private def closedSelSendMainFunction : GoCore.Func := {
  id := ⟨"closedSelSendMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"closedRecvWorker_F"⟩ #[]) #[.var (vid "chv")],
      .closeChan (.var (vid "chv")),
      .selectStmt #[
        (.send (.var (vid "chv")) (.intLit 3) .int,
          .assign (.var (vid "z")) (.intLit 103))
      ] (some (.assign (.var (vid "z")) (.intLit 99)))
    ]
}

private def closedSendWorkerFunction : GoCore.Func := {
  id := ⟨"closedSendWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.chanSend (.var (vid "ch")) (.intLit 7) .int]
}

-- go oracle: the recv clause on a closed channel is the drained zero
-- with ok=false (=> 5); the parked sender is close-woken into its own
-- panic, never delivered. The waiter-blind bug handed the select the
-- parked sender's 7 with ok=true => 7100.
-- BUG-045/BUG-046: the closed-guard-past-parked-sender shape is
-- correctly raceDetected for BOTH waiter kinds — the plain send's
-- entry read AND (BUG-046, reversing this comment's original false
-- "selectgo performs no chan-object access" claim) the select-send's
-- POLL read (selectgo pass 1 racereadpc, select.go:288) each conflict
-- with the close's write when unordered. The shape below is TSan-red
-- 30/30; its pin expects race. Invariant (iv)'s
-- arriving-select-past-parked-sender guard is therefore
-- detector-unreachable in race-free programs for ANY parked-sender
-- kind (an HB-ordered close hits sclose/send-on-closed at the poll
-- instead of parking); the green twin below exercises the poll read
-- plus a close race-free via the op-x-select pairing order.
private def closedSelSendWorkerFunction : GoCore.Func := {
  id := ⟨"closedSelSendWorker_F"⟩,
  args := #[{ id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.selectStmt #[
    (.send (.var (vid "ch")) (.intLit 7) .int, .seqn #[])] none]
}

private def closedSelRecvMainFunction : GoCore.Func := {
  id := ⟨"closedSelRecvMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "v", typ := .int }, { id := vid "okv", typ := .bool }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"closedSendWorker_F"⟩ #[]) #[.var (vid "chv")],
      .closeChan (.var (vid "chv")),
      .selectStmt #[
        (.recv #[.var (vid "v"), .var (vid "okv")] (.var (vid "chv")) .int,
          .ifThenElse (.var (vid "okv"))
            (.assign (.var (vid "z"))
              (.add (.mul (.var (vid "v")) (.intLit 1000)) (.intLit 100)))
            (.assign (.var (vid "z"))
              (.add (.mul (.var (vid "v")) (.intLit 1000)) (.intLit 5))))
      ] none
    ]
}

-- The race-free guard twin (BUG-045 comment above): identical shape,
-- worker parked on a single-clause SELECT-send.
private def closedSelRecvSelWaiterMainFunction : GoCore.Func := {
  id := ⟨"closedSelRecvSelWaiterMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int },
      { id := vid "v", typ := .int }, { id := vid "okv", typ := .bool }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"closedSelSendWorker_F"⟩ #[]) #[.var (vid "chv")],
      .closeChan (.var (vid "chv")),
      .selectStmt #[
        (.recv #[.var (vid "v"), .var (vid "okv")] (.var (vid "chv")) .int,
          .ifThenElse (.var (vid "okv"))
            (.assign (.var (vid "z"))
              (.add (.mul (.var (vid "v")) (.intLit 1000)) (.intLit 100)))
            (.assign (.var (vid "z"))
              (.add (.mul (.var (vid "v")) (.intLit 1000)) (.intLit 5))))
      ] none
    ]
}

-- BUG-046 green twin: main receives FROM the parked select-send (the
-- op-x-select pairing joins the clocks), so the later close is ordered
-- after the worker's poll read — race-free, value 7, and the poll-read
-- machinery is exercised on a green path.
private def selSendPairedCloseMainFunction : GoCore.Func := {
  id := ⟨"selSendPairedCloseMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .goStmt (.funcVal ⟨"closedSelSendWorker_F"⟩ #[]) #[.var (vid "chv")],
      .chanRecv #[.var (vid "z")] (.var (vid "chv")) .int,
      .closeChan (.var (vid "chv"))
    ]
}

private def prioProgram : GoCore.Program := {
  funcs := #[prioRecvOutWorkerFunction, prioSendHandoffMainFunction,
    prioSendSendWorkerFunction, prioRecvRefillMainFunction,
    prioSendSevenWorkerFunction, prioSelectDefaultRecvMainFunction,
    prioRecvForwardWorkerFunction, prioSelectDefaultSendMainFunction,
    closedRecvWorkerFunction, closedSelSendMainFunction,
    closedSendWorkerFunction, closedSelRecvMainFunction,
    closedSelSendWorkerFunction, closedSelRecvSelWaiterMainFunction,
    selSendPairedCloseMainFunction]
}

/-! ### Race detection (channels arc slice 3, D2+D3(b)): stream-pinned
pool runs of racy programs — refusal must be `raceDetected` on every
tested stream when the race executes on every schedule, and the
exit-no-sync shape pins the SCHEDULE-DEPENDENT refusal the corpus
cannot express (main-first schedules never execute the child's write:
value leaf under [], race leaf under [1] — one racy leaf poisons the
CASE, which is the slice-4 enumerator's job; recorded in the design
note). -/

-- Slice 4 (L2 live): the WAKE-path head-commit discriminator — a
-- parked select whose channels BOTH become ready via closes (closes
-- never pair, so the wake is cell-based). The b-clause is listed FIRST:
-- a wake that head-commits the first wake-ready clause gives 2 on the
-- park-then-both-closes schedule REGARDLESS of further stream content,
-- while a (forbidden) re-randomizing wake would consume the next pick
-- and could give 1 — the trailing 1s in the pinned stream are the
-- discriminator.
private def wakeMultiWorkerFunction : GoCore.Func := {
  id := ⟨"wakeMultiWorker_F"⟩,
  args := #[{ id := vid "a", typ := .chan .both .int },
            { id := vid "b", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[.closeChan (.var (vid "a")), .closeChan (.var (vid "b"))]
}

private def wakeMultiMainFunction : GoCore.Func := {
  id := ⟨"wakeMultiMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "av", typ := .chan .both .int },
      { id := vid "bv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "av")) .int (some (.intLit 1)),
      .makeChan (.var (vid "bv")) .int (some (.intLit 1)),
      .goStmt (.funcVal ⟨"wakeMultiWorker_F"⟩ #[]) #[.var (vid "av"), .var (vid "bv")],
      .selectStmt #[
        (.recv #[] (.var (vid "bv")) .int, .assign (.var (vid "z")) (.intLit 2)),
        (.recv #[] (.var (vid "av")) .int, .assign (.var (vid "z")) (.intLit 1))
      ] none
    ]
}

private def raceStoreWorkerFunction : GoCore.Func := {
  id := ⟨"raceStoreWorker_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int },
            { id := vid "done", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .assign (.addr (.var (vid "p"))) (.intLit 1),
    .chanSend (.var (vid "done")) (.intLit 0) .int
  ]
}

-- Write/write on every schedule: main's store to x is sequenced before
-- its receive; the worker's store before its send — HB-unordered under
-- every pick sequence.
private def raceWriteWriteMainFunction : GoCore.Func := {
  id := ⟨"raceWriteWriteMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"raceStoreWorker_F"⟩ #[]) #[.ref (vid "x"), .var (vid "donev")],
      .assign (.var (vid "x")) (.intLit 2),
      .chanRecv #[] (.var (vid "donev")) .int,
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

private def raceStoreOnlyWorkerFunction : GoCore.Func := {
  id := ⟨"raceStoreOnlyWorker_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int }],
  results := #[],
  body := .seqn #[.assign (.addr (.var (vid "p"))) (.intLit 7)]
}

-- Exit-no-sync: goroutine exit is NOT synchronized-before anything
-- (go_mem), so when the child's write executes before main's read the
-- run must refuse — but a main-first schedule never runs the child at
-- all (main returns, the spawned write is discarded) and the run is a
-- legitimate value leaf. Both leaves pinned below.
private def raceExitNoSyncMainFunction : GoCore.Func := {
  id := ⟨"raceExitNoSyncMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int }]
    #[
      .goStmt (.funcVal ⟨"raceStoreOnlyWorker_F"⟩ #[]) #[.ref (vid "x")],
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

-- The rendezvous edge, machine-level: the worker's store is ordered
-- before main's read THROUGH the unbuffered send/recv pairing — green
-- on every stream (the corpus litmus lane pins the other edges).
private def raceHbWorkerFunction : GoCore.Func := {
  id := ⟨"raceHbWorker_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int },
            { id := vid "done", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .assign (.addr (.var (vid "p"))) (.intLit 9),
    .chanSend (.var (vid "done")) (.intLit 0) .int
  ]
}

private def raceHbGreenMainFunction : GoCore.Func := {
  id := ⟨"raceHbGreenMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"raceHbWorker_F"⟩ #[]) #[.ref (vid "x"), .var (vid "donev")],
      .chanRecv #[] (.var (vid "donev")) .int,
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

private def raceProgram : GoCore.Program := {
  funcs := #[raceStoreWorkerFunction, raceWriteWriteMainFunction,
    raceStoreOnlyWorkerFunction, raceExitNoSyncMainFunction,
    raceHbWorkerFunction, raceHbGreenMainFunction]
}

/-! ### BUG-433: channel traffic BEFORE the first `go` statement

A buffered channel of capacity ≥ 2 that the single-goroutine phase leaves non-empty: the
detector's send/receive counters must stand where the buffer's ring stands
(`RaceState.seedChans`). Three shapes, each enumerated over all schedules below: the race-free
program of the bug's corpus row (one answer, no `race` member), the racy program of its entry
(no member where the child's write is read unflagged), and the race-free program entered
through `$pkginit` (the send made with no detector state at all). -/

-- Two receives, THEN the read of `*p`, then the close: the second receive takes main's second
-- send, which follows main's write.
private def bug433FreeWorkerFunction : GoCore.Func := {
  id := ⟨"bug433FreeWorker_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int },
            { id := vid "ch", typ := .chan .both .int },
            { id := vid "done", typ := .chan .both .int }],
  results := #[],
  body := .block
    #[{ id := vid "t", typ := .int }]
    #[
      .chanRecv #[] (.var (vid "ch")) .int,
      .chanRecv #[] (.var (vid "ch")) .int,
      .assign (.var (vid "t")) (.deref (.var (vid "p")) .int),
      .closeChan (.var (vid "done"))
    ]
}

private def bug433FreeMainFunction : GoCore.Func := {
  id := ⟨"bug433FreeMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int },
      { id := vid "chv", typ := .chan .both .int },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 2)),
      .chanSend (.var (vid "chv")) (.intLit 1) .int,
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"bug433FreeWorker_F"⟩ #[])
        #[.ref (vid "x"), .var (vid "chv"), .var (vid "donev")],
      .assign (.var (vid "x")) (.intLit 1),
      .chanSend (.var (vid "chv")) (.intLit 2) .int,
      .chanRecv #[] (.var (vid "donev")) .int,
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

-- The child writes `*p` and sends; main's receive takes the element MAIN sent before the spawn,
-- so nothing orders the child's write before main's read.
private def bug433RacyWorkerFunction : GoCore.Func := {
  id := ⟨"bug433RacyWorker_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int },
            { id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .assign (.addr (.var (vid "p"))) (.intLit 1),
    .chanSend (.var (vid "ch")) (.intLit 2) .int
  ]
}

private def bug433RacyMainFunction : GoCore.Func := {
  id := ⟨"bug433RacyMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "x", typ := .int },
      { id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int (some (.intLit 2)),
      .chanSend (.var (vid "chv")) (.intLit 1) .int,
      .goStmt (.funcVal ⟨"bug433RacyWorker_F"⟩ #[]) #[.ref (vid "x"), .var (vid "chv")],
      .chanRecv #[] (.var (vid "chv")) .int,
      .assign (.var (vid "z")) (.var (vid "x"))
    ]
}

private def bug433Program : GoCore.Program := {
  funcs := #[bug433FreeWorkerFunction, bug433FreeMainFunction,
    bug433RacyWorkerFunction, bug433RacyMainFunction]
}

-- The same race-free shape with the channel (global 0) and `x` (global 1) at package level and
-- the first send made by `$pkginit`.
private def bug433InitFunction : GoCore.Func := {
  id := GoCore.pkgInitFuncId,
  args := #[],
  results := #[],
  body := .seqn #[
    .makeChan (.addr (.global 0)) .int (some (.intLit 2)),
    .chanSend (.deref (.global 0) (.chan .both .int)) (.intLit 1) .int
  ]
}

private def bug433InitMainFunction : GoCore.Func := {
  id := ⟨"bug433InitMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "donev")) .int none,
      .goStmt (.funcVal ⟨"bug433FreeWorker_F"⟩ #[])
        #[.global 1, .deref (.global 0) (.chan .both .int), .var (vid "donev")],
      .assign (.addr (.global 1)) (.intLit 1),
      .chanSend (.deref (.global 0) (.chan .both .int)) (.intLit 2) .int,
      .chanRecv #[] (.var (vid "donev")) .int,
      .assign (.var (vid "z")) (.deref (.global 1) .int)
    ]
}

private def bug433InitProgram : GoCore.Program := {
  funcs := #[bug433FreeWorkerFunction, bug433InitMainFunction, bug433InitFunction],
  globals := #[{ name := "ch", typ := .chan .both .int }, { name := "x", typ := .int }]
}

private def wakeMultiProgram : GoCore.Program := {
  funcs := #[wakeMultiWorkerFunction, wakeMultiMainFunction]
}

/-! ### Sync primitives (spec-parity slice 2): pool pins for behaviors
no corpus lane can express (the schedule-pinned classes). -/

private def syncWgWaiterFunction : GoCore.Func := {
  id := ⟨"syncWgWaiter_F"⟩,
  args := #[{ id := vid "wgp", typ := .pointer (.sync .waitGroup) }],
  results := #[],
  body := .seqn #[.syncStmt .wgWait #[.var (vid "wgp")] #[]]
}

private def syncWgMisuseMainFunction : GoCore.Func := {
  id := ⟨"syncWgMisuseMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "wg", typ := .sync .waitGroup }]
    #[
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit 1] #[],
      .goStmt (.funcVal ⟨"syncWgWaiter_F"⟩ #[]) #[.ref (vid "wg")],
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit (-1)] #[],
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit 1] #[],
      .assign (.var (vid "z")) (.intLit 1)
    ]
}

private def syncMuWorkerFunction : GoCore.Func := {
  id := ⟨"syncMuWorker_F"⟩,
  args := #[{ id := vid "mp", typ := .pointer (.sync .mutex) },
            { id := vid "done", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .syncStmt .lock #[.var (vid "mp")] #[],
    .syncStmt .unlock #[.var (vid "mp")] #[],
    .chanSend (.var (vid "done")) (.intLit 5) .int]
}

private def syncMuWakeMainFunction : GoCore.Func := {
  id := ⟨"syncMuWakeMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "mu", typ := .sync .mutex },
      { id := vid "donev", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "donev")) .int none,
      .syncStmt .lock #[.ref (vid "mu")] #[],
      .goStmt (.funcVal ⟨"syncMuWorker_F"⟩ #[]) #[.ref (vid "mu"), .var (vid "donev")],
      .syncStmt .unlock #[.ref (vid "mu")] #[],
      .chanRecv #[.var (vid "z")] (.var (vid "donev")) .int
    ]
}

private def syncWgWaiterSendFunction : GoCore.Func := {
  id := ⟨"syncWgWaiterSend_F"⟩,
  args := #[{ id := vid "wgp", typ := .pointer (.sync .waitGroup) },
            { id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .syncStmt .wgWait #[.var (vid "wgp")] #[],
    .chanSend (.var (vid "ch")) (.intLit 1) .int]
}

/-- The REUSE-WINDOW discriminator (audit fix round 2026-08-10, the
verifier's two-waiter shape): W1 waits and then hands main an HB edge
over the channel; W2 only waits. On the stream that parks BOTH waiters
before main's zeroing Done, the post-window `Add(1)` runs with W1's
first-waiter sema WRITE HB-covered (the channel handoff) and W2 still
parked — so no race fires, and a resume-time waiter retirement would
panic in the ADDER ("Add called concurrently with Wait") where gc's
ADD side is silent (waitgroup.go:135 resets the wait count inside the
zeroing Add, before the semreleases). Precision (delta-review round
2): gc's misuse detection moves to the WAITER (waitgroup.go:213),
which CAN panic in the general window on other schedules; THIS shape's
channel handoff forces the woken waiter to have resumed before the
Adds — that causal claim covers W1 only; W2 (a bare Wait, not
channel-ordered) is excluded from the panic EMPIRICALLY (the round-2
verifier's 5400-run probe of this shape found no waiter-side panic),
not by a forcing edge — so gc is clean on this shape end-to-end
(probed); the general waiter-side panic is the recorded §8
narrowing. -/
private def syncWgReuseMainFunction : GoCore.Func := {
  id := ⟨"syncWgReuseMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "wg", typ := .sync .waitGroup },
      { id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit 1] #[],
      .goStmt (.funcVal ⟨"syncWgWaiterSend_F"⟩ #[]) #[.ref (vid "wg"), .var (vid "chv")],
      .goStmt (.funcVal ⟨"syncWgWaiter_F"⟩ #[]) #[.ref (vid "wg")],
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit (-1)] #[],
      .chanRecv #[.var (vid "z")] (.var (vid "chv")) .int,
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit 1] #[],
      .syncStmt .wgAdd #[.ref (vid "wg"), .intLit (-1)] #[]
    ]
}

private def syncXUnlockW1Function : GoCore.Func := {
  id := ⟨"syncXUnlockW1_F"⟩,
  args := #[{ id := vid "mp", typ := .pointer (.sync .mutex) }],
  results := #[],
  body := .seqn #[.syncStmt .unlock #[.var (vid "mp")] #[]]
}

private def syncXUnlockW2Function : GoCore.Func := {
  id := ⟨"syncXUnlockW2_F"⟩,
  args := #[{ id := vid "mp", typ := .pointer (.sync .mutex) },
            { id := vid "gp", typ := .pointer .int },
            { id := vid "ch", typ := .chan .both .int }],
  results := #[],
  body := .seqn #[
    .syncStmt .lock #[.var (vid "mp")] #[],
    .chanSend (.var (vid "ch")) (.deref (.var (vid "gp")) .int) .int]
}

/-- The U5 divergence pin (RE-ENCODED at delta-review round 2,
2026-08-10 — the first version published BEFORE the spawns, so the
spawn edge HB-ordered the pair under ANY release rule: a vacuous pin
with a false oracle claim; delta-review verifiers .tmp/verify-f2 +
.tmp/verify/u5disc constructed this correct shape and mutation-tested
the model). The shape: BOTH goroutines spawn while main holds the
lock and BEFORE the publish, so neither inherits an HB edge over the
write; main publishes, releases (the merge keeps main's clock in
semA), and re-acquires; W1 — which never acquired — performs the
owner-free unlock (probe p09: legal); W2 then locks and reads the
published value. Under the MERGE release semA still carries main's
critical section at W2's acquire, so the read is HB-ordered and the
run is GREEN — the memory-model sentence verbatim. gc's TSan hook is
overwrite `race.Release`: W1's unlock REPLACES semA with W1's clock
(which predates the write), and `go run -race` reports a DATA RACE on
exactly this shape (delta-review probes: 3/3 runs, exit 66, on
go1.26.5 with the interleaving forced by delays; the machine realizes
it by stream instead). TSan-red/ours-green — the recorded U5
narrowing; un-lane-able as a corpus row (mixed oracle). -/
private def syncXUnlockMainFunction : GoCore.Func := {
  id := ⟨"syncXUnlockMain_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "mu", typ := .sync .mutex },
      { id := vid "g", typ := .int },
      { id := vid "chv", typ := .chan .both .int }]
    #[
      .makeChan (.var (vid "chv")) .int none,
      .syncStmt .lock #[.ref (vid "mu")] #[],
      .goStmt (.funcVal ⟨"syncXUnlockW1_F"⟩ #[]) #[.ref (vid "mu")],
      .goStmt (.funcVal ⟨"syncXUnlockW2_F"⟩ #[]) #[.ref (vid "mu"), .ref (vid "g"), .var (vid "chv")],
      .assign (.var (vid "g")) (.intLit 1),
      .syncStmt .unlock #[.ref (vid "mu")] #[],
      .syncStmt .lock #[.ref (vid "mu")] #[],
      .chanRecv #[.var (vid "z")] (.var (vid "chv")) .int
    ]
}

private def syncEvalProgram : GoCore.Program := {
  funcs := #[syncWgWaiterFunction, syncWgMisuseMainFunction,
    syncMuWorkerFunction, syncMuWakeMainFunction,
    syncWgWaiterSendFunction, syncWgReuseMainFunction,
    syncXUnlockW1Function, syncXUnlockW2Function,
    syncXUnlockMainFunction]
}

private def coreMapBasicFunction : GoCore.Func := {
  id := ⟨"map_basic_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "nilMap", typ := .map .int .int },
      { id := vid "m", typ := .map .int .int },
      { id := vid "alias", typ := .map .int .int },
      { id := vid "v", typ := .int },
      { id := vid "ok", typ := .bool }
    ]
    #[
      .makeMap (.var (vid "m")) .int .int (some (.intLit 2)),
      .assign (.var (vid "alias")) (.var (vid "m")),
      .mapAssign (.var (vid "m")) (.intLit 3) (.intLit 10) .int .int,
      .mapAssign (.var (vid "alias")) (.intLit 3) (.intLit 7) .int .int,
      .mapLookup (.var (vid "v")) (.var (vid "ok")) (.var (vid "m")) (.intLit 3) .int .int,
      .assign (.var (vid "z"))
        (.add
          (.add
            (.add
              (.mul (.length (.var (vid "m"))) (.intLit 1000))
              (.mul (.mapGet (.var (vid "nilMap")) (.intLit 9) .int .int) (.intLit 100)))
            (.mul (.var (vid "v")) (.intLit 10)))
          (.mapGet (.var (vid "m")) (.intLit 4) .int .int)
        )
    ]
}

private def coreStringFunction : GoCore.Func := {
  id := ⟨"string_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "empty", typ := .string },
      { id := vid "s", typ := .string },
      { id := vid "t", typ := .string },
      { id := vid "p", typ := .pointer .string }
    ]
    #[
      .assign (.var (vid "s")) (coreStringLit "hi"),
      .assign (.var (vid "t")) (.add (.var (vid "s")) (coreStringLit "!")),
      .assign (.var (vid "p")) (.ref (vid "t")),
      .assign (.addr (.var (vid "p"))) (coreStringLit "go"),
      .assign (.var (vid "z"))
        (.add
          (.add
            (.mul (.length (.var (vid "empty"))) (.intLit 100))
            (.mul (.length (.var (vid "s"))) (.intLit 10)))
          (.length (.deref (.var (vid "p")) .string)))
    ]
}

private def coreStringByteLenFunction : GoCore.Func := {
  id := ⟨"string_byte_len_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .assign (.var (vid "z")) (.length (coreStringLit "h\u00e9llo"))
}

private def coreStringIndexFunction : GoCore.Func := {
  id := ⟨"string_index_F"⟩,
  args := #[],
  results := #[{ id := vid "a", typ := .int .uint8 }, { id := vid "b", typ := .int .uint8 }],
  body := .block
    #[{ id := vid "s", typ := .string }]
    #[
      .assign (.var (vid "s")) (coreStringLit "h\u00e9"),
      .assign (.var (vid "a")) (.indexGet (.var (vid "s")) (.intLit 1)),
      .assign (.var (vid "b")) (.indexGet (.var (vid "s")) (.intLit 2))
    ]
}

private def coreStringSliceFunction : GoCore.Func := {
  id := ⟨"string_slice_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "s", typ := .string }, { id := vid "t", typ := .string }]
    #[
      .assign (.var (vid "s")) (coreStringLit "h\u00e9"),
      .assign (.var (vid "t")) (.slice (.var (vid "s")) (.intLit 1) (.intLit 2) none),
      .assign (.var (vid "z"))
        (.add
          (.mul (.length (.var (vid "t"))) (.intLit 100))
          (.convert .int (.indexGet (.var (vid "t")) (.intLit 0))))
    ]
}

private def coreStringByteConversionFunction : GoCore.Func := {
  id := ⟨"string_byte_conversion_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "s", typ := .string },
      { id := vid "bs", typ := .slice (.int .uint8) },
      { id := vid "t", typ := .string }
    ]
    #[
      .assign (.var (vid "s")) (coreStringByteLit #[65, 255, 10, 195, 169]),
      .assign (.var (vid "bs")) (.bytesFromString (.var (vid "s"))),
      .assign (.addr (.indexAddr (.var (vid "bs")) (.intLit 0))) (.intLit 66),
      .assign (.var (vid "t")) (.stringFromByteSlice (.var (vid "bs"))),
      .assign (.var (vid "z"))
        (.add
          (.add
            (.mul (.length (.var (vid "bs"))) (.intLit 1000000))
            (.mul (.convert .int (.indexGet (.var (vid "s")) (.intLit 0))) (.intLit 10000)))
          (.add
            (.mul (.convert .int (.indexGet (.var (vid "t")) (.intLit 0))) (.intLit 100))
            (.convert .int (.indexGet (.var (vid "t")) (.intLit 1)))))
    ]
}

private def coreStringRuneConversionFunction : GoCore.Func := {
  id := ⟨"string_rune_conversion_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "s", typ := .string },
      { id := vid "t", typ := .string },
      { id := vid "bad", typ := .string }
    ]
    #[
      .assign (.var (vid "s")) (.stringFromRune (.intLit 65)),
      .assign (.var (vid "t")) (.stringFromRune (.intLit 255 (.uint8))),
      .assign (.var (vid "bad")) (.stringFromRune (.intLit (-1))),
      .assign (.var (vid "z"))
        (.add
          (.add
            (.mul (.length (.var (vid "s"))) (.intLit 1000000))
            (.mul (.convert .int (.indexGet (.var (vid "s")) (.intLit 0))) (.intLit 10000)))
          (.add
            (.add
              (.mul (.length (.var (vid "t"))) (.intLit 1000))
              (.mul (.convert .int (.indexGet (.var (vid "t")) (.intLit 0))) (.intLit 10)))
            (.length (.var (vid "bad")))))
    ]
}

private def coreNewFunction : GoCore.Func := {
  id := ⟨"new_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "p", typ := .pointer .int },
      { id := vid "s", typ := .pointer (.slice .int) }
    ]
    #[
      .allocNew (.var (vid "p")) (.defaultValue .int) .int,
      .assign (.addr (.var (vid "p"))) (.intLit 7),
      .allocNew (.var (vid "s")) (.defaultValue (.slice .int)) (.slice .int),
      .assign (.var (vid "z"))
        (.add
          (.mul (.deref (.var (vid "p")) .int) (.intLit 10))
          (.length (.deref (.var (vid "s")) (.slice .int))))
    ]
}

private def coreNilMapAssignFunction : GoCore.Func := {
  id := ⟨"nil_map_assign_F"⟩,
  args := #[],
  results := #[],
  body := .block
    #[{ id := vid "m", typ := .map .int .int }]
    #[
      .mapAssign (.var (vid "m")) (.intLit 1) (.intLit 2) .int .int
    ]
}

private def coreSliceBoundsFunction : GoCore.Func := {
  id := ⟨"slice_bounds_F"⟩,
  args := #[],
  results := #[],
  body := .block
    #[{ id := vid "a", typ := .array 2 .int }]
    #[
      .assign (.var (vid "a")) (.arrayLit 2 .int #[(0, .intLit 1), (1, .intLit 2)]),
      .assign (.var (vid "a")) (.slice (.ref (vid "a")) (.intLit 0) (.intLit 3) none)
    ]
}

private def coreNilDerefFunction : GoCore.Func := {
  id := ⟨"nil_deref_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "p", typ := .pointer .int }]
    #[
      .assign (.var (vid "z")) (.deref (.var (vid "p")) .int)
    ]
}

private def coreDivideByZeroFunction : GoCore.Func := {
  id := ⟨"divide_by_zero_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .assign (.var (vid "z")) (.div (.intLit 1) (.intLit 0))
}

private def coreIndexAddrBoundsFunction : GoCore.Func := {
  id := ⟨"index_addr_bounds_F"⟩,
  args := #[],
  results := #[],
  body := .block
    #[{ id := vid "a", typ := .array 2 .int }]
    #[
      .assign (.addr (.indexAddr (.ref (vid "a")) (.intLit 2))) (.intLit 7)
    ]
}

private def coreMismatchedEqualityFunction : GoCore.Func := {
  id := ⟨"mismatched_equality_F"⟩,
  args := #[],
  results := #[coreBoolParam "ok"],
  body := .assign (.var (vid "ok")) (.eqCmp .int (.intLit 0) (.boolLit false))
}

private def coreShiftIndexFunction : GoCore.Func := {
  id := ⟨"shiftIndex_F"⟩,
  args := #[{ id := vid "p", typ := .pointer .int }],
  results := #[coreParam "z"],
  body := .seqn #[
    .assign (.addr (.var (vid "p"))) (.intLit 1),
    .assign (.var (vid "z")) (.intLit 9)
  ]
}

private def coreCallTargetSequencingFunction : GoCore.Func := {
  id := ⟨"call_target_sequencing_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "i", typ := .int },
      { id := vid "a", typ := .array 2 .int }
    ]
    #[
      .assign (.var (vid "i")) (.intLit 0),
      .assign (.var (vid "a")) (.arrayLit 2 .int #[(0, .intLit 0), (1, .intLit 0)]),
      .call #[.addr (.indexAddr (.ref (vid "a")) (.var (vid "i")))] ⟨"shiftIndex_F"⟩ #[.ref (vid "i")],
      .assign (.var (vid "z"))
        (.add
          (.add
            (.mul (.indexGet (.var (vid "a")) (.intLit 0)) (.intLit 100))
            (.mul (.indexGet (.var (vid "a")) (.intLit 1)) (.intLit 10)))
          (.var (vid "i")))
    ]
}

private def coreAssignManySequencingFunction : GoCore.Func := {
  id := ⟨"assign_many_sequencing_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := .array 3 .int },
      { id := vid "s", typ := .slice .int },
      { id := vid "i", typ := .int }
    ]
    #[
      .assign (.var (vid "a")) (.arrayLit 3 .int #[(0, .intLit 0), (1, .intLit 0), (2, .intLit 0)]),
      .assign (.var (vid "s")) (.slice (.ref (vid "a")) (.intLit 0) (.intLit 3) none),
      .assign (.var (vid "i")) (.intLit 0),
      .assignMany
        #[.var (vid "i"), .addr (.indexAddr (.var (vid "s")) (.var (vid "i")))]
        #[.intLit 1, .intLit 2],
      .assign (.var (vid "z"))
        (.add
          (.mul (.var (vid "i")) (.intLit 1000))
          (.add
            (.mul (.indexGet (.var (vid "s")) (.intLit 0)) (.intLit 100))
            (.add
              (.mul (.indexGet (.var (vid "s")) (.intLit 1)) (.intLit 10))
              (.indexGet (.var (vid "s")) (.intLit 2)))))
    ]
}

private def coreIfReturnFunction : GoCore.Func := {
  id := ⟨"if_return_F"⟩,
  args := #[coreParam "x"],
  results := #[coreParam "z"],
  body := .seqn #[
    .assign (.var (vid "z")) (.intLit 100),
    .ifThenElse (.greaterCmp (.var (vid "x")) (.intLit 0))
      (.seqn #[
        .assign (.var (vid "z")) (.var (vid "x")),
        .returnStmt
      ])
      (.assign (.var (vid "z")) (.sub (.intLit 0) (.var (vid "x")))),
    .assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 100))
  ]
}

private def coreBreakContinueFunction : GoCore.Func := {
  id := ⟨"break_continue_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "i", typ := .int }]
    #[
      .assign (.var (vid "i")) (.intLit 0),
      .assign (.var (vid "z")) (.intLit 0),
      .while (.lessCmp (.var (vid "i")) (.intLit 5))
        (.seqn #[
          .assign (.var (vid "i")) (.add (.var (vid "i")) (.intLit 1)),
          .ifThenElse (.eqCmp .int (.var (vid "i")) (.intLit 2))
            .continueStmt
            (.seqn #[]),
          .assign (.var (vid "z")) (.add (.var (vid "z")) (.var (vid "i"))),
          .ifThenElse (.eqCmp .int (.var (vid "i")) (.intLit 4))
            .breakStmt
            (.seqn #[])
        ])
    ]
}

private def expectIntResult (name : String) (result : Except Stop GoLean.GoCore.Readout)
    (expected : Int) : IO Bool := do
  match result with
  | .ok result =>
      if result.values == #[.int expected] then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: expected {expected}, got {repr result.values}"
        return false
  | .error err =>
      IO.eprintln s!"FAIL: {name}: expected success, got {repr err}"
      return false

private def expectTrue (name : String) (b : Bool) : IO Bool := do
  if b then
    IO.println s!"ok: {name}"
    return true
  else
    IO.eprintln s!"FAIL: {name}: condition is false"
    return false

private def expectBoolResult (name : String) (result : Except Stop GoLean.GoCore.Readout)
    (expected : Bool) : IO Bool := do
  match result with
  | .ok result =>
      if result.values == #[.bool expected] then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: expected {expected}, got {repr result.values}"
        return false
  | .error err =>
      IO.eprintln s!"FAIL: {name}: expected success, got {repr err}"
      return false

private def expectValues (name : String) (result : Except Stop GoLean.GoCore.Readout)
    (expected : Array GoValue) : IO Bool := do
  match result with
  | .ok result =>
      if result.values == expected then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: expected {repr expected}, got {repr result.values}"
        return false
  | .error err =>
      IO.eprintln s!"FAIL: {name}: expected success, got {repr err}"
      return false

private def expectErrorStatus (name : String) (result : Except Stop GoLean.GoCore.Readout)
    (expected : String) : IO Bool := do
  match result with
  | .ok result =>
      IO.eprintln s!"FAIL: {name}: expected {expected}, got {repr result}"
      return false
  | .error err =>
      if err.status == expected then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: expected {expected}, got {err.status}: {err.message}"
        return false

private def expectOk (name : String) (result : Except Stop GoLean.GoCore.Readout) :
    IO Bool := do
  match result with
  | .ok _ =>
      IO.println s!"ok: {name}"
      return true
  | .error err =>
      IO.eprintln s!"FAIL: {name}: expected success, got {repr err}"
      return false

/-- The lifted body of `func() { x++ }` (W5 §8): captures arrive as pointer
parameters, so the closure and its creator share the cell. -/
def coreClosureBodyFunction : GoCore.Func := {
  id := ⟨"main$lit0"⟩
  args := #[⟨vid "x$ptr", .pointer (.int .int)⟩]
  results := #[]
  body := .seqn #[
    .assign (.addr (.var (vid "x$ptr")))
      (.add (.deref (.var (vid "x$ptr")) (.int .int)) (.intLit 1 .int))]
}

/-- `x := 0; f := func(){ x++ }; f(); f(); return x` — the machine half of
`functions/closure-share`: TWO calls through one func value must both hit the
SAME captured cell, which is what capture-by-reference means. -/
def coreClosureShareFunction : GoCore.Func := {
  id := ⟨"closureShare"⟩
  args := #[]
  results := #[⟨vid "r", .int .int⟩]
  -- C4 (2026-10-01): `x` and `f` are the body block's declarations (were `.initialization`s).
  body := .block #[⟨vid "x", .int .int⟩, ⟨vid "f", .funcType [] [] false⟩] #[
    .assign (.var (vid "f")) (.funcVal ⟨"main$lit0"⟩ #[.ref (vid "x")]),
    .callValue #[] (.var (vid "f")) #[],
    .callValue #[] (.var (vid "f")) #[],
    .assign (.var (vid "r")) (.var (vid "x")),
    .returnStmt]
}

/-- The lifted body of `func(rp *int) { if recover() != nil { *rp = 7 } }` —
the canonical recover-er, receiving the captured address of a result cell. -/
def coreRecoverBodyFunction : GoCore.Func := {
  id := ⟨"main$rec0"⟩
  args := #[⟨vid "rp", .pointer (.int .int)⟩]
  results := #[]
  body := .seqn #[
    .ifThenElse
      (.neqCmp (.interface ⟨"empty_interface"⟩) .recoverCall (.nil none))
      (.assign (.addr (.var (vid "rp"))) (.intLit 7))
      (.seqn #[]),
    .returnStmt]
}

/-- `r := 0; defer rec(&r); panic("boom"); r` — the deferred call runs on
the panic path, `recover` cancels the unwind, and the function returns
normally with the named result the recover-er wrote (the unwinding arc). -/
def coreRecoverCatchFunction : GoCore.Func := {
  id := ⟨"recoverCatch"⟩
  args := #[]
  results := #[⟨vid "r", .int .int⟩]
  body := .seqn #[
    .deferCall (.funcVal ⟨"main$rec0"⟩ #[.ref (vid "r")]) #[],
    .panicStmt (.toInterface (.interface ⟨"empty_interface"⟩) .string (.stringLit (GoString.fromLeanString "boom"))),
    .returnStmt]
}

/-- Same recover-er drained on the NORMAL exit path: `recover` returns nil
(nothing is panicking), so the result keeps its assigned value. -/
def coreRecoverNormalNilFunction : GoCore.Func := {
  id := ⟨"recoverNormalNil"⟩
  args := #[]
  results := #[⟨vid "r", .int .int⟩]
  body := .seqn #[
    .deferCall (.funcVal ⟨"main$rec0"⟩ #[.ref (vid "r")]) #[],
    .assign (.var (vid "r")) (.intLit 5),
    .returnStmt]
}

/-- `panic(4)` with no recover: the chain unwinds to the entry frame and
aborts with panic status (message pinned by the differential). -/
def corePanicAbortFunction : GoCore.Func := {
  id := ⟨"panicAbort"⟩
  args := #[]
  results := #[⟨vid "r", .int .int⟩]
  body := .seqn #[
    .panicStmt (.toInterface (.interface ⟨"empty_interface"⟩) (.int .int) (.intLit 4 .int)),
    .returnStmt]
}

/-! ## Membership-lane enumerator pins (audit response, 2026-08-05)

F3: `appendGrowthCap` value pins. Before the membership lane, a
machine-side growth-formula regression flipped `slices/full-slice-cap-zero`
nondet→differential in the baseline; under the lane, Go staying inside the
window keeps the case PASS, so the formula needs its own machine-side pin.

F1: the status-discipline guardrail — a shape that appends into a
zero-cap window and panics on one specific capacity (`cap == 7`, i.e.
spill extra 3): the machine panics under streams Go can never realize,
and an `--expect-status ok` enumeration must FAIL loud, never bury the
panic member in the set.

F5: driver-agreement pins — `CLI.enumSetup`/`CLI.enumRunProgram`/
`CLI.enumPoolRun`/`CLI.enumInitRun` (and, slice 4, the stepwise
engine's `CLI.stepNeeds` consumption accountant) COPY
`runProgramPoolM`/`execProgLoop`/`runConfig`'s wiring (no
shared driver helper BY POLICY — the lane adds nothing to GoCore; the
old "GoCore stays bit-identical" wording was the membership slice's
own constraint, stale as a standing fact — arc-final audit F16,
2026-08-06; `seedGlobals` IS shared
— stream-independent setup); these tests pin the copies against the
originals: the single-run drivers' observations (`observationOfRun ∘
runProgramM`, the sequential driver, and `observationOfRun ∘
runProgramPoolM`, the pool driver — `native-json-run`'s engine is the
pool's `runProgramPoolOutIntsM`, CLI.lean, whose readout
`runProgramPoolM` projects) must be members of the enumerated set, per
consumption-site class (append spill;
map-range pick-next, including the panic-observation path; the
`$pkginit` init phase since the init slice). The go-side half of this
pin is the harness's per-case coupling check in
`scripts/diff-coverage`. -/

private def coreEnumCapPanicFunction : GoCore.Func := {
  id := ⟨"enum_cap_panic_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "s", typ := .slice .int },
      { id := vid "e", typ := .slice .int }
    ]
    #[
      .makeSlice (.var (vid "s")) .int (.intLit 0) (some (.intLit 0)),
      .makeSlice (.var (vid "e")) .int (.intLit 1) none,
      .appendSlice (.var (vid "s")) .int (.var (vid "s")) (.var (vid "e")),
      .ifThenElse (.eqCmp .int (.capacity (.var (vid "s"))) (.intLit 7))
        (.panicStmt (.toInterface (.interface ⟨"empty_interface"⟩) (.int .int) (.intLit 7 .int)))
        (.seqn #[]),
      .assign (.var (vid "z")) (.capacity (.var (vid "s")))
    ]
}

private def coreEnumFirstKeyFunction : GoCore.Func := {
  id := ⟨"enum_first_key_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "m", typ := .map .int .int },
      { id := vid "first", typ := .int }
    ]
    #[
      .makeMap (.var (vid "m")) .int .int none,
      .mapAssign (.var (vid "m")) (.intLit 1) (.intLit 10) .int .int,
      .mapAssign (.var (vid "m")) (.intLit 2) (.intLit 20) .int .int,
      .mapAssign (.var (vid "m")) (.intLit 3) (.intLit 30) .int .int,
      .assign (.var (vid "first")) (.intLit (-1)),
      .mapRange (some (vid "k")) none (.var (vid "m")) .int .int
        (.ifThenElse (.lessCmp (.var (vid "first")) (.intLit 0))
          (.assign (.var (vid "first")) (.var (vid "k")))
          (.seqn #[])),
      .assign (.var (vid "z")) (.var (vid "first"))
    ]
}

private def enumCapPanicProgram : GoCore.Program := { funcs := #[coreEnumCapPanicFunction] }

/-- G18 (2026-10-23): the DEFAULT tape's spill capacity through the arm itself — `make` a
slice of `elem` at `oldCap`/`oldCap`, append ONE element, read `cap`. Under the empty stream
slot 0 is gc's realized capacity (`appendSpillCapAt_zero`); these pin it end to end, with
the element's size and pointer scan computed in context. -/
private def coreAppendCapFunction (name : String) (elem : GoCore.Ty) (oldCap : Int) : GoCore.Func := {
  id := ⟨name⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "s", typ := .slice elem },
      { id := vid "e", typ := .slice elem }
    ]
    #[
      .makeSlice (.var (vid "s")) elem (.intLit oldCap) (some (.intLit oldCap)),
      .makeSlice (.var (vid "e")) elem (.intLit 1) none,
      .appendSlice (.var (vid "s")) elem (.var (vid "s")) (.var (vid "e")),
      .assign (.var (vid "z")) (.capacity (.var (vid "s")))
    ]
}
private def enumFirstKeyProgram : GoCore.Program := { funcs := #[coreEnumFirstKeyFunction] }

/-- Init-slice driver-agreement shape: `$pkginit` consumes choices (a
map-range pick) and writes the picked key into global cell 0; the
subject only reads the global. Pins that BOTH drivers run `$pkginit`
per stream — an enumerator that ran init once with a fixed stream, or a
driver that skipped seeding, diverges loudly here. -/
private def coreEnumInitPickInit : GoCore.Func := {
  id := GoCore.pkgInitFuncId,
  args := #[],
  results := #[],
  body := .block
    #[
      { id := vid "m", typ := .map .int .int },
      { id := vid "first", typ := .int }
    ]
    #[
      .makeMap (.var (vid "m")) .int .int none,
      .mapAssign (.var (vid "m")) (.intLit 1) (.intLit 10) .int .int,
      .mapAssign (.var (vid "m")) (.intLit 2) (.intLit 20) .int .int,
      .mapAssign (.var (vid "m")) (.intLit 3) (.intLit 30) .int .int,
      .assign (.var (vid "first")) (.intLit (-1)),
      .mapRange (some (vid "k")) none (.var (vid "m")) .int .int
        (.ifThenElse (.lessCmp (.var (vid "first")) (.intLit 0))
          (.assign (.var (vid "first")) (.var (vid "k")))
          (.seqn #[])),
      .assign (.addr (.global 0)) (.var (vid "first"))
    ]
}

private def coreEnumInitReadFunction : GoCore.Func := {
  id := ⟨"enum_init_read_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .assign (.var (vid "z")) (.deref (.global 0) .int)
}

private def enumInitPickProgram : GoCore.Program := {
  funcs := #[coreEnumInitReadFunction, coreEnumInitPickInit],
  globals := #[{ name := "g", typ := .int }]
}

/-- Init-panic shape (audit response 2026-08-05, C4): `$pkginit` panics
before the subject can run — the enumerator's init-phase panic branch
(`enumRunProgram`'s `.inr` arm) must surface it as the run's (only)
member, and the whole-program driver must agree. -/
private def coreEnumInitPanicInit : GoCore.Func := {
  id := GoCore.pkgInitFuncId,
  args := #[],
  results := #[],
  body := .panicStmt (.toInterface (.interface ⟨"empty_interface"⟩) .string
    (.stringLit { bytes := "init boom".toUTF8.data }))
}

private def enumInitPanicProgram : GoCore.Program := {
  funcs := #[coreEnumInitReadFunction, coreEnumInitPanicInit],
  globals := #[{ name := "g", typ := .int }]
}

private def enumerate (program : GoCore.Program) (name : String)
    (expectStatus : Option (List String)) : Except String CLI.EnumOutcome :=
  match CLI.enumSetup program name #[] with
  | .error err => .error s!"setup failed: {repr err}"
  | .ok ep =>
      -- Width 32: the append-spill site's bound at the cap-panic shape
      -- (oldCap 0, newLen 1) is appendSpillWidth 0 1 = 32 since the F2
      -- envelope widening (arc-final audit, 2026-08-06); map shapes
      -- need at most 3; pool sites (slice 4) are bounded by the
      -- goroutine count. Since slice 4 the engine is the stepwise
      -- pool explorer with mechanically-computed per-site bounds
      -- (`CLI.explore`) — width is the mechanical cap.
      CLI.explore ep 1000000 32 16 64 500000 expectStatus

private def expectNatEq (name : String) (actual expected : Nat) : IO Bool := do
  if actual == expected then
    IO.println s!"ok: {name}"
    return true
  else
    IO.eprintln s!"FAIL: {name}: expected {expected}, got {actual}"
    return false

private def expectStrEq (name : String) (actual expected : String) : IO Bool := do
  if actual == expected then
    IO.println s!"ok: {name}"
    return true
  else
    IO.eprintln s!"FAIL: {name}: expected {repr expected}, got {repr actual}"
    return false

/-- The FULL report's verdict (`--choice-report=full`) on `program`/`name` under `choices`, with
the production driver's result (or `forged` in its place — the disagreement pins). -/
private def choiceReport (program : GoCore.Program) (name : String) (choices : List Nat)
    (forged : Option GoCore.Machine.RunResult := none) : Except String (Option String) :=
  let real := forged.getD (GoCore.Machine.runProgramPoolOutM 1000000 program name #[] choices)
  (GoLean.ChoiceTrace.consumptionReport
    { program, functionName := name, entryArgs := #[], seeded? := none, fuel := 1000000, choices,
      result := real }).map (·.line)

/-- The report is a line containing every needle. -/
private def expectChoiceLine (name : String) (r : Except String (Option String))
    (needles : List String) : IO Bool := do
  match r with
  | .ok (some line) =>
      if needles.all (fun n => (line.splitOn n).length > 1) then
        IO.println s!"ok: {name}"
        return true
      IO.eprintln s!"FAIL: {name}: the line lacks one of {needles}: {line}"
      return false
  | .ok none =>
      IO.eprintln s!"FAIL: {name}: no line (expected one naming {needles})"
      return false
  | .error e =>
      IO.eprintln s!"FAIL: {name}: refused: {e}"
      return false

/-- The report says nothing (no consultation) and agrees with the driver. -/
private def expectNoChoiceLine (name : String) (r : Except String (Option String)) : IO Bool := do
  match r with
  | .ok none =>
      IO.println s!"ok: {name}"
      return true
  | .ok (some line) =>
      IO.eprintln s!"FAIL: {name}: unexpected line: {line}"
      return false
  | .error e =>
      IO.eprintln s!"FAIL: {name}: refused: {e}"
      return false

/-- The report REFUSES, naming `needle`. -/
private def expectChoiceRefusal (name : String) (r : Except String (Option String))
    (needle : String) : IO Bool := do
  match r with
  | .error e =>
      if (e.splitOn needle).length > 1 then
        IO.println s!"ok: {name}"
        return true
      IO.eprintln s!"FAIL: {name}: refused, but not naming '{needle}': {e}"
      return false
  | .ok r =>
      IO.eprintln s!"FAIL: {name}: expected a refusal naming '{needle}', got {repr r}"
      return false

/-- THE PADDING EQUATION, executed: the driver on `choices` and the leftover-returning wiring on
`choices` padded with `CLI.choicePadLength` zeros give the same observation (by `consumeAt`: a
drawn 0 is slot 0, as exhaustion is). The wiring half is the theorem
`CLI.runProgramPoolOutLeftoverM_fst`; this pins the padding half on each program and tape. -/
private def expectPaddedEqual (name : String) (program : GoCore.Program) (fn : String)
    (tapes : List (List Nat)) : IO Bool := do
  let oc := CLI.ObsCtx.ofEntry program fn
  for ch in tapes do
    let plain := (CLI.observationOfRunOut oc (GoCore.Machine.runProgramPoolOutM 1000000 program fn #[] ch)).compress
    let padded := (CLI.observationOfRunOut oc
      (CLI.runProgramPoolOutLeftoverM 1000000 program fn #[] (ch ++ List.replicate CLI.choicePadLength 0)).1).compress
    if plain != padded then
      IO.eprintln s!"FAIL: {name}: tape {ch}: the padded run's observation {padded} ≠ the driver's {plain}"
      return false
  IO.println s!"ok: {name}"
  return true

/-- The default COUNT (leftover arithmetic on the padded run) equals the tracer's count of
consultations with bound ≥ 2 (`choice-trace`'s `wide`) on each tape, and is exact. -/
private def expectCountIsWide (name : String) (program : GoCore.Program) (fn : String)
    (tapes : List (List Nat)) : IO Bool := do
  match CLI.enumSetup program fn #[] with
  | .error e =>
      IO.eprintln s!"FAIL: {name}: setup refused: {e.message}"
      return false
  | .ok ep =>
  for ch in tapes do
    let (_, left?) := CLI.runProgramPoolOutLeftoverM 1000000 program fn #[] (ch ++ List.replicate CLI.choicePadLength 0)
    match left?, GoLean.ChoiceTrace.traceProgram ep 1000000 ch with
    | some left, .ok out =>
        let c := CLI.ChoiceCount.ofLeftover ch.length left
        let wide := (out.acc.consumed.toList.filter (·.bound ≥ 2)).length
        if !c.exact || c.consulted != wide then
          IO.eprintln s!"FAIL: {name}: tape {ch}: count {c.consulted} (exact {c.exact}) vs the tracer's wide {wide}"
          return false
    | none, _ =>
        IO.eprintln s!"FAIL: {name}: tape {ch}: no leftover (the run did not reach main's exit)"
        return false
    | _, .error e =>
        IO.eprintln s!"FAIL: {name}: tape {ch}: tracer refused: {e}"
        return false
  IO.println s!"ok: {name}"
  return true

/-- A minimal full-pass input (for the pure outcome pins). -/
private def outcomeInput (choices : List Nat) : CLI.ChoiceReportInput :=
  { program := enumCapPanicProgram, functionName := "enum_cap_panic_F", entryArgs := #[],
    seeded? := none, fuel := 1000000, choices, result := .ok { values := #[], output := GoString.empty } }

private def okObs : Lean.Json := Lean.Json.mkObj [("status", Lean.Json.str "ok")]

private def contains (hay needle : String) : Bool := (hay.splitOn needle).length > 1

private def expectEnumFailure (name : String) (result : Except String CLI.EnumOutcome)
    (needle : String) : IO Bool := do
  match result with
  | .error msg =>
      if (msg.splitOn needle).length > 1 then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: enumeration failed but without {repr needle}: {msg}"
        return false
  | .ok out =>
      IO.eprintln s!"FAIL: {name}: expected loud enumeration failure, got {out.observations.size} member(s)"
      return false

private def expectEnumMembers (name : String) (result : Except String CLI.EnumOutcome)
    (expected : Nat) : IO Bool := do
  match result with
  | .error msg =>
      IO.eprintln s!"FAIL: {name}: enumeration failed: {msg}"
      return false
  | .ok out =>
      if out.observations.size == expected then
        IO.println s!"ok: {name}"
        return true
      else
        IO.eprintln s!"FAIL: {name}: expected {expected} member(s), got {out.observations.size}"
        return false

/-- The F5 pin proper: for each stream, the single-run driver's canonical
observation must be a member of the enumerated set. -/
private def expectDriverAgreement (name : String) (program : GoCore.Program)
    (fname : String) (expectStatus : Option (List String))
    (streams : List (List Nat)) : IO Bool := do
  match enumerate program fname expectStatus with
  | .error msg =>
      IO.eprintln s!"FAIL: {name}: enumeration failed: {msg}"
      return false
  | .ok out =>
      for s in streams do
        let obs := CLI.observationOfRun (CLI.ObsCtx.ofEntry program fname)
          (GoCore.Machine.runProgramM 1000000 program fname #[] s)
        if !out.observations.contains obs then
          IO.eprintln s!"FAIL: {name}: driver observation under stream {s} is not in the enumerated set: {obs.compress}"
          return false
      IO.println s!"ok: {name}"
      return true

/-- The slice-4 POOL half of the F5 pin: the enumerated set must contain
the POOL driver's observation under each stream. The stepwise engine
reuses `stepMulti`/`raceUpdate` but hand-mirrors the loop and the
consumption ACCOUNTANT (`CLI.stepNeeds`) — this pin is the accountant's
drift alarm: an accountant bound smaller than the machine's real one
would leave a driver-reachable observation out of the set. -/
private def expectPoolDriverAgreement (name : String) (program : GoCore.Program)
    (fname : String) (expectStatus : Option (List String))
    (streams : List (List Nat)) : IO Bool := do
  match enumerate program fname expectStatus with
  | .error msg =>
      IO.eprintln s!"FAIL: {name}: enumeration failed: {msg}"
      return false
  | .ok out =>
      for s in streams do
        let obs := CLI.observationOfRun (CLI.ObsCtx.ofEntry program fname)
          (GoCore.Machine.runProgramPoolM 1000000 program fname #[] s)
        if !out.observations.contains obs then
          IO.eprintln s!"FAIL: {name}: pool driver observation under stream {s} is not in the enumerated set: {obs.compress}"
          return false
      IO.println s!"ok: {name}"
      return true

/-! ## FloatBits oracle vectors (floats slice F1, 2026-08-05)

`Tests/FloatVectors.lean` is GENERATED by `tools/floatvectors`:
hardware-computed IEEE-754 bit vectors (the differential oracle's own
platform semantics — per-op round-to-nearest-even, the pinned envelope
point) plus strconv-correctly-rounded rationals, over
`runtime/softfloat64_test.go`'s base list, value-class specials, and
seeded randoms. The checker below runs EVERY vector against the
transcribed kernel and fails loud on the first mismatches; the count is
pinned so an empty/truncated vector string cannot vacuously pass. NaN
outputs are canonicalized on both sides (generator header; design note
§4 — payloads are platform noise the language cannot observe). -/

open GoCore.FloatBits in
private def canon64 (bits : Nat) : Nat :=
  if (bits >>> 52) &&& 0x7FF == 0x7FF && bits &&& ((1 <<< 52) - 1) != 0 then
    nan64
  else bits

open GoCore.FloatBits in
private def canon32 (bits : Nat) : Nat :=
  if (bits >>> 23) &&& 0xFF == 0xFF && bits &&& ((1 <<< 23) - 1) != 0 then
    nan32
  else bits

open GoCore.FloatBits in
/-- Check one vector line; `none` = pass, `some msg` = mismatch. FAIL
CLOSED on parse: an unparsable field is a failure, never a skip (an
Option-`do` version silently passed on parse failure — caught before it
shipped). -/
private def checkFloatVector (parts : List String) : Option String :=
  let bin (canon : Nat → Nat) (f : Nat → Nat → Nat) (xs ys zs : String) :
      Option String :=
    match xs.toNat?, ys.toNat?, zs.toNat? with
    | some x, some y, some z =>
        let got := canon (f x y)
        if got == z then none else some s!"got {got}, want {z}"
    | _, _, _ => some "unparsable operands"
  let cmp (eq lt le : Nat → Nat → Bool) (xs ys cs : String) : Option String :=
    match xs.toNat?, ys.toNat?, cs.toNat? with
    | some x, some y, some c =>
        let got := (if eq x y then 1 else 0) + (if lt x y then 2 else 0)
          + (if le x y then 4 else 0)
        if got == c then none else some s!"cmp got {got}, want {c}"
    | _, _, _ => some "unparsable operands"
  let un (canon : Nat → Nat) (f : Nat → Nat) (xs zs : String) : Option String :=
    match xs.toNat?, zs.toNat? with
    | some x, some z =>
        let got := canon (f x)
        if got == z then none else some s!"got {got}, want {z}"
    | _, _ => some "unparsable operands"
  let rat (canon : Nat → Nat) (f : Int → Nat → Nat) (nums dens zs : String) :
      Option String :=
    match nums.toInt?, dens.toNat?, zs.toNat? with
    | some num, some den, some z =>
        let got := canon (f num den)
        if got == z then none else some s!"got {got}, want {z}"
    | _, _, _ => some "unparsable operands"
  match parts with
  | ["a64", x, y, z] => bin canon64 fadd64 x y z
  | ["s64", x, y, z] => bin canon64 fsub64 x y z
  | ["m64", x, y, z] => bin canon64 fmul64 x y z
  | ["d64", x, y, z] => bin canon64 fdiv64 x y z
  | ["a32", x, y, z] => bin canon32 fadd32 x y z
  | ["s32", x, y, z] => bin canon32 fsub32 x y z
  | ["m32", x, y, z] => bin canon32 fmul32 x y z
  | ["d32", x, y, z] => bin canon32 fdiv32 x y z
  | ["c64", x, y, c] => cmp feq64 flt64 fle64 x y c
  | ["c32", x, y, c] => cmp feq32 flt32 fle32 x y c
  | ["t32", x, z] => un canon32 f64to32 x z
  | ["t64", x, z] => un canon64 f32to64 x z
  | ["n64", x, z] => un id fneg64 x z
  | ["i64", xs, ns] =>
      match xs.toNat?, ns.toInt? with
      | some x, some n =>
          match f64truncInt? x with
          | some got => if got == n then none else some s!"got {got}, want {n}"
          | none => some s!"got none, want {n}"
      | _, _ => some "unparsable operands"
  | ["i32", xs, ns] =>
      match xs.toNat?, ns.toInt? with
      | some x, some n =>
          match f32truncInt? x with
          | some got => if got == n then none else some s!"got {got}, want {n}"
          | none => some s!"got none, want {n}"
      | _, _ => some "unparsable operands"
  | ["r64", num, den, z] => rat canon64 ratToFloat64 num den z
  | ["r32", num, den, z] => rat canon32 ratToFloat32 num den z
  | _ => some "malformed vector line"

private def expectFloatVectors (name : String) : IO Bool := do
  let mut checked := 0
  let mut failures := 0
  for line in Tests.FloatVectors.lines.splitOn "\n" do
    if line.isEmpty then
      continue
    match checkFloatVector (line.splitOn " ") with
    | none => checked := checked + 1
    | some msg =>
        if failures < 10 then
          IO.eprintln s!"FAIL: {name}: vector `{line}`: {msg}"
        failures := failures + 1
        checked := checked + 1
  if failures != 0 then
    IO.eprintln s!"FAIL: {name}: {failures} of {checked} vector(s) mismatched"
    return false
  if checked != Tests.FloatVectors.expectedCount then
    IO.eprintln s!"FAIL: {name}: checked {checked} vector(s), generator recorded {Tests.FloatVectors.expectedCount} (truncated vector data?)"
    return false
  IO.println s!"ok: {name} ({checked} vectors)"
  return true

/-! ## Float machine-arm tests (floats slice F2)

Hand-built GoCore terms driving the new arms through the MACHINE (the
corpus stays frontend-export red until F3): literal rounding, per-op
arithmetic, IEEE equality/ordering (NaN, ±0), value-directed negation,
no-panic float division, conversions (f64→f32 rounding, in-range
float→int truncation, the int64→float32 single-rounding discriminator),
the fail-closed out-of-range refusal, and NaN map-key identity. -/

private def floatTy : GoCore.Ty := .float .float64
private def float32Ty : GoCore.Ty := .float .float32

private def f64Lit (num : Int) (den : Nat := 1) : GoCore.Expr :=
  .floatLit num den .float64

private def coreFloatArithFunction : GoCore.Func := {
  id := ⟨"float_arith_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "a", typ := floatTy }, { id := vid "b", typ := floatTy },
      { id := vid "c", typ := floatTy }, { id := vid "zero", typ := floatTy },
      { id := vid "nan", typ := floatTy }, { id := vid "negz", typ := floatTy },
      { id := vid "d", typ := floatTy }
    ]
    #[
      .assign (.var (vid "a")) (f64Lit 1),
      .assign (.var (vid "b")) (f64Lit 3),
      .assign (.var (vid "c")) (.div (.var (vid "a")) (.var (vid "b"))),
      .ifThenElse (.lessCmp (.var (vid "c")) (f64Lit 1 2))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 1))) (.seqn #[]),
      .assign (.var (vid "zero")) (.sub (.var (vid "a")) (.var (vid "a"))),
      -- 0.0/0.0: NaN, never a panic (design note §3.2)
      .assign (.var (vid "nan")) (.div (.var (vid "zero")) (.var (vid "zero"))),
      .ifThenElse (.neqCmp floatTy (.var (vid "nan")) (.var (vid "nan")))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 10))) (.seqn #[]),
      -- proper negation: -(+0) = -0; +0 == -0 under Go ==
      .assign (.var (vid "negz")) (.neg (.var (vid "zero"))),
      .ifThenElse (.eqCmp floatTy (.var (vid "negz")) (.var (vid "zero")))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 100))) (.seqn #[]),
      -- 1 / -0 = -Inf < 0
      .assign (.var (vid "d")) (.div (.var (vid "a")) (.var (vid "negz"))),
      .ifThenElse (.lessCmp (.var (vid "d")) (f64Lit 0))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 1000))) (.seqn #[])
    ]
}

private def coreFloatConvertFunction : GoCore.Func := {
  id := ⟨"float_convert_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "big", typ := floatTy }, { id := vid "f32", typ := float32Ty },
      { id := vid "u", typ := .int .uint8 },
      { id := vid "g", typ := float32Ty }, { id := vid "h", typ := float32Ty }
    ]
    #[
      -- f64→f32 conversion rounding: 16777217.0 → 16777216.0f
      .assign (.var (vid "big")) (f64Lit 16777217),
      .assign (.var (vid "f32")) (.convert float32Ty (.var (vid "big"))),
      .ifThenElse (.eqCmp float32Ty (.var (vid "f32")) (.floatLit 16777216 1 .float32))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 1))) (.seqn #[]),
      -- in-range float→int truncates toward zero: 253.5 → 253 at uint8
      .assign (.var (vid "u")) (.convert (.int .uint8) (f64Lit 507 2)),
      .ifThenElse (.eqCmp (.int .uint8) (.var (vid "u")) (.intLit 253 .uint8))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 10))) (.seqn #[]),
      -- int64→float32 single rounding (the probed discriminator):
      -- 9007199791611905 → 0x5A000001 ≠ float32(2^53)
      .assign (.var (vid "g")) (.convert float32Ty (.intLit 9007199791611905 .int64)),
      .assign (.var (vid "h")) (.convert float32Ty (.intLit 9007199254740992 .int64)),
      .ifThenElse (.neqCmp float32Ty (.var (vid "g")) (.var (vid "h")))
        (.assign (.var (vid "z")) (.add (.var (vid "z")) (.intLit 100))) (.seqn #[])
    ]
}

/-- The §3.3 refusal at machine level — the negative pin's core half
(the corpus half is `floats/to-int-out-of-range`, permanently red). -/
private def coreFloatToIntRefusalFunction : GoCore.Func := {
  id := ⟨"float_to_int_refusal_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[{ id := vid "big", typ := floatTy }]
    #[
      .assign (.var (vid "big")) (f64Lit 1000000000000000000000),  -- 1e21
      .assign (.var (vid "z")) (.convert (.int .int64) (.var (vid "big")))
    ]
}

/-- NaN map keys at machine level: two inserts append two DISTINCT
entries (valueEq's IEEE arm inside `mapEntryIndex?`). -/
private def coreFloatNaNMapFunction : GoCore.Func := {
  id := ⟨"float_nan_map_F"⟩,
  args := #[],
  results := #[coreParam "z"],
  body := .block
    #[
      { id := vid "m", typ := .map floatTy .int },
      { id := vid "zero", typ := floatTy }, { id := vid "nan", typ := floatTy }
    ]
    #[
      .makeMap (.var (vid "m")) floatTy .int none,
      .assign (.var (vid "zero")) (f64Lit 0),
      .assign (.var (vid "nan")) (.div (.var (vid "zero")) (.var (vid "zero"))),
      .mapAssign (.var (vid "m")) (.var (vid "nan")) (.intLit 1) floatTy .int,
      .mapAssign (.var (vid "m")) (.var (vid "nan")) (.intLit 2) floatTy .int,
      .assign (.var (vid "z")) (.length (.var (vid "m")) none)
    ]
}


/-! ## C1 S2c audit F4 — the LABEL-SHAPE assertions (the mechanical guard on emission ORDER)

The adversarial audit of C1 S2c (`docs/2026-09-19_c1-s2c-audit.md`, F4 / question (c)) found
that after S2c-ii nothing mechanical guards the ORDER of events inside a step's label: the
S2c-i instrument and its positive control are deleted, `scripts/check-mem-callsites` guards
emit/peek SITES, `RaceState.hbAction`'s enumerated match catches a new constructor but not a
permutation. The facts below pin, per emitting arm, the EXACT `AccessTrace` the arm emits on a
fixture store — the audit's table (a) is the expected shape (gc's instrumentation order: an
Unlock's state Add AFTER its release, an atomic Load's read AFTER its acquire, a close's
channel-object write BEFORE its release, …). Each was `#eval`ed first (the standing rule) and
is asserted with `==` on the derived `DecidableEq`; a future permutation or omission fails the
eval step BY NAME. Cells of `labelCells` (dense heap, `Store.allocCell`): 0 chan cap 1 empty ·
1 chan cap 0 · 2 chan cap 1 full (`[7]`) · 3 chan cap 1 closed empty · 4 Mutex unlocked ·
5 Mutex locked · 6 RWMutex free · 7 WaitGroup 0/0 · 8 WaitGroup counter 1, no waiter · 9 Once
fresh · 10 Once done · 11 int32 cell 0 · 12 Once started-not-done · 13 bool `b` (the
`onceBegin` target) · 14 RWMutex one reader · 15 RWMutex writer held.

| arm | expected label |
|---|---|
| chan send commit (cap 1) | `[read chanObj, slotOp send]` |
| chan send park (full) / send on closed (panicking config) | `[read chanObj]` |
| chan recv buffered | `[slotOp recv]` |
| chan recv closed-empty | `[closeAcquire]` |
| chan recv park (empty, open) | `[]` |
| close | `[write chanObj, closeOp]` |
| `commitClause` send / recv buffered / recv closed | `[slotOp send]` / `[slotOp recv]` / `[closeAcquire]` |
| select one-ready commit / park / wake | `poll ++ commit` / `poll` only (blockedSelect) / commit only |
| Mutex Lock acquire / park / Unlock | `[atomicWrite state, acquire]` / `[atomicWrite state]` / `[release, atomicWrite state]` |
| RWMutex RLock / RUnlock / Lock / Unlock | `[read w, atomicRead rc, acquire]` / `[read w, atomicWrite rc, release toB]` / `[read w, atomicRead rc, acquire both]` / `[read w, atomicWrite rc, release]` |
| RWMutex TryRLock acquire / spurious; TryLock acquire / held | `[read w, atomicRead rc, acquire]` / `[read w]`; `[read w, atomicRead rc, acquire both]` / `[read w]` |
| WaitGroup Add(+1 from 0) / Done / Wait fast / Wait park (first waiter) | `[read sema, atomicWrite state]` / `[atomicWrite state, release]` / `[atomicRead state, acquire]` / `[write sema, atomicRead state]` |
| Once fresh / observe / park / complete | `[atomicWrite m]` / `[atomicRead done, acquire]` (F5: recorded BEFORE the acquire — pre-existing, recorded at BUG-111) / `[atomicWrite m]` / `[atomicWrite done, release, atomicWrite m]` |
| Mutex TryLock acquire / spurious / held | `[atomicWrite state, acquire]` / `[atomicWrite state]` / `[]` |
| atomics Load / Store / Add / Swap / CAS ok / CAS fail | `[acquire, atomicRead]` / `[atomicWrite, releaseStore]` / `[atomicWrite, releaseAcquire]` ×2 / `[atomicWrite, releaseAcquire]` / `[atomicWrite, acquire]` |
| wakes (`resumeThread`): send / recv buffered / recv closed / Lock / RLock / write-Lock / Wait / Once / select | the op's ACTION only, no access |
| pairing tables: arriving send cap 0 / cap 1; arriving recv at empty / full | `[rendezvous j]` / `[slotOp send, attributed j (slotOp recv)]`; `[rendezvous j]` / `[slotOp recv, attributed j (slotOp send)]` |
| spawn (pool step): plain function / pointer-box value-receiver dispatch, from thread 0 and from thread 1 | `[spawn threads.size]` / `[spawn n, attributed n (read data receiver)]` with `n = threads.size` |
-/

private def labelLoc (n : Nat) : Loc := .base ⟨n⟩
private def labelChan (n : Nat) : GoValue := .chan ⟨some (labelLoc n)⟩
private def labelCells : GoCore.Store :=
  let cellsOf : List GoCore.HeapCell := [
    .chanPayload #[] 1 false, .chanPayload #[] 0 false, .chanPayload #[.int 7] 1 false,
    .chanPayload #[] 1 true,
    .value (.sync .mutex) (.syncData (.mutex false)), .value (.sync .mutex) (.syncData (.mutex true)),
    .value (.sync .rwmutex) (.syncData (.rwmutex false 0 0)),
    .value (.sync .waitGroup) (.syncData (.waitGroup 0 0)), .value (.sync .waitGroup) (.syncData (.waitGroup 1 0)),
    .value (.sync .once) (.syncData (.once false false)), .value (.sync .once) (.syncData (.once true true)),
    .value (.int .int32) (.int 0 .int32), .value (.sync .once) (.syncData (.once true false)),
    .value .bool (.bool false),
    .value (.sync .rwmutex) (.syncData (.rwmutex false 1 0)), .value (.sync .rwmutex) (.syncData (.rwmutex true 0 0))]
  cellsOf.foldl (fun s c => (s.allocCell c).2) ({} : GoCore.Store)
private def labelEnvB : GoCore.LocalEnv := GoCore.LocalEnv.declare [] (vid "b") (labelLoc 13)
/-- The label of an apply / wake result (`none` on a refusal, so a refusing arm fails the fact). -/
private def labelOf (r : Except Stop (GoCore.Machine.Config × GoCore.Store × GoCore.AccessTrace)) :
    Option GoCore.AccessTrace :=
  match r with | .ok (_, _, tr) => some tr | .error _ => none
private def expectLabel (name : String)
    (r : Except Stop (GoCore.Machine.Config × GoCore.Store × GoCore.AccessTrace))
    (expected : GoCore.AccessTrace) : IO Bool :=
  expectTrue s!"LABEL {name}" (labelOf r == some expected)
-- Shorthands for the expected events.
private def evAcc (k : GoCore.AccessKind) (key : GoCore.ShadowKey) : GoCore.MemEvent := .access k key
private def evHb (a : GoCore.HbAction) : GoCore.MemEvent := .hb a
private def wd (n : Nat) (k : GoCore.SyncKind) (word : GoCore.SyncWordName) : GoCore.ShadowKey :=
  .syncWord (labelLoc n) k word
-- The spawn fixture: `main.Q` (table index 2 after the reserved prefix) with a VALUE-receiver
-- method `M` reached through the interface method `main.I.M` on a POINTER box — the one
-- entry-time read a spawn can carry (`dynamicDispatch?`'s receiver copy, attributed to the child).
private def spawnTypes : GoCore.TypeEnv :=
  GoCore.TypeEnv.reserved ++ #[(⟨"main.Q"⟩, .struct #[{ name := "v", typ := .int }])]
private def spawnCtx : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables (types := spawnTypes)
  (functions := #[{ id := ⟨"main.f"⟩, args := #[], results := #[], body := .seqn #[] },
                  { id := ⟨"main.I.M"⟩, args := #[{ id := vid "recv", typ := .interface ⟨"main.I"⟩ }],
                    results := #[], body := .seqn #[] },
                  { id := ⟨"main.Q.M"⟩, args := #[{ id := vid "q", typ := .defined 2 }], results := #[],
                    body := .seqn #[] }])
  (methods := #[{ id := ⟨"M", ""⟩, funcId := ⟨"main.I.M"⟩, recv := .interface ⟨"main.I"⟩ },
                { id := ⟨"M", ""⟩, funcId := ⟨"main.Q.M"⟩, recv := .defined 2 }])
  (methodSets := #[{ key := "main.Q", coverage := .full }])
private def spawnStore : GoCore.Store :=
  (({} : GoCore.Store).allocCell (.value (.defined 2) (.struct ⟨"main.Q"⟩ #[("v", .int 0)]))).2
private def spawnPlainCfg : GoCore.Machine.Config :=
  .retV (.funcVal ⟨"main.f"⟩ []) (.goCalleeK [] [] .stop)
private def spawnDispatchCfg : GoCore.Machine.Config :=
  .retV (.funcVal ⟨"main.I.M"⟩ [.interface (.pointer (.defined 2)) (.addr (labelLoc 0))])
    (.goCalleeK [] [] .stop)
/-- The pool event's label and spawned index of one `stepMulti` step (`none` on a refusal). -/
private def spawnLabelOf (r : Except Stop (GoCore.Machine.MultiConfig × GoCore.Choices × GoCore.Machine.StepEvent)) :
    Option (Option Nat × GoCore.AccessTrace) :=
  match r with
  | .ok (_, _, ev) => some ((match ev.action with | .spawned n => some n | _ => none), ev.trace)
  | .error _ => none

/-- Route α (Stage D): the dedup checker's NEW accepted shape (the `unseq` scheduler's
pick, `innerVecs` N-PICK) under the positive-control-plus-mutations treatment — its own
do-block (`main` is at the elaborator's recursion-depth limit; the C1 S2c precedent). -/
private def dedupAlphaFacts : IO Bool := do
  let mut passed := true
  -- ROUTE α (Stage D, `docs/2026-09-20_unseq-stage-d-design.md`): the checker
  -- now ACCEPTS certificates whose nodes branch at the `unseq` scheduler's
  -- pick (`innerVecs` N-PICK) — a new accepted shape is new trust surface, so
  -- it gets the same positive-control-plus-mutations treatment. Fixture: the
  -- Stage B `W1` witness (`v := mut() + a`, a captured) as a hand-built
  -- graph — ONE width-2 `unseqNext` pick, two members {1, 2}. The seeded pool
  -- is the CLI's own (`CLI.dedupSeed`).
  let w1mut : GoCore.Func := {
    id := ⟨"w1mut"⟩, args := #[⟨vid "pa", .pointer .int⟩], results := #[⟨vid "r", .int⟩],
    body := .seqn #[.assign (.addr (.var (vid "pa"))) (.intLit 2), .assign (.var (vid "r")) (.intLit 0)] }
  let w1graph : GoCore.UnseqGraph := {
    cells := [⟨vid "$m", .int⟩, ⟨vid "$a", .int⟩, ⟨vid "$op", .int⟩],
    occs := [⟨"E_mut", .invoke [vid "$m"] (.var (vid "mutv")) [], [], none⟩,
             ⟨"R_a", .eval (vid "$a") (.var (vid "a")), [], none⟩,
             ⟨"Op", .eval (vid "$op") (.add (.var (vid "$m")) (.var (vid "$a"))), [], none⟩,
             ⟨"T_z", .target (vid "$t") (.var (vid "z")), [], none⟩],
    stores := [(vid "$t", vid "$op")] }
  let w1prog : GoCore.Program := { funcs := #[
    { id := ⟨"main"⟩, args := #[], results := #[⟨vid "z", .int⟩],
      body := .block #[⟨vid "a", .int⟩, ⟨vid "mutv", .funcType [.pointer .int] [.int] false⟩]
        #[.assign (.var (vid "a")) (.intLit 1),
          .assign (.var (vid "mutv")) (.funcVal ⟨"w1mut"⟩ #[.ref (vid "a")]),
          .unseq w1graph (.seqn #[])] },
    w1mut] }
  match CLI.enumSetup w1prog "main" #[] with
  | .error e =>
      passed := passed && (← expectTrue s!"DEDUP-α: W1 fixture sets up (got: {repr e})" false)
  | .ok ep =>
    match CLI.dedupSeed ep with
    | .error e =>
        passed := passed && (← expectTrue s!"DEDUP-α: W1 fixture seeds (got: {repr e})" false)
    | .ok (locs, m₀, r₀) =>
      match GoLean.EnumDedup.buildCert ep.ctx locs m₀ r₀ 100000 with
      | .error e =>
          passed := passed && (← expectTrue s!"DEDUP-α: engine builds the W1 certificate (got error: {e})" false)
      | .ok (cert, stats) =>
        let acceptsU (c : GoCore.Machine.DedupCert) : Bool :=
          GoCore.Machine.checkCert ep.ctx GoCore.Machine.dedupNodeEqb locs m₀ r₀ c
        let vals := cert.members.toList.filterMap fun t => match t.1 with
          | .ok [.int n _] => some n
          | _ => none
        passed := passed && (← expectTrue s!"DEDUP-α: the UNMUTATED W1 certificate is ACCEPTED with members exactly [1, 2] (nodes={stats.nodes} edges={stats.edges} dedupHits={stats.dedupHits})"
          (acceptsU cert && cert.members.size == 2 && vals.contains 1 && vals.contains 2))
        -- The first pick's ready set is {E_mut, R_a, T_z} (the target plan has no
        -- dependency): the widest node branches EXACTLY 3 ways — |ready|, never the
        -- occurrence count 4, never the stream width.
        passed := passed && (← expectTrue "DEDUP-α: the widest pick node branches EXACTLY |ready| = 3 ways (the graph's first ready set; no node branches more)"
          (cert.succ.any (fun a => a.size == 3) && cert.succ.all (fun a => a.size ≤ 3)))
        passed := passed && (← expectTrue "DEDUP-α: M1 dropped member REFUSED"
          (!acceptsU { cert with members := cert.members.pop }))
        passed := passed && (← expectTrue "DEDUP-α: M2 successor hints redirected to node 0 REFUSED"
          (!acceptsU { cert with succ := cert.succ.map (fun a => a.map (fun _ => 0)) }))
        passed := passed && (← expectTrue "DEDUP-α: M3 dropped node REFUSED"
          (!acceptsU { cert with nodes := cert.nodes.pop }))
        passed := passed && (← expectTrue "DEDUP-α: M4 a pick node's last branch DROPPED (two hints where |ready| = 3) REFUSED — the checker enumerates the bound itself"
          (!acceptsU { cert with succ := cert.succ.map (fun a => if a.size == 3 then a.pop else a) }))
        passed := passed && (← expectTrue "DEDUP-α: M5 fabricated member REFUSED"
          (!acceptsU { cert with members := cert.members.push (.terminal (.panic "fabricated"), [], 10) }))
  return passed

/-! ### Stray-panic refusal controls (2026-09-27, lane `core/stray-panic-refusal-0927`;
`docs/2026-09-27_stray-panic-refusal.md`; packet A audit F1). A binding / pinned
result / unseq binder cell bound to a NON-root location is refused BY NAME as
`.internal` by the root-only reader `loadRoot` (never read through `loadLoc`'s index
arm, whose out-of-range panic used to leave `stepFn` as a Go panic terminal without
unwinding). The configurations are hand-built: no lowered program binds a non-root
location (`LocalEnv.declare`'s callers bind `Store.alloc`'s fresh `.base`). Positive
controls: the ordinary root reads are unchanged, value and access label. -/

/-- The audit F1 witness store: one zero-length int array cell. -/
private def strayArrStore : GoCore.Store := { heap := #[.value (.array 0 .int) (.array #[])] }
/-- One int cell holding 7. -/
private def strayIntStore : GoCore.Store := { heap := #[.value .int (.int 7 .int)] }
/-- The witness's non-root location: element 5 of the zero-length array. -/
private def strayBadLoc : Loc := .index (.base ⟨0⟩) 5
private def strayReadLabel : GoCore.AccessTrace := [.access .read (.data (.base ⟨0⟩))]

/-- `true` iff the result is the root-only reader's named `.internal` refusal. -/
private def isRootRefusal {α : Type} : Except Stop α → Bool
  | .error (.refusal (.internal m)) => m.startsWith "binding cell is not a root location"
  | _ => false

/-- A frame exit (`return`) with one caller target and one pinned result cell. -/
private def strayFrameExit (r : Loc) : GoCore.Machine.Config :=
  .signal .ret (.frame [(.chain [], [.var (vid "t")])] [[(vid "t", .base ⟨0⟩)]] [r] [] .stop ⟨"stray.subject"⟩)

/-! ### The step-label controls (row-2 label reshape, 2026-09-28)

`StepLabel := { trace, picks, out }` at both layers (`docs/2026-09-28_step-label.md`):
a pure step's label is `⟨[], [], []⟩`; a `println` apply's `out` is its bytes; a
bound-2 consultation is recorded with site/bound/value; a bound-1 consultation is not;
and the pool event's label carries each (the pool projection). -/

private def slMutexStore (locked : Bool) : GoCore.Store :=
  { heap := #[.value (.sync .mutex) (.syncData (.mutex locked))] }
private def slTryLock : GoCore.Machine.Config :=
  .retV (.addr (.base ⟨0⟩)) (.syncStK (.tryLock []) [] [] [] .stop)
private def slPrintln : GoCore.Machine.Config :=
  .retV (.int 7 .int) (.stmtOpK (.print true) 0 [] [] [] .stop)
private def slPure : GoCore.Machine.Config := .next (.seq [] [] .stop)
private def slAbort : GoCore.Machine.Config := .panicking [GoCore.Machine.panicEntry "sl"] .stop

/-- The label of one sequential step (`none` on a refusal/terminal). -/
private def slSeq (σ : GoCore.Store) (c : GoCore.Machine.Config) (ch : GoCore.Choices) :
    Option GoCore.StepLabel :=
  match GoCore.Machine.stepFn emptyCtx σ c ch with
  | .ok (_, _, _, l) => some l
  | .error _ => none


/-- BUG-227 (lane `core/fix-bug227-236-1027`, 2026-10-27; found by the S10 sweep, lane
`sweep/s10-panics`, the defect-neighbourhood campaign `docs/2026-10-27_defect-neighbourhood-campaign.md`
§4): slicing a NIL pointer to array — `(*ap)[lo:hi]`, `ap[:]`, `(*ap)[lo:]`, the 3-index form, the
`*[0]T` form — went `stuck` («expected array or slice value for slice expression, got GoValue.nil»)
where gc raises the recoverable nil-pointer dereference: `applySlice` (`GoLean/GoCore/Machine.lean`)
had no `.nil` base arm where `indexTargetLoc` and `.indexGet` got theirs (BUG-038). Now the `.nil`
arm raises `panic nilDerefPanicText` — the same constructor, the same text, the same recoverability
as the index arms — before any bound is looked at, for the 2- and 3-index forms alike. The pins
below are the arm's facts; the five corpus rows (`pointers/nil-array-ptr-slice/slice-expr-nil`,
`pointers/nil-array-ptr-slice-elided-high/*`) are the end-to-end differential pins. Controls: a
string base, a slice base and a non-addressable array value keep their arms. -/
private def nilSliceBaseFacts : IO Bool := do
  let mut passed := true
  let ctx := GoCore.ProgramCtx.ofTables (types := #[])
  let emptyStore : GoCore.Store := {}
  let isNilDeref : Except Stop (GoValue × GoCore.Store) → Bool
    | .error (Stop.panic msg) => msg == GoCore.nilDerefPanicText
    | _ => false
  passed := passed && (← expectTrue "BUG-227 (fixed): applySlice on a nil base, 2-index form, is gc's recoverable nil-dereference panic"
    (isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil 0 1 none)))
  passed := passed && (← expectTrue "BUG-227 (fixed): the elided-bounds spelling ([:], lo = 0, hi = N) on a nil base is the same panic"
    (isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil 0 4 none)))
  passed := passed && (← expectTrue "BUG-227 (fixed): the 3-index form on a nil base is the same panic"
    (isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil 0 1 (some 2))))
  passed := passed && (← expectTrue "BUG-227 (fixed): the *[0]T form (lo = hi = 0) on a nil base is the same panic — the nil check precedes the empty slice"
    (isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil 0 0 none)))
  passed := passed && (← expectTrue "BUG-227 (fixed): the panic precedes every bound check — out-of-range bounds on a nil base still raise the nil dereference, not a bounds panic"
    (isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil 3 1 none)
      && isNilDeref (GoCore.Machine.applySlice ctx emptyStore .nil (-1) 1 (some 0))))
  passed := passed && (← expectTrue "BUG-227 (fixed): the text is the index arms' text (indexTargetLoc's nil arm, BUG-038)"
    (match GoCore.Machine.indexTargetLoc ctx emptyStore .nil (.int 0),
           GoCore.Machine.applySlice ctx emptyStore .nil 0 1 none with
      | .error (Stop.panic a), .error (Stop.panic b) => a == b
      | _, _ => false))
  -- Controls: the other arms are untouched.
  passed := passed && (← expectTrue "BUG-227 control: a string base slices as before"
    (match GoCore.Machine.applySlice ctx emptyStore (.string (GoString.fromLeanString "hello")) 1 3 none with
      | .ok (.string v, _) => v == GoString.fromLeanString "el"
      | _ => false))
  passed := passed && (← expectTrue "BUG-227 control: a nil SLICE value (a slice with no base) still slices to an empty slice, never the nil-dereference panic"
    (match GoCore.Machine.applySlice ctx emptyStore (.slice { base := none, offset := 0, len := 0, cap := 0 }) 0 0 none with
      | .ok (.slice v, _) => v.len == 0 && v.base.isNone
      | _ => false))
  passed := passed && (← expectTrue "BUG-227 control: a non-addressable array value keeps its named unsupported refusal"
    (match GoCore.Machine.applySlice ctx emptyStore (.array #[.int 1, .int 2]) 0 1 none with
      | .error (Stop.unsupported msg) => (msg.splitOn "non-addressable array").length == 2
      | _ => false))
  passed := passed && (← expectTrue "BUG-227 control: an ill-typed base (an int) keeps the catch-all stuck refusal"
    (match GoCore.Machine.applySlice ctx emptyStore (.int 7) 0 1 none with
      | .error (Stop.stuck msg) => (msg.splitOn "expected array or slice value").length == 2
      | _ => false))
  return passed

/-- The label of the one-goroutine pool step over the same configuration. -/
private def slPool (σ : GoCore.Store) (c : GoCore.Machine.Config) (ch : GoCore.Choices) :
    Option (GoCore.Machine.StepAction × GoCore.StepLabel) :=
  match GoCore.Machine.stepMulti emptyCtx ⟨#[.running c none], σ, 0⟩ ch with
  | .ok (_, _, ev) => some (ev.action, ev.label)
  | .error _ => none

private def slIsSilent (l : GoCore.StepLabel) : Bool :=
  l.trace.isEmpty && l.picks.isEmpty && l.out.isEmpty

private def stepLabelControls : IO Bool := do
  let mut passed := true
  -- A pure step: the label is ⟨[], [], []⟩, sequential and pool.
  passed := passed && (← expectTrue "LABEL pure: a pure step's label is ⟨[], [], []⟩"
    (match slSeq {} slPure [] with | some l => slIsSilent l | none => false))
  passed := passed && (← expectTrue "LABEL pure (pool): the pool event's label is ⟨[], [], []⟩"
    (match slPool {} slPure [] with
     | some (.privateStep, l) => slIsSilent l | _ => false))
  -- A println apply: `out` is exactly the rendered bytes, nothing else.
  let bytes := GoString.fromLeanString "7\n"
  passed := passed && (← expectTrue "LABEL println: the step's out is [\"7\\n\"], no trace, no picks"
    (match slSeq {} slPrintln [] with
     | some l => l.out == [bytes] && l.trace.isEmpty && l.picks.isEmpty | none => false))
  passed := passed && (← expectTrue "LABEL println (pool): the event's out is the step's out"
    (match slPool {} slPrintln [] with
     | some (.privateStep, l) => l.out == [bytes] && l.picks.isEmpty | _ => false))
  -- A bound-2 consultation (TryLock on an unlocked mutex): recorded with site/bound/value.
  let rec2 : List GoCore.PickRecord := [⟨.tryLock, 2, 1⟩]
  passed := passed && (← expectTrue "LABEL pick bound 2: TryLock on an unlocked mutex under tape [1] records ⟨tryLock, 2, 1⟩"
    (match slSeq (slMutexStore false) slTryLock [1] with
     | some l => l.picks == rec2 && l.out.isEmpty | none => false))
  passed := passed && (← expectTrue "LABEL pick bound 2 (empty tape): the default pick 0 is recorded ⟨tryLock, 2, 0⟩"
    (match slSeq (slMutexStore false) slTryLock [] with
     | some l => l.picks == [⟨.tryLock, 2, 0⟩] | none => false))
  passed := passed && (← expectTrue "LABEL pick bound 2 (pool): the event's picks are the step's (no pool-layer pick at one goroutine)"
    (match slPool (slMutexStore false) slTryLock [1] with
     | some (.privateStep, l) => l.picks == rec2 | _ => false))
  -- A bound-1 consultation (TryLock on a LOCKED mutex): unrecorded, tape untouched.
  passed := passed && (← expectTrue "LABEL pick bound 1: TryLock on a locked mutex records nothing and pops nothing"
    (match GoCore.Machine.stepFn emptyCtx (slMutexStore true) slTryLock [1] with
     | .ok (_, _, ch', l) => l.picks.isEmpty && ch' == [1] | .error _ => false))
  passed := passed && (← expectTrue "LABEL pick bound 1 (pool): the event records nothing"
    (match slPool (slMutexStore true) slTryLock [1] with
     | some (.privateStep, l) => l.picks.isEmpty | _ => false))
  -- The abort (terminal event, pool only): bound-1 repanicCollapse, label ⟨[], [], []⟩.
  passed := passed && (← expectTrue "LABEL abort (pool): the tombstone event's label is ⟨[], [], []⟩ at bound 1"
    (match slPool {} slAbort [5] with
     | some (.aborted, l) => slIsSilent l | _ => false))
  return passed

private def strayPanicRefusalFacts : IO Bool := do
  let mut passed := true
  -- S6, the audit F1 witness: `x` bound to element 5 of a zero-length array.
  passed := passed && (← expectTrue "STRAY S6: the F1 witness (variable bound to a non-root out-of-range element) is the named .internal refusal, not a Go panic terminal"
    (isRootRefusal (GoCore.Machine.stepFn emptyCtx strayArrStore
      (.evalE (.var (vid "x")) [[(vid "x", strayBadLoc)]] .stop) [])))
  passed := passed && (← expectTrue "STRAY S6 positive: an ordinary variable read is unchanged (value 7, one read at the root)"
    (match GoCore.Machine.stepFn emptyCtx strayIntStore
        (.evalE (.var (vid "x")) [[(vid "x", .base ⟨0⟩)]] .stop) [] with
     | .ok (.retV v .stop, _, [], l) => v == .int 7 .int && l.trace == strayReadLabel && l.picks.isEmpty && l.out.isEmpty
     | _ => false))
  -- S2: the frame-exit result readout (`loadResults`).
  passed := passed && (← expectTrue "STRAY S2: a pinned result cell at a non-root location is the named .internal refusal"
    (isRootRefusal (GoCore.Machine.stepFn emptyCtx strayArrStore (strayFrameExit strayBadLoc) [])))
  passed := passed && (← expectTrue "STRAY S2 positive: the frame-exit readout of a root result cell is unchanged (values [7], one read at the root)"
    (match GoCore.Machine.stepFn emptyCtx strayIntStore (strayFrameExit (.base ⟨0⟩)) [] with
     | .ok (.evalE (.var v) _ (.tgtOpK _ _ _ _ _ _ _ vs _ _ _), _, [], tr) =>
         v == vid "t" && vs == [.int 7 .int] && tr.trace == strayReadLabel && tr.picks.isEmpty && tr.out.isEmpty
     | _ => false))
  -- S1: the targetless frame exit with results (refused either way; the root case keeps its old refusal).
  passed := passed && (← expectTrue "STRAY S1: a targetless frame exit whose result cell is non-root is the named .internal refusal"
    (isRootRefusal (GoCore.Machine.stepFn emptyCtx strayArrStore
      (.signal .ret (.frame [] [] [strayBadLoc] [] .stop ⟨"stray.subject"⟩)) [])))
  passed := passed && (← expectTrue "STRAY S1 positive: with a root result cell the targetless exit keeps its old stuck refusal"
    (match GoCore.Machine.stepFn emptyCtx strayIntStore
        (.signal .ret (.frame [] [] [.base ⟨0⟩] [] .stop ⟨"stray.subject"⟩)) [] with
     | .error (.refusal (.stuck m)) => m == "extra GoCore assignment value"
     | _ => false))
  -- S4/S3/S5: the unseq helpers `stepFn` binds (target atoms, phase-2 binder values, the guard test).
  passed := passed && (← expectTrue "STRAY S4: an unseq target atom bound to a non-root location is the named .internal refusal"
    (isRootRefusal (GoCore.Machine.unseqAtom emptyCtx [[(vid "x", strayBadLoc)]] strayArrStore (.var (vid "x")))))
  passed := passed && (← expectTrue "STRAY S4 positive: a root target atom reads 7 with one read at the root"
    (match GoCore.Machine.unseqAtom emptyCtx [[(vid "x", .base ⟨0⟩)]] strayIntStore (.var (vid "x")) with
     | .ok (v, tr) => v == .int 7 .int && tr == strayReadLabel
     | _ => false))
  passed := passed && (← expectTrue "STRAY S3: an unseq binder cell at a non-root location is the named .internal refusal at the phase-2 plan"
    (isRootRefusal (GoCore.Machine.unseqStorePlan emptyCtx strayArrStore [[(vid "v", strayBadLoc)]]
      [(vid "t", .chain (.int 0 .int) [] [])] [(vid "t", vid "v")])))
  passed := passed && (← expectTrue "STRAY S3 positive: a root binder cell's value is planned unchanged"
    (match GoCore.Machine.unseqStorePlan emptyCtx strayIntStore [[(vid "v", .base ⟨0⟩)]]
        [(vid "t", .chain (.int 0 .int) [] [])] [(vid "t", vid "v")] with
     | .ok (_, vals) => vals == [.int 7 .int]
     | _ => false))
  passed := passed && (← expectTrue "STRAY S5: an unseq guard test binder at a non-root location is the named .internal refusal"
    (isRootRefusal (GoCore.Machine.unseqGuard emptyCtx strayArrStore default [[(vid "b", strayBadLoc)]] [] 0 (vid "b") true (vid "o"))))
  return passed

/-- The C1 S2c audit F4 label-shape facts (docstring table above `labelCells`), one
`expectLabel`/`expectTrue` per emitting arm; `false` iff any fact fails (each failure
is printed BY NAME by `expectTrue`). -/
private def labelShapeFacts : IO Bool := do
  let mut passed := true
  -- C1 S2c audit F4: the label-shape assertions (docstring table above `labelCells`).
  -- Channel statement applies.
  passed := passed && (← expectLabel "chan send commit: [read chanObj, slotOp send]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.send .int) [labelChan 0, .int 1] [] .stop)
    [evAcc .read (.chanObj (labelLoc 0)), evHb (.slotOp (labelLoc 0) 1 true)])
  passed := passed && (← expectLabel "chan send park (full): [read chanObj]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.send .int) [labelChan 2, .int 1] [] .stop)
    [evAcc .read (.chanObj (labelLoc 2))])
  passed := passed && (← expectLabel "chan send on closed (panicking): [read chanObj]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.send .int) [labelChan 3, .int 1] [] .stop)
    [evAcc .read (.chanObj (labelLoc 3))])
  passed := passed && (← expectLabel "chan recv buffered: [slotOp recv]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.recv [] .int) [labelChan 2] [] .stop)
    [evHb (.slotOp (labelLoc 2) 1 false)])
  passed := passed && (← expectLabel "chan recv closed-empty: [closeAcquire]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.recv [] .int) [labelChan 3] [] .stop)
    [evHb (.closeAcquire (labelLoc 3))])
  passed := passed && (← expectLabel "chan recv park (empty, open): []"
    (GoCore.Machine.applyChanOp emptyCtx labelCells (.recv [] .int) [labelChan 0] [] .stop) [])
  passed := passed && (← expectLabel "close: [write chanObj, closeOp]"
    (GoCore.Machine.applyChanOp emptyCtx labelCells .close [labelChan 0] [] .stop)
    [evAcc .write (.chanObj (labelLoc 0)), evHb (.closeOp (labelLoc 0) 1)])
  -- Select commits (the poll reads are the CALLER's, never the commit's).
  passed := passed && (← expectLabel "commitClause send: [slotOp send]"
    (GoCore.Machine.commitClause emptyCtx labelCells [] .stop (.sendEv (labelChan 0) (.int 1) .int (.seqn #[])))
    [evHb (.slotOp (labelLoc 0) 1 true)])
  passed := passed && (← expectLabel "commitClause recv buffered: [slotOp recv]"
    (GoCore.Machine.commitClause emptyCtx labelCells [] .stop (.recvEv (labelChan 2) [] .int (.seqn #[])))
    [evHb (.slotOp (labelLoc 2) 1 false)])
  passed := passed && (← expectLabel "commitClause recv closed: [closeAcquire]"
    (GoCore.Machine.commitClause emptyCtx labelCells [] .stop (.recvEv (labelChan 3) [] .int (.seqn #[])))
    [evHb (.closeAcquire (labelLoc 3))])
  passed := passed && (← expectTrue "LABEL select one-ready commit: poll THEN commit — [read chanObj, slotOp send]"
    (match GoCore.Machine.applySelectCore emptyCtx labelCells
        [(.send (.intLit 0) (.intLit 1) .int, .seqn #[])] none [labelChan 0, .int 1] [] .stop with
      | .ok (.done _ _ (some _) tr) => tr == [evAcc .read (.chanObj (labelLoc 0)), evHb (.slotOp (labelLoc 0) 1 true)]
      | _ => false))
  passed := passed && (← expectTrue "LABEL select park: the poll only — [read chanObj], blockedSelect"
    (match GoCore.Machine.applySelectCore emptyCtx labelCells
        [(.send (.intLit 0) (.intLit 1) .int, .seqn #[])] none [labelChan 2, .int 1] [] .stop with
      | .ok (.done (.blockedSelect ..) _ none tr) => tr == [evAcc .read (.chanObj (labelLoc 2))]
      | _ => false))
  passed := passed && (← expectLabel "select wake: the commit's action only, no re-poll — [slotOp send]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSelect [.sendEv (labelChan 0) (.int 1) .int (.seqn #[])] [] .stop))
    [evHb (.slotOp (labelLoc 0) 1 true)])
  -- Mutex.
  passed := passed && (← expectLabel "Mutex Lock acquire: [atomicWrite state, acquire]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .lock [.addr (labelLoc 4)] [] .stop)
    [evAcc .atomicWrite (wd 4 .mutex .state), evHb (.syncAcquire (labelLoc 4) false)])
  passed := passed && (← expectLabel "Mutex Lock park: [atomicWrite state]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .lock [.addr (labelLoc 5)] [] .stop)
    [evAcc .atomicWrite (wd 5 .mutex .state)])
  passed := passed && (← expectLabel "Mutex Unlock: [release, atomicWrite state] — the state Add AFTER the release"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .unlock [.addr (labelLoc 5)] [] .stop)
    [evHb (.syncRelease (labelLoc 5) false), evAcc .atomicWrite (wd 5 .mutex .state)])
  -- RWMutex (×6 with the TRY heads).
  passed := passed && (← expectLabel "RWMutex RLock: [read w, atomicRead readerCount, acquire]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .rlock [.addr (labelLoc 6)] [] .stop)
    [evAcc .read (wd 6 .rwmutex .w), evAcc .atomicRead (wd 6 .rwmutex .readerCount), evHb (.syncAcquire (labelLoc 6) false)])
  passed := passed && (← expectLabel "RWMutex RUnlock: [read w, atomicWrite readerCount, release toB]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .runlock [.addr (labelLoc 14)] [] .stop)
    [evAcc .read (wd 14 .rwmutex .w), evAcc .atomicWrite (wd 14 .rwmutex .readerCount), evHb (.syncRelease (labelLoc 14) true)])
  passed := passed && (← expectLabel "RWMutex Lock: [read w, atomicRead readerCount, acquire BOTH]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wlock [.addr (labelLoc 6)] [] .stop)
    [evAcc .read (wd 6 .rwmutex .w), evAcc .atomicRead (wd 6 .rwmutex .readerCount), evHb (.syncAcquire (labelLoc 6) true)])
  passed := passed && (← expectLabel "RWMutex Unlock: [read w, atomicWrite readerCount, release]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wunlock [.addr (labelLoc 15)] [] .stop)
    [evAcc .read (wd 15 .rwmutex .w), evAcc .atomicWrite (wd 15 .rwmutex .readerCount), evHb (.syncRelease (labelLoc 15) false)])
  passed := passed && (← expectLabel "RWMutex TryRLock acquire: [read w, atomicRead readerCount, acquire]"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryRLock []) (labelLoc 6) (.rwmutex false 0 0) false [] [] .stop)
    [evAcc .read (wd 6 .rwmutex .w), evAcc .atomicRead (wd 6 .rwmutex .readerCount), evHb (.syncAcquire (labelLoc 6) false)])
  passed := passed && (← expectLabel "RWMutex TryRLock spurious: [read w] — no go_mem kind, no acquire"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryRLock []) (labelLoc 6) (.rwmutex false 0 0) true [] [] .stop)
    [evAcc .read (wd 6 .rwmutex .w)])
  passed := passed && (← expectLabel "RWMutex TryLock acquire: [read w, atomicRead readerCount, acquire BOTH]"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryWLock []) (labelLoc 6) (.rwmutex false 0 0) false [] [] .stop)
    [evAcc .read (wd 6 .rwmutex .w), evAcc .atomicRead (wd 6 .rwmutex .readerCount), evHb (.syncAcquire (labelLoc 6) true)])
  passed := passed && (← expectLabel "RWMutex TryLock held: [read w]"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryWLock []) (labelLoc 15) (.rwmutex true 0 0) false [] [] .stop)
    [evAcc .read (wd 15 .rwmutex .w)])
  -- WaitGroup.
  passed := passed && (← expectLabel "WaitGroup Add(+1 from 0): [read sema, atomicWrite state]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wgAdd [.addr (labelLoc 7), .int 1] [] .stop)
    [evAcc .read (wd 7 .waitGroup .sema), evAcc .atomicWrite (wd 7 .waitGroup .state)])
  passed := passed && (← expectLabel "WaitGroup Done: [atomicWrite state, release]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wgAdd [.addr (labelLoc 8), .int (-1)] [] .stop)
    [evAcc .atomicWrite (wd 8 .waitGroup .state), evHb (.syncRelease (labelLoc 8) false)])
  passed := passed && (← expectLabel "WaitGroup Wait fast: [atomicRead state, acquire]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wgWait [.addr (labelLoc 7)] [] .stop)
    [evAcc .atomicRead (wd 7 .waitGroup .state), evHb (.syncAcquire (labelLoc 7) false)])
  passed := passed && (← expectLabel "WaitGroup Wait park (first waiter): [write sema, atomicRead state]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .wgWait [.addr (labelLoc 8)] [] .stop)
    [evAcc .write (wd 8 .waitGroup .sema), evAcc .atomicRead (wd 8 .waitGroup .state)])
  -- Once.
  passed := passed && (← expectLabel "Once fresh Do: [atomicWrite m]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells (.onceBegin [.var (vid "b")]) [.addr (labelLoc 9)] labelEnvB .stop)
    [evAcc .atomicWrite (wd 9 .once .m)])
  passed := passed && (← expectLabel "Once observe: [atomicRead done, acquire] (F5: recorded before the acquire — pre-existing, recorded)"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells (.onceBegin [.var (vid "b")]) [.addr (labelLoc 10)] labelEnvB .stop)
    [evAcc .atomicRead (wd 10 .once .done), evHb (.syncAcquire (labelLoc 10) false)])
  passed := passed && (← expectLabel "Once park: [atomicWrite m]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells (.onceBegin [.var (vid "b")]) [.addr (labelLoc 12)] labelEnvB .stop)
    [evAcc .atomicWrite (wd 12 .once .m)])
  passed := passed && (← expectLabel "Once complete: [atomicWrite done, release, atomicWrite m]"
    (GoCore.Machine.applySyncOpCore emptyCtx labelCells .onceComplete [.addr (labelLoc 12)] [] .stop)
    [evAcc .atomicWrite (wd 12 .once .done), evHb (.syncRelease (labelLoc 12) false), evAcc .atomicWrite (wd 12 .once .m)])
  -- Mutex TryLock.
  passed := passed && (← expectLabel "Mutex TryLock acquire: [atomicWrite state, acquire]"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryLock []) (labelLoc 4) (.mutex false) false [] [] .stop)
    [evAcc .atomicWrite (wd 4 .mutex .state), evHb (.syncAcquire (labelLoc 4) false)])
  passed := passed && (← expectLabel "Mutex TryLock spurious: [atomicWrite state] — gc's lost CAS, no acquire"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryLock []) (labelLoc 4) (.mutex false) true [] [] .stop)
    [evAcc .atomicWrite (wd 4 .mutex .state)])
  passed := passed && (← expectLabel "Mutex TryLock held: [] — the plain early return"
    (GoCore.Machine.applyTryLock emptyCtx labelCells (.tryLock []) (labelLoc 5) (.mutex true) false [] [] .stop) [])
  -- sync/atomic (×5 heads, CAS both outcomes).
  passed := passed && (← expectLabel "atomic Load: [acquire, atomicRead] — acquire FIRST"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.load, .int32, []⟩ [.addr (labelLoc 11)] [] .stop)
    [evHb (.atomicAcquire (labelLoc 11)), evAcc .atomicRead (.data (labelLoc 11))])
  passed := passed && (← expectLabel "atomic Store: [atomicWrite, releaseStore]"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.store, .int32, []⟩ [.addr (labelLoc 11), .int 1 .int32] [] .stop)
    [evAcc .atomicWrite (.data (labelLoc 11)), evHb (.atomicReleaseStore (labelLoc 11))])
  passed := passed && (← expectLabel "atomic Add: [atomicWrite, releaseAcquire]"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.add, .int32, []⟩ [.addr (labelLoc 11), .int 1 .int32] [] .stop)
    [evAcc .atomicWrite (.data (labelLoc 11)), evHb (.atomicReleaseAcquire (labelLoc 11))])
  passed := passed && (← expectLabel "atomic Swap: [atomicWrite, releaseAcquire]"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.swap, .int32, []⟩ [.addr (labelLoc 11), .int 1 .int32] [] .stop)
    [evAcc .atomicWrite (.data (labelLoc 11)), evHb (.atomicReleaseAcquire (labelLoc 11))])
  passed := passed && (← expectLabel "atomic CAS success: [atomicWrite, releaseAcquire]"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.cas, .int32, []⟩ [.addr (labelLoc 11), .int 0 .int32, .int 1 .int32] [] .stop)
    [evAcc .atomicWrite (.data (labelLoc 11)), evHb (.atomicReleaseAcquire (labelLoc 11))])
  passed := passed && (← expectLabel "atomic CAS failure: [atomicWrite, acquire]"
    (GoCore.Machine.applyAtomicOp emptyCtx labelCells ⟨.cas, .int32, []⟩ [.addr (labelLoc 11), .int 5 .int32, .int 1 .int32] [] .stop)
    [evAcc .atomicWrite (.data (labelLoc 11)), evHb (.atomicAcquire (labelLoc 11))])
  -- Wakes: the parked op's ACTION only, never an access.
  passed := passed && (← expectLabel "wake blocked send: [slotOp send]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSend (some (labelLoc 0)) (.int 1) .stop))
    [evHb (.slotOp (labelLoc 0) 1 true)])
  passed := passed && (← expectLabel "wake blocked recv (buffered): [slotOp recv]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedRecv (some (labelLoc 2)) [] .int [] .stop))
    [evHb (.slotOp (labelLoc 2) 1 false)])
  passed := passed && (← expectLabel "wake blocked recv (closed): [closeAcquire]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedRecv (some (labelLoc 3)) [] .int [] .stop))
    [evHb (.closeAcquire (labelLoc 3))])
  passed := passed && (← expectLabel "wake blocked Lock: [acquire]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSync .lock (labelLoc 4) [] .stop))
    [evHb (.syncAcquire (labelLoc 4) false)])
  passed := passed && (← expectLabel "wake blocked RLock: [acquire]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSync .rlock (labelLoc 6) [] .stop))
    [evHb (.syncAcquire (labelLoc 6) false)])
  passed := passed && (← expectLabel "wake blocked write-Lock: [acquire BOTH]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSync .wlock (labelLoc 6) [] .stop))
    [evHb (.syncAcquire (labelLoc 6) true)])
  passed := passed && (← expectLabel "wake blocked Wait: [acquire]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSync .wgWait (labelLoc 7) [] .stop))
    [evHb (.syncAcquire (labelLoc 7) false)])
  passed := passed && (← expectLabel "wake blocked Once.Do: [acquire]"
    (GoCore.Machine.resumeThread emptyCtx labelCells (.blockedSync (.onceBegin [.var (vid "b")]) (labelLoc 10) labelEnvB .stop))
    [evHb (.syncAcquire (labelLoc 10) false)])
  -- Pairing tables (the partner's action attributed to it).
  passed := passed && (← expectTrue "LABEL pairing arriving send, cap 0: [rendezvous j]"
    (GoCore.Machine.pairSendEvents (labelLoc 1) 0 3 == [evHb (.rendezvous 3)]))
  passed := passed && (← expectTrue "LABEL pairing arriving send, cap 1: [slotOp send, attributed j (slotOp recv)]"
    (GoCore.Machine.pairSendEvents (labelLoc 0) 1 3
      == [evHb (.slotOp (labelLoc 0) 1 true), .attributed 3 (evHb (.slotOp (labelLoc 0) 1 false))]))
  passed := passed && (← expectTrue "LABEL pairing arriving recv at an empty buffer: [rendezvous j]"
    (GoCore.Machine.pairRecvEvents (labelLoc 1) 0 true 3 == [evHb (.rendezvous 3)]))
  passed := passed && (← expectTrue "LABEL pairing arriving recv at a full buffer: [slotOp recv, attributed j (slotOp send)] — head THEN refill"
    (GoCore.Machine.pairRecvEvents (labelLoc 2) 1 false 3
      == [evHb (.slotOp (labelLoc 2) 1 false), .attributed 3 (evHb (.slotOp (labelLoc 2) 1 true))]))
  -- The spawn (a pool step): the edge to the child = threads.size, then the child's entry read attributed to it.
  passed := passed && (← expectTrue "LABEL spawn of a plain function: [spawn 1] (threads.size = 1), action .spawned 1"
    (spawnLabelOf (GoCore.Machine.stepMulti spawnCtx ⟨#[.running spawnPlainCfg none], spawnStore, 0⟩ [])
      == some (some 1, [evHb (.spawn 1)])))
  passed := passed && (← expectTrue "LABEL spawn with a pointer-box value-receiver dispatch: [spawn 1, attributed 1 (read receiver)]"
    (spawnLabelOf (GoCore.Machine.stepMulti spawnCtx ⟨#[.running spawnDispatchCfg none], spawnStore, 0⟩ [])
      == some (some 1, [evHb (.spawn 1), .attributed 1 (evAcc .read (.data (labelLoc 0)))])))
  passed := passed && (← expectTrue "LABEL spawn from thread 1 of 2: the child is threads.size = 2 in the edge AND the attribution"
    (spawnLabelOf (GoCore.Machine.stepMulti spawnCtx ⟨#[.running (.next .stop) none, .running spawnDispatchCfg none], spawnStore, 1⟩ [])
      == some (some 2, [evHb (.spawn 2), .attributed 2 (evAcc .read (.data (labelLoc 0)))])))
  -- Route α (Stage D): the dedup checker's new accepted shape rides this do-block
  -- (`main` is at the recursion-depth limit even with its `maxRecDepth` bump).
  passed := passed && (← dedupAlphaFacts)
  return passed

/-! ## Seeded-heap slice B: the seed file, `--arg-ref`, the seeded observation

[AGENT worker, lane `cli/seeded-heap-b-1012`] 2026-10-12 (design
`docs/2026-10-09_seeded-heap-design.md` §1/§5/§6; [USER] Mike 2026-10-12 agreed to the two
strategic questions, relayed). Their own do-block (`main`'s is at the elaborator's
recursion-depth limit). The byte-level controls through the real CLI are
`scripts/check-wire-boundary`'s seeded section; these pin the pieces. -/

/-- `type Node struct { next *Node; val int }` after the reserved prefix (index 2), and two
local types both spelled `T` (indices 3, 4) — the D2 ambiguity. -/
private def seedEvalTypes : GoCore.TypeEnv :=
  GoCore.TypeEnv.reserved
    |>.push (⟨"main.Node"⟩, .struct #[⟨"next", .pointer (.defined 2), false⟩, ⟨"val", .int .int, false⟩])
    |>.push (⟨"main.T·1"⟩, .defined (.int .int))
    |>.push (⟨"main.T·2"⟩, .defined .bool)

private def seedDecode (text : String) : Except String (Array GoCore.Machine.SeedCell) :=
  SeedFile.decodeSeedBytes seedEvalTypes text.toUTF8

private def seedDecodeErr (text : String) : String :=
  match seedDecode text with
  | .ok _ => "<decoded>"
  | .error e => e

/-- `func F(p *int) (z int) { *p = *p + 1; z = *p }` — the `inc` shape (design P1/P3). -/
private def seedIncProgram : GoCore.Program := {
  funcs := #[{
    id := ⟨"F"⟩,
    args := #[{ id := vid "p", typ := .pointer (.int .int) }],
    results := #[{ id := vid "z", typ := .int .int }],
    body := .seqn #[
      .assign (.addr (.var (vid "p"))) (.add (.deref (.var (vid "p")) (.int .int)) (.intLit 1 .int)),
      .assign (.var (vid "z")) (.deref (.var (vid "p")) (.int .int))] }],
  typeDefs := GoCore.TypeEnv.reserved }

/-- `$pkginit` writing the one global, `g = 7` — the `SEED-BASE` pins' initializer, so the post-init
allocator bound (the seed's base) is 1, not 0. -/
private def seedBaseInit : GoCore.Func :=
  { id := GoCore.pkgInitFuncId, args := #[], results := #[],
    body := .assign (.addr (.global 0)) (.intLit 7 .int) }

/-- `seedIncProgram` with one global `g` and `seedBaseInit`. -/
private def seedIncInitProgram : GoCore.Program :=
  { seedIncProgram with
    funcs := seedIncProgram.funcs.push seedBaseInit,
    globals := #[{ name := "g", typ := .int }] }

/-- The same global and initializer with a no-argument subject `F() (z int) { z = g }` — the
empty-seed `SEED-BASE` pin (an empty seed can bind no reference, and `inc` dereferences). -/
private def seedBaseNoArgProgram : GoCore.Program :=
  { seedIncInitProgram with
    funcs := #[
      { id := ⟨"F"⟩, args := #[], results := #[{ id := vid "z", typ := .int .int }],
        body := .assign (.var (vid "z")) (.deref (.global 0) (.int .int)) },
      seedBaseInit] }

private def seedFacts : IO Bool := do
  let mut passed := true
  -- The decoder: the cycle between two Node cells decodes onto slice A's types (fields as given,
  -- the core orders them); a pointer cell into a field.
  passed := passed && (← expectStrEq "SEED-B: a two-cell cycle and a field pointer decode onto SeedCell"
    (match seedDecode "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"Node\",\"value\":{\"next\":{\"ref\":{\"cell\":1,\"path\":[]}},\"val\":2}},{\"type\":\"Node\",\"value\":{\"val\":3,\"next\":{\"ref\":{\"cell\":0,\"path\":[]}}}},{\"type\":\"**Node\",\"value\":{\"nil\":true}},{\"type\":\"[2]*int\",\"value\":[{\"ref\":{\"cell\":0,\"path\":[\"val\"]}},{\"nil\":true}]}]}" with
     | .ok cells => toString (repr cells)
     | .error e => e)
    (toString (repr (#[
      { typ := .defined 2, value := .struct [("next", .ref 1 []), ("val", .int 2)] },
      { typ := .defined 2, value := .struct [("next", .ref 0 []), ("val", .int 3)] },
      { typ := .pointer (.pointer (.defined 2)), value := .nil },
      { typ := .array 2 (.pointer (.int .int)), value := .array [.ref 0 [.field "val"], .nil] }
      ] : Array GoCore.Machine.SeedCell))))
  -- The decoder's refusals, each by name.
  passed := passed && (← expectStrEq "SEED-B: an ambiguous Ident refuses (D2), naming both keys"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"T\",\"value\":1}]}")
    "seed.cells[0].type: type T: ambiguous — 2 declared types are spelled T (main.T·1, main.T·2); golean-seed-v1 refuses, never picks (D2)")
  passed := passed && (← expectStrEq "SEED-B: an undeclared Ident refuses"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"Nope\",\"value\":1}]}")
    "seed.cells[0].type: type Nope: no declared type of that name in the program")
  passed := passed && (← expectStrEq "SEED-B: a string type spelling is not in v1"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"[2]string\",\"value\":1}]}")
    "seed.cells[0].type: type spelling [2]string: string is not in golean-seed-v1")
  passed := passed && (← expectStrEq "SEED-B: a refusal inside *T names the whole spelling (review NIT-1)"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"*\",\"value\":1}]}")
    "seed.cells[0].type: type spelling *: not in the golean-seed-v1 type grammar (bool | int | int8 | … | uint64 | [<nat>]T | *T | <Ident>)")
  passed := passed && (← expectStrEq "SEED-B: a declared type spelled like an out-of-v1 builtin is the D2 ambiguity (review NIT-2)"
    (match SeedFile.parseTypeSpelling (seedEvalTypes.push (⟨"main.float64"⟩, .struct #[])) "float64" 8 "float64" with
     | .ok _ => "<resolved>" | .error e => e)
    "type float64: ambiguous — the builtin float64 and a declared type spelled float64; golean-seed-v1 refuses, never picks (D2)")
  passed := passed && (← expectStrEq "SEED-B: a declared type named like a keyword prefix resolves as an Ident (review MEDIUM-1)"
    (match SeedFile.parseTypeSpelling (seedEvalTypes.push (⟨"main.channel"⟩, .struct #[])) "*channel" 9 "*channel" with
     | .ok t => toString (repr t) | .error e => e)
    (toString (repr (GoCore.Ty.pointer (.defined 5)))))
  passed := passed && (← expectStrEq "SEED-B: a bare type keyword is its class's refusal"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"chan int\",\"value\":1}]}")
    "seed.cells[0].type: type spelling chan int: a channel type is not in golean-seed-v1")
  passed := passed && (← expectStrEq "SEED-B: any struct with a field named ref refuses naming the v1 limit (review LOW-1)"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"Node\",\"value\":{\"val\":1,\"ref\":2}}]}")
    "seed.cells[0].value: an object with a `ref` or `nil` key is the reference / nil form and carries nothing else (got keys [\"ref\", \"val\"]) — a struct with a field named ref or nil is not expressible in golean-seed-v1")
  passed := passed && (← expectStrEq "SEED-B: an exponent number refuses by TOKEN (1e2 parses as 100)"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"int\",\"value\":1e2}]}")
    "number 1e2: a fraction or exponent is not allowed in golean-seed-v1 (integers only)")
  passed := passed && (← expectStrEq "SEED-C: a negative zero refuses by TOKEN at an unsigned kind (review NIT-1; the Go twin refuses it too)"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"uint8\",\"value\":-0}]}")
    "number -0: a negative zero is not a golean-seed-v1 integer (write 0; the sign would be lost, and an unsigned kind refuses a sign)")
  passed := passed && (← expectStrEq "SEED-C: -0 refuses at a signed kind too (the kind is the core's; the token is judged), while -1 and 0 decode"
    (match seedDecode "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"[2]int\",\"value\":[-1,0]}]}", seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"[2]int\",\"value\":[1,-0]}]}" with
      | .ok _, e => e
      | .error e, _ => s!"unexpected refusal: {e}")
    "number -0: a negative zero is not a golean-seed-v1 integer (write 0; the sign would be lost, and an unsigned kind refuses a sign)")
  passed := passed && (← expectStrEq "SEED-B: a digit inside a string is not a number token"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"[1]int\",\"value\":[{\"nil\":true}]}],\"x\":\"1.5e3\"}")
    "seed: expected exactly keys [\"cells\", \"schema\"], got [\"cells\", \"schema\", \"x\"]")
  passed := passed && (← expectStrEq "SEED-B: {\"nil\": false} refuses"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"*int\",\"value\":{\"nil\":false}}]}")
    "seed.cells[0].value.nil: expected true (a nil pointer is {\"nil\":true}) — a struct with a field named ref or nil is not expressible in golean-seed-v1")
  passed := passed && (← expectStrEq "SEED-B: a ref with an extra key refuses"
    (seedDecodeErr "{\"schema\":\"golean-seed-v1\",\"cells\":[{\"type\":\"*int\",\"value\":{\"ref\":{\"cell\":0,\"path\":[],\"x\":1}}}]}")
    "seed.cells[0].value.ref: expected exactly keys [\"cell\", \"path\"], got [\"cell\", \"path\", \"x\"]")
  passed := passed && (← expectStrEq "SEED-B: a wrong schema refuses"
    (seedDecodeErr "{\"schema\":\"golean-seed-v0\",\"cells\":[]}")
    "seed.schema: expected \"golean-seed-v1\", got \"golean-seed-v0\"")
  -- `--arg-ref`'s grammar.
  passed := passed && (← expectStrEq "SEED-B: --arg-ref 0.a[3].b parses root-first"
    (match SeedFile.parseArgRef "0.a[3].b" with
     | .ok r => toString (repr r) | .error e => e)
    (toString (repr ((0, [.field "a", .index 3, .field "b"]) : Nat × List GoCore.Machine.SeedPathElem))))
  passed := passed && (← expectTrue "SEED-B: --arg-ref refuses 01, 0., 0[], 0[1, x"
    (["01", "0.", "0[]", "0[1", "x", "", "0.a.", "0[-1]"].all fun t => (SeedFile.parseArgRef t).toOption.isNone))
  -- A seeded RUN's readout through the pool entry and the seeded observation (b = 0: no globals,
  -- no init — the seed is the first allocation).
  passed := passed && (← expectStrEq "SEED-B: inc over a seeded int cell — result and final cell"
    (match GoCore.Machine.runProgramPoolSeededOutM 1000 seedIncProgram "F"
        #[{ typ := .int .int, value := .int 41 }] #[.ref 0 []] with
     | .ok sr => (CLI.seededObs (CLI.ObsCtx.ofEntry seedIncProgram "F") sr).2.compress
     | .error (e, _) => s!"stopped: {e.message}")
    "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"seed\":[{\"kind\":\"int\",\"tag\":\"int\",\"value\":42}],\"status\":\"ok\",\"values\":[{\"kind\":\"int\",\"tag\":\"int\",\"value\":42}]}")
  -- RE-PIN 19 (2026-10-12): the readout CARRIES the seed's base, on both drivers, equal to the
  -- setup's slot 0 — 0 on `seedIncProgram` (no globals, no init: the seed is the first
  -- allocation), 1 on its twin with one global and an initializer (the post-init bound), and 0
  -- for the empty seed (no slot). Before the re-pin the CLI re-ran the setup to learn it.
  let seedOne : Array GoCore.Machine.SeedCell := #[{ typ := .int .int, value := .int 41 }]
  let baseReport (program : GoCore.Program) (seed : Array GoCore.Machine.SeedCell)
      (args : Array GoCore.Machine.SeedArg) : String :=
    let slot0 := match GoCore.Machine.runProgramSetupSeededM 1000 program "F" seed args with
      | .ok (_, _, _, _, slots, _) =>
          match slots[0]? with
          | some (Loc.base a) => s!"slot0 {a.id}"
          | some _ => "slot0 not-a-base"
          | none => "slot0 none"
      | .error e => s!"setup stopped: {e.message}"
    let pool := match GoCore.Machine.runProgramPoolSeededOutM 1000 program "F" seed args with
      | .ok sr => s!"pool {sr.base}"
      | .error (e, _) => s!"pool stopped: {e.message}"
    let seq := match GoCore.Machine.runProgramSeededM 1000 program "F" seed args with
      | .ok sr => s!"seq {sr.base}"
      | .error e => s!"seq stopped: {e.message}"
    s!"{slot0}; {pool}; {seq}"
  passed := passed && (← expectStrEq "SEED-BASE: the readout's base is the setup's slot 0 — 0 with no globals and no init"
    (baseReport seedIncProgram seedOne #[.ref 0 []]) "slot0 0; pool 0; seq 0")
  passed := passed && (← expectStrEq "SEED-BASE: the readout's base is the setup's slot 0 — 1 after one global and its initializer"
    (baseReport seedIncInitProgram seedOne #[.ref 0 []]) "slot0 1; pool 1; seq 1")
  passed := passed && (← expectStrEq "SEED-BASE: the empty seed has no slot and base 0 (the erasure statements' literal)"
    (baseReport seedBaseNoArgProgram #[] #[]) "slot0 none; pool 0; seq 0")
  -- DC03 (deep-clean review 2026-10-26; [USER] ruling 2026-10-26, relayed): the seed's
  -- materialization budget — phase 0 of `seedCells` judges every cell's type against the core's
  -- own budgets (`sliceCapBudget` per written dimension, `arrayFootprintBudget` for the footprint)
  -- and resolves its value BEFORE any allocation. The review's reproduction (`[67108864]int`,
  -- value `[]`, fuel 0) was a cap kill with no observation; it is now a named refusal at the
  -- setup entry, with the budget in the message, at fuel 0 (setup allocation is not fuel-bounded).
  -- `seedIncProgram` (no globals, no init: nothing runs before the seed) over `seedEvalTypes`
  -- (`Node` at index 2: two leaves), fuel 0, the pointer argument `nil`.
  let seedBudgetProgram : GoCore.Program := { seedIncProgram with typeDefs := seedEvalTypes }
  let seedSetup (seed : Array GoCore.Machine.SeedCell) : String :=
    match GoCore.Machine.runProgramSetupSeededM 0 seedBudgetProgram "F" seed #[.nil] with
    | .ok _ => "ok"
    | .error e => e.message
  passed := passed && (← expectStrEq "SEED-BUDGET: the review's [67108864]int with [] refuses at the dimension bound, nothing allocated"
    (seedSetup #[{ typ := .array 67108864 (.int .int), value := .array [] }])
    "seed: cell 0: an array type of 67108864 elements exceeds the interpreter's materialization budget (8388608 elements, sliceCapBudget — the run-time make guard's count bound; BUG-090 cost boundary, refused by name)")
  passed := passed && (← expectStrEq "SEED-BUDGET: one over the dimension bound refuses, even under a zero outer dimension (the decoder refuses the same spelling)"
    (seedSetup #[{ typ := .array 0 (.array 8388609 (.int .int)), value := .array [] }])
    "seed: cell 0: an array type of 8388609 elements exceeds the interpreter's materialization budget (8388608 elements, sliceCapBudget — the run-time make guard's count bound; BUG-090 cost boundary, refused by name)")
  passed := passed && (← expectStrEq "SEED-BUDGET: dimensions in budget but the footprint through the nesting past arrayFootprintBudget refuses"
    (seedSetup #[{ typ := .array 3 (.array 8388608 (.int .int)), value := .array [] }])
    "seed: cell 0: type [3][8388608]int of 25165824 scalar elements through its nesting exceeds the interpreter's materialization budget (16777216 elements, arrayFootprintBudget — the bound the wire decoder and the run-time make guard charge; BUG-078 residual (3), refused by name)")
  passed := passed && (← expectStrEq "SEED-BUDGET: a declared struct's fields count toward the footprint (a cell of [4194304]Node: 2 leaves each)"
    (seedSetup #[{ typ := .array 4194304 (.defined 2), value := .array [] }])
    "seed: cell 0: expected array(4194304), got 0 element(s)")
  passed := passed && (← expectStrEq "SEED-BUDGET: the same over the footprint — [8388609]Node is 16777218 leaves"
    (seedSetup #[{ typ := .array 8388609 (.defined 2), value := .array [] }])
    "seed: cell 0: an array type of 8388609 elements exceeds the interpreter's materialization budget (8388608 elements, sliceCapBudget — the run-time make guard's count bound; BUG-090 cost boundary, refused by name)")
  passed := passed && (← expectStrEq "SEED-BUDGET: [8388608]Node is 16777216 leaves — at the footprint budget, dimension at its bound: admitted past phase 0 (the value shape refuses next, nothing allocated)"
    (seedSetup #[{ typ := .array 8388608 (.defined 2), value := .array [] }])
    "seed: cell 0: expected array(8388608), got 0 element(s)")
  passed := passed && (← expectStrEq "SEED-BUDGET: a wrong value shape still refuses by its own name, before any allocation"
    (seedSetup #[{ typ := .array 2 (.int .int), value := .array [] }])
    "seed: cell 0: expected array(2), got 0 element(s)")
  passed := passed && (← expectStrEq "SEED-BUDGET: a later cell's budget refusal names its cell"
    (seedSetup #[{ typ := .int .int, value := .int 1 }, { typ := .array 8388609 .bool, value := .array [] }])
    "seed: cell 1: an array type of 8388609 elements exceeds the interpreter's materialization budget (8388608 elements, sliceCapBudget — the run-time make guard's count bound; BUG-090 cost boundary, refused by name)")
  passed := passed && (← expectStrEq "SEED-BUDGET: at the dimension bound with a zero outer dimension ([0][8388608]int, footprint 0) the setup completes"
    (seedSetup #[{ typ := .array 0 (.array 8388608 (.int .int)), value := .array [] }]) "ok")
  passed := passed && (← expectStrEq "SEED-BUDGET: a small nested array with its value, and a two-cell cycle, complete (the controls)"
    (seedSetup #[{ typ := .array 2 (.array 3 (.int .int)), value := .array [.array [.int 1, .int 2, .int 3], .array [.int 4, .int 5, .int 6]] },
                 { typ := .defined 2, value := .struct [("next", .ref 2 []), ("val", .int 1)] },
                 { typ := .defined 2, value := .struct [("next", .ref 1 []), ("val", .int 2)] }]) "ok")
  -- The seed-relative rendering over a synthetic readout: b = 4, two cells; a field pointer into
  -- cell 1 and an index pointer into cell 0 render as `seedRef`; a pointer below the seed
  -- refuses the WHOLE observation, naming the position.
  let synth (vals : Array GoValue) : GoCore.Machine.SeededReadout :=
    { readout := { values := vals }, base := 4, seedFinal := #[.int 1 .int, .addr (.index (.base ⟨4⟩) 2)] }
  let inside := CLI.seededObs ⟨#[], #[.pointer (.int .int)]⟩ (synth #[.addr (.field (.base ⟨5⟩) ⟨"main.Node"⟩ "next")])
  passed := passed && (← expectStrEq "SEED-B: seed-relative observation (seedRef in a result and in a cell)"
    inside.2.compress
    "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"seed\":[{\"kind\":\"int\",\"tag\":\"int\",\"value\":1},{\"cell\":0,\"path\":[2],\"tag\":\"seedRef\"}],\"status\":\"ok\",\"values\":[{\"cell\":1,\"path\":[\"next\"],\"tag\":\"seedRef\"}]}")
  passed := passed && (← expectStrEq "SEED-B: an escaping pointer refuses the whole observation (unsupported)"
    (CLI.seededObs ⟨#[], #[.pointer (.int .int)]⟩ (synth #[.addr (.base ⟨2⟩)])).2.compress
    "{\"message\":\"seed readout: result 0 holds a pointer outside the seed (root address 2: a parameter, result, global or run-allocated cell) — not expressible seed-relative\",\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"unsupported\"}")
  -- The decoder: a seeded observation round-trips; a seedRef needs a `seed` key and a cell
  -- inside it; the unseeded key set is unchanged.
  passed := passed && (← expectTrue "SEED-B: decodeObservation accepts the seeded encoder's output"
    (CLI.decodeObservation "left" inside.2.compress).isOk)
  passed := passed && (← expectTrue "SEED-B: decodeObservation refuses a seedRef without a seed key"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"cell\":0,\"path\":[],\"tag\":\"seedRef\"}]}").isOk)
  passed := passed && (← expectTrue "SEED-B: decodeObservation refuses a seedRef cell outside the seed"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"seed\":[{\"tag\":\"bool\",\"value\":true}],\"status\":\"ok\",\"values\":[{\"cell\":1,\"path\":[],\"tag\":\"seedRef\"}]}").isOk)
  passed := passed && (← expectTrue "SEED-B: decodeObservation refuses a seedRef with an extra key"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"seed\":[{\"tag\":\"bool\",\"value\":true}],\"status\":\"ok\",\"values\":[{\"cell\":0,\"id\":3,\"path\":[],\"tag\":\"seedRef\"}]}").isOk)
  passed := passed && (← expectTrue "SEED-B: decodeObservation refuses a seed key on a panic observation"
    !(CLI.decodeObservation "left"
      "{\"message\":\"x\",\"output\":\"\",\"schema\":\"golean-observation-v1\",\"seed\":[],\"status\":\"panic\"}").isOk)
  -- Unseeded output is byte-identical: a raw `addr` id, no `seed` key.
  passed := passed && (← expectStrEq "SEED-B: the unseeded observation keeps raw addr ids and no seed key"
    (CLI.observationOfRun ⟨#[], #[.pointer (.int .int)]⟩ (.ok { values := #[.addr (.base ⟨3⟩)] })).compress
    "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"id\":3,\"tag\":\"addr\"}]}")
  pure passed

/-- Release-readiness item 22's observation-shape pins (2026-10-12): their own do-block (`main`'s
is at the compiler's limit). -/
private def observationShapeFacts : IO Bool := do
  let mut passed := true
  -- Release-readiness item 22 (2026-10-12; [USER] Mike (item 22: fix), relayed; the decisions
  -- [AGENT]). (a) The CLI-level `status:error` observation carries `output` (empty: no step ran)
  -- and decodes under the unchanged exact-keys rule for `error` (`message, output, schema,
  -- status`); the former key-less shape still refuses. (b) A func value is refused BY NAME at
  -- the readout (status `unsupported`), bare, in a struct field, in an array, and as an interface
  -- box of a func type even when the func is nil — the observation never spells a `func` tag
  -- (the decoder has none; the Go observer refuses `reflect.Func`). Each measured red against
  -- main's binary at c266ce6b (key-less error shape; `{"tag":"func"}` under status `ok`).
  passed := passed && (← expectStrEq "ITEM-22 (a): the CLI-level error observation's exact shape (output key present, empty)"
    (CLI.cliErrorJson "x.json: cannot read input").compress
    "{\"message\":\"x.json: cannot read input\",\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"error\"}")
  passed := passed && (← expectTrue "ITEM-22 (a): the CLI-level error observation decodes (observation-eq's decoder)"
    (CLI.decodeObservation "left" (CLI.cliErrorJson "x.json: cannot read input").compress).isOk)
  passed := passed && (← expectTrue "ITEM-22 (a): the former key-less error shape still refuses (the exact-keys rule is unchanged)"
    !(CLI.decodeObservation "left"
      "{\"message\":\"x\",\"schema\":\"golean-observation-v1\",\"status\":\"error\"}").isOk)
  -- A type table declaring `Fn` (over `func()`) and `Box` (`F Fn; N int`). Result 0 is
  -- an int, result 1 the position under test with its DECLARED type `ty` (the pre-merge
  -- review's MEDIUM-1/2: the static walk refuses a func-typed declared position, nil or not;
  -- the value walk checks an interface box's DYNAMIC type).
  let fnTy : GoCore.Ty := .funcType [] [] false
  -- After the two reserved entries (index 1 is BUG-099's synthetic runtime-error id): Fn = 2, Box = 3.
  let tbl : GoCore.TypeEnv := GoCore.TypeEnv.reserved ++ #[(⟨"main.Fn"⟩, .defined fnTy),
    (⟨"main.Box"⟩, .struct #[{ name := "F", typ := .defined 2 }, { name := "N", typ := .int .int }])]
  let anyTy : GoCore.Ty := .interface ⟨"any"⟩
  let funcObs (ty : GoCore.Ty) (v : GoValue) : String :=
    (CLI.observationOfRun ⟨tbl, #[.int .int, ty]⟩ (.ok { values := #[.int 7 .int, v] })).compress
  let funcRefused (ty : GoCore.Ty) (v : GoValue) (w : String) : Bool :=
    let enc := funcObs ty v
    (enc.splitOn "\"status\":\"unsupported\"").length == 2 &&
      (enc.splitOn s!"observation of result 1, which {w}: a Go func value has no observable identity").length == 2 &&
      (enc.splitOn "\"tag\":\"func\"").length == 1 && (CLI.decodeObservation "left" enc).isOk
  passed := passed && (← expectTrue "ITEM-22 (b): a func-typed result refuses by its declared type (non-nil)"
    (funcRefused fnTy (.funcVal ⟨"add1"⟩ []) "has a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): a NIL func-typed result refuses by its declared type"
    (funcRefused fnTy .nil "has a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): a nil result of a DECLARED func type refuses (Fn, resolved through the table)"
    (funcRefused (.defined 2) .nil "has Fn, declared over a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): a struct with a nil func field refuses by its declared type"
    (funcRefused (.defined 3) (.struct ⟨"main.Box"⟩ #[("F", .nil), ("N", .int 3 .int)])
      "has field F of Box, Fn, declared over a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): an array of nil funcs refuses by its declared type"
    (funcRefused (.array 2 fnTy) (.array #[.nil, .nil]) "has an array element of a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): an interface box of a literal func type refuses by its dynamic type"
    (funcRefused anyTy (.interface fnTy (.funcVal ⟨"add1"⟩ [])) "holds an interface box of a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): a boxed NIL of a declared func type refuses (MEDIUM-1: any(Fn(nil)))"
    (funcRefused anyTy (.interface (.defined 2) .nil) "holds an interface box of Fn, declared over a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): a boxed struct with a nil func field refuses by the box's dynamic type"
    (funcRefused anyTy (.interface (.defined 3) (.struct ⟨"main.Box"⟩ #[("F", .nil), ("N", .int 3 .int)]))
      "holds an interface box of field F of Box, Fn, declared over a func type"))
  passed := passed && (← expectTrue "ITEM-22 (b): the value walk alone (a func value under a non-func declared type) still refuses"
    (funcRefused anyTy (.funcVal ⟨"f$lit0"⟩ [.int 1 .int]) "holds a func value (f$lit0)"))
  passed := passed && (← expectTrue "ITEM-22 (b): a value/declared-type count mismatch refuses by name (internal), never skips the check"
    (let enc := (CLI.observationOfRun ⟨tbl, #[.int .int]⟩ (.ok { values := #[.int 7 .int, .nil] })).compress
     (enc.splitOn "\"status\":\"error\"").length == 2 &&
       (enc.splitOn "the func-type check cannot be applied").length == 2))
  passed := passed && (← expectStrEq "ITEM-22 (b): positive control — a func-free result still answers ok"
    (funcObs .bool (.bool true))
    "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"kind\":\"int\",\"tag\":\"int\",\"value\":7},{\"tag\":\"bool\",\"value\":true}]}")
  -- Release-readiness item 22 (2026-10-12; [USER] Mike (item 22: fix), relayed): a func value
  -- stored into a seed CELL refuses the whole seeded observation by name, like a func result.
  passed := passed && (← expectTrue "ITEM-22: a func value in a seed cell refuses the seeded observation by name (unsupported, no func tag, decodable)"
    (let o := CLI.seededObs ⟨#[], #[.int .int]⟩
        { readout := { values := #[.int 1 .int] }, base := 4, seedFinal := #[.funcVal ⟨"add1"⟩ []] }
     let enc := o.2.compress
     o.1 == "unsupported" && (enc.splitOn "observation of seed cell 0, which holds a func value (add1)").length == 2 &&
       (enc.splitOn "\"tag\":\"func\"").length == 1 && (CLI.decodeObservation "left" enc).isOk))
  pure passed

/-- DC11 (deep-clean review 2026-10-26, semantics S3; lane `core/dc01-pointer-identity-1026`):
the pool's deadlock classification REFUSES BY NAME on a malformed parked state instead of
naming it Go's `deadlock`. The review's probe: a `.blockedSend` parked on heap address 0 of an
EMPTY store — `wakeReady?` is the named error (`chanPayload?`'s text), the Bool projection
`wakeReady` reads «not runnable» (the schedule is unchanged), and `execProgLoop` over the
single malformed thread is that refusal, never `.terminal .deadlock` (before the fix the
readiness check absorbed the load failure into `false` and the pool answered `deadlock`
while `resumeThread` on the same configuration answered `stuck`). Beside it the VALID
controls: a nil-channel send (`ch = none`, never ready — spec) and a parked send on a real
unbuffered channel with no partner are Go's deadlock, as the corpus's deadlock rows are. No
path from admitted Go source to the malformed state was shown; the pin is the boundary. -/
private def malformedParkedStateFacts : IO Bool := do
  let mut passed := true
  let ctx := GoCore.ProgramCtx.ofTables (types := #[])
  let absent : GoCore.Machine.Config :=
    .blockedSend (some (.base ⟨0⟩)) (.int 3 .int) .stop
  let emptyStore : GoCore.Store := {}
  let pool (c : GoCore.Machine.Config) (s : GoCore.Store) : Except Stop (GoCore.Store × GoCore.Choices) :=
    GoCore.Machine.execProgLoop ctx 10 ⟨#[.running c none], s, 0⟩ {} []
  passed := passed && (← expectTrue "DC11: wakeReady? on a parked send at an unbound address is the NAMED error, not «not ready»"
    (match GoCore.Machine.wakeReady? ctx emptyStore absent with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false))
  passed := passed && (← expectTrue "DC11: the Bool projection reads «not runnable» for the malformed park (the schedule is unchanged)"
    (!GoCore.Machine.wakeReady ctx emptyStore absent))
  passed := passed && (← expectTrue "DC11: the pool REFUSES the malformed parked state by name — never Go's deadlock"
    (match pool absent emptyStore with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false))
  -- The CLI's enumeration mirror (`enumPoolRun`, the membership lane; train-19 shake
  -- review F3) classifies through the same `deadlockStop`.
  let enumPool (c : GoCore.Machine.Config) (s : GoCore.Store) :=
    CLI.enumPoolRun ctx [] #[] none 10 0 ⟨#[.running c none], s, 0⟩ {} [] GoString.empty
  passed := passed && (← expectTrue "DC11 / F3: the enumeration driver's mirror REFUSES the malformed parked state by name — never Go's deadlock"
    (match enumPool absent emptyStore with
      | .error (Stop.stuck msg, _) => (msg.splitOn "unbound").length == 2
      | _ => false))
  passed := passed && (← expectTrue "DC11 / F3 control: the enumeration driver's mirror names a validly parked program Go's deadlock"
    (match enumPool (.blockedSend none (.int 3 .int) .stop) emptyStore with
      | .error (.deadlock, _) => true
      | _ => false))
  -- Valid control 1: a nil-channel send is never ready (spec) — Go's deadlock.
  passed := passed && (← expectTrue "DC11 control: a parked nil-channel send is Go's deadlock"
    (match pool (.blockedSend none (.int 3 .int) .stop) emptyStore with
      | .error .deadlock => true
      | _ => false))
  -- Valid control 2: a send parked on a REAL unbuffered channel with no partner.
  let (chLoc, s₁) := emptyStore.allocCell (.chanPayload #[] 0 false)
  passed := passed && (← expectTrue "DC11 control: a parked send on a real unbuffered channel with no partner is Go's deadlock"
    (match pool (.blockedSend (some chLoc) (.int 3 .int) .stop) s₁ with
      | .error .deadlock => true
      | _ => false))
  pure passed

/-- S26 sweep (lane `sweep/s26-core-defaults`, 2026-10-26; the defect-neighbourhood campaign,
`docs/2026-10-27_defect-neighbourhood-campaign.md` §4, `docs/defect-shapes.md` S26): the two
absorbing defaults the reading found (`docs/BUGS.md` BUG-206, BUG-207), pinned by the sweep at
their then-current behaviour (red-by-design) and FLIPPED to the named refusals by the fix lane
`core/fix-bug206-207-1027` (2026-10-27), beside the valid controls kept as written.

BUG-206 — the MAIN-EXIT WINDOW's empty menu was DC11's sibling at the terminal: with main at
`.next .stop`, every driver (`execProgLoop`, `execProgLoopOut`, `enumPoolRun`, `poolDFS`, the
choice-trace and dedup mirrors, the certificate checker) read `runnableIdxs = []` through the
Bool projection `wakeReady` — a MALFORMED parked goroutine (the DC11 probe: a send parked on an
unbound address of an empty store) read «not runnable» — and answered `ok` with main's readout;
`parkedWellFormed` ran only on the no-main-outcome arm (`deadlockOrRefusal`). Now the empty menu
at main's terminal is `exitOrRefusal` (`GoLean/GoCore/Multi.lean`, the one definition behind
every mirror): main's outcome over validly parked goroutines, else the first malformed park's
named refusal — `wakeReady?`'s own text, exactly what `deadlockOrRefusal` raises one arm away.
No path from admitted Go source; the pin is the boundary.

BUG-207 — `decodeRuneAt`'s out-of-range sentinel (`.getD 0x100`, every range check fails →
U+FFFD, width 1) is Go's rule for a truncated sequence INSIDE the string, and was the same
benign answer for an offset AT OR PAST the end: the strict ops `.runeAt` / `.runeSizeAt`
answered U+FFFD / width 1 on a malformed operand (`utf8.DecodeRuneInString` answers
`(RuneError, 0)` at the end; the lowering's `for range` guards `rnext < len` and never decodes
there). Now the two strict arms (`GoLean/GoCore/Machine.lean`, `applyStrictOp`) refuse an
offset `≥ length` by name beside the existing negative-offset refusal; `decodeRuneAt` and its
two self-guarding callers (`runesOfStringAux`, `utf8StringAux?`) are unchanged. -/
private def absorbingDefaultResidualFacts : IO Bool := do
  let mut passed := true
  let ctx := GoCore.ProgramCtx.ofTables (types := #[])
  let absent : GoCore.Machine.Config :=
    .blockedSend (some (.base ⟨0⟩)) (.int 3 .int) .stop
  let emptyStore : GoCore.Store := {}
  let mainDone : GoCore.Machine.Thread := .running (.next .stop) none
  let pool (ts : Array GoCore.Machine.Thread) : Except Stop (GoCore.Store × GoCore.Choices) :=
    GoCore.Machine.execProgLoop ctx 10 ⟨ts, emptyStore, 0⟩ {} []
  -- BUG-206, fixed: the named refusal at main's exit — `wakeReady?`'s own text, as
  -- `deadlockOrRefusal` raises it away from the exit.
  passed := passed && (← expectTrue "BUG-206 (fixed): execProgLoop REFUSES BY NAME at main's exit beside a MALFORMED parked goroutine — exitOrRefusal, the text deadlockOrRefusal names away from the exit"
    (match pool #[mainDone, .running absent none] with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false))
  passed := passed && (← expectTrue "BUG-206 (fixed): execProgLoopOut's outcome is the same named refusal"
    (match (GoCore.Machine.execProgLoopOut ctx 10 ⟨#[mainDone, .running absent none], emptyStore, 0⟩ {} [] GoString.empty).2 with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false))
  let enumPool (ts : Array GoCore.Machine.Thread) :=
    CLI.enumPoolRun ctx [] #[] none 10 0 ⟨ts, emptyStore, 0⟩ {} [] GoString.empty
  passed := passed && (← expectTrue "BUG-206 (fixed): the enumeration driver's mirror is the same named refusal"
    (match enumPool #[mainDone, .running absent none] with
      | .error (Stop.stuck msg, _) => (msg.splitOn "unbound").length == 2
      | _ => false))
  -- The one definition itself, and its well-formed answer.
  passed := passed && (← expectTrue "BUG-206: exitOrRefusal over the malformed park is wakeReady?'s own refusal; over a validly parked goroutine it is main's outcome"
    ((match GoCore.Machine.exitOrRefusal ctx emptyStore #[mainDone, .running absent none] (7 : Nat) with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false)
     && (match GoCore.Machine.exitOrRefusal ctx emptyStore #[mainDone, .running (.blockedSend none (.int 1 .int) .stop) none] (7 : Nat) with
      | .ok 7 => true
      | _ => false)))
  -- BUG-206 controls: the same malformed goroutine away from main's exit is the NAMED refusal
  -- (DC11), and a VALIDLY parked goroutine beside main's exit is Go's clean exit.
  passed := passed && (← expectTrue "BUG-206 control: with main parked (no main outcome) the same malformed goroutine is the NAMED refusal (DC11)"
    (match pool #[.running (.blockedSend none (.int 1 .int) .stop) none, .running absent none] with
      | .error (Stop.stuck msg) => (msg.splitOn "unbound").length == 2
      | _ => false))
  passed := passed && (← expectTrue "BUG-206 control: a validly parked nil-channel send beside main's exit is Go's clean exit (main returns, the goroutine is discarded)"
    (match pool #[mainDone, .running (.blockedSend none (.int 1 .int) .stop) none] with
      | .ok _ => true
      | _ => false))
  passed := passed && (← expectTrue "BUG-206 control: the enumeration driver's mirror keeps the clean exit beside a validly parked goroutine"
    (match enumPool #[mainDone, .running (.blockedSend none (.int 1 .int) .stop) none] with
      | .ok ("ok", _, _) => true
      | _ => false))
  -- BUG-207, fixed: the two strict arms refuse an offset at or past the end by name.
  let ab : GoValue := .string (GoString.fromLeanString "ab")
  passed := passed && (← expectTrue "BUG-207 (fixed): runeAt at an offset PAST the string's end is the named refusal (out of range), not U+FFFD"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeAt [ab, .int 5 .int] with
      | .error (Stop.stuck msg) => (msg.splitOn "out of range").length == 2
      | _ => false))
  passed := passed && (← expectTrue "BUG-207 (fixed): runeSizeAt AT the string's end is the named refusal (out of range), not width 1"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeSizeAt [ab, .int 2 .int] with
      | .error (Stop.stuck msg) => (msg.splitOn "out of range").length == 2
      | _ => false))
  passed := passed && (← expectTrue "BUG-207 (fixed): the empty string refuses at offset 0 (no decode position exists)"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeAt [.string GoString.empty, .int 0 .int] with
      | .error (Stop.stuck msg) => (msg.splitOn "out of range").length == 2
      | _ => false))
  -- BUG-207 controls: in range, a valid rune decodes and a TRUNCATED sequence is Go's U+FFFD, width 1;
  -- the negative-offset refusal is kept.
  passed := passed && (← expectTrue "BUG-207 control: runeAt in range decodes the rune ('b' at offset 1)"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeAt [ab, .int 1 .int] with
      | .ok (.int 98 .int32, _, _) => true
      | _ => false))
  let truncated : GoValue := .string ⟨#[0x61, 0xE2]⟩
  passed := passed && (← expectTrue "BUG-207 control: a truncated multi-byte sequence INSIDE the string is Go's U+FFFD with width 1 (the accept-range rule)"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeAt [truncated, .int 1 .int],
           GoCore.Machine.applyStrictOp ctx emptyStore id .runeSizeAt [truncated, .int 1 .int] with
      | .ok (.int 0xFFFD .int32, _, _), .ok (.int 1 .int, _, _) => true
      | _, _ => false))
  passed := passed && (← expectTrue "BUG-207 control: a negative offset keeps its own refusal"
    (match GoCore.Machine.applyStrictOp ctx emptyStore id .runeSizeAt [ab, .int (-1) .int] with
      | .error (Stop.stuck msg) => (msg.splitOn "negative rune-decode offset").length == 2
      | _ => false))
  -- The S26 inventory's three sole-caller-guarded arms (class (a*): exhaustive only by the ONE
  -- caller's prior length refusal), judged one more absorbing default each and fixed in the
  -- same lane: a length MISMATCH refuses by name (`.internal`) where the exhaustion arm
  -- truncated (`buildStructFields`) or answered «equal» (`valueEqList`, `valueEqFields`);
  -- the simultaneous-exhaustion case keeps its answer, so the guarded callers are unchanged.
  let fieldA : GoCore.FieldDef := { name := "a", typ := .int }
  passed := passed && (← expectTrue "S26 (a*): buildStructFields refuses a field/value count mismatch by name instead of truncating; the matched case builds"
    ((match GoCore.buildStructFields ctx [fieldA] [] with
      | .error (Stop.internal msg) => (msg.splitOn "count mismatch").length == 2
      | _ => false)
     && (match GoCore.buildStructFields ctx [] [.int 1 .int] with
      | .error (Stop.internal msg) => (msg.splitOn "count mismatch").length == 2
      | _ => false)
     && (match GoCore.buildStructFields ctx [fieldA] [.int 1 .int] with
      | .ok fs => fs.size == 1
      | _ => false)))
  passed := passed && (← expectTrue "S26 (a*): valueEqList refuses an element count mismatch by name instead of answering equal; equal lists compare"
    ((match GoCore.valueEqList ctx .int [.int 1 .int] [] with
      | .error (Stop.internal msg) => (msg.splitOn "count mismatch").length == 2
      | _ => false)
     && (match GoCore.valueEqList ctx .int [.int 1 .int] [.int 1 .int] with
      | .ok true => true
      | _ => false)))
  passed := passed && (← expectTrue "S26 (a*): valueEqFields refuses a field count mismatch by name instead of answering equal; aligned fields compare"
    ((match GoCore.valueEqFields ctx [fieldA] [("a", .int 1 .int)] [] with
      | .error (Stop.internal msg) => (msg.splitOn "count mismatch").length == 2
      | _ => false)
     && (match GoCore.valueEqFields ctx [fieldA] [("a", .int 1 .int)] [("a", .int 2 .int)] with
      | .ok false => true
      | _ => false)))
  pure passed

/-- BUG-134 at the train-20 audit's F1 (2026-10-26, lane `core/struct-through-conversion-1026`):
the whole-value retag for a struct value crossing a converted struct pointer lives at the
pointee READS at a static type (`derefRetag`, `receiverRetag`) and at the WRITE through an
assignment target (`Mem.storeThrough`: the strict store first, then once retagged at the cell's
declared type) — and NOWHERE in the normalizer. Hand-built on GoCore values: two struct types
`main.A` / `main.B` with identical fields (tag-compatible) and a third `main.C` with a different
field list. `Store.alloc`, a parameter, the root store and the bare normalizer receiving an
`A`-tagged value at type `B` WITHOUT a conversion REFUSE BY NAME (the audit's p10 shape, hand-built:
on the WIRE a declaration's initializer is an assignment and reaches the target store — BUG-134's
recorded residual), while the store through a target of a `B`
value into the `A` cell — the store through `(*B)(&a)` — lands under the cell's tag, the deref
read of the `A` cell at static type `B` is `B`-tagged, a value-receiver read through a pointer
is retagged at the receiver's type, and an INCOMPATIBLE tag (`C`) is refused by name on the
target route too (the retry never absorbs it). -/
private def structRetagBoundaryFacts : IO Bool := do
  let mut passed := true
  let tA : TypeId := ⟨"main.A"⟩
  let tB : TypeId := ⟨"main.B"⟩
  let tC : TypeId := ⟨"main.C"⟩
  let fieldsX : Array GoCore.FieldDef := #[{ name := "X", typ := .int .int }]
  let fieldsY : Array GoCore.FieldDef := #[{ name := "Y", typ := .int .int }]
  let ctx := GoCore.ProgramCtx.ofTables
    (types := #[(tA, .struct fieldsX), (tB, .struct fieldsX), (tC, .struct fieldsY)])
  let tyA : GoCore.Ty := .defined 0
  let tyB : GoCore.Ty := .defined 1
  let vA (n : Int) : GoValue := .struct tA #[("X", .int n .int)]
  let vB (n : Int) : GoValue := .struct tB #[("X", .int n .int)]
  let vC (n : Int) : GoValue := .struct tC #[("Y", .int n .int)]
  let s0 : GoCore.Store := {}
  let (locA, s1) := s0.allocCell (.value tyA (vA 1))
  let (locB, s2) := s1.allocCell (.value tyB (vB 2))
  let tagMismatch {α : Type} (r : Except Stop α) : Bool :=
    match r with
    | .error (Stop.stuck msg) => (msg.splitOn "struct value type mismatch").length == 2
    | _ => false
  -- The STRICT sites (no conversion anywhere): refused by name, as at the base.
  passed := passed && (← expectTrue "BUG-134/F1: a declaration at B of an A-tagged value (the audit's p10 wire) refuses by name"
    (tagMismatch (GoCore.Store.alloc ctx s2 (vA 3) tyB)))
  passed := passed && (← expectTrue "BUG-134/F1: a parameter at B bound to an A-tagged value refuses by name"
    (tagMismatch (GoCore.Machine.bindParams ctx [] s2 [⟨0, tyB⟩] [vA 3])))
  passed := passed && (← expectTrue "BUG-134/F1: the normalizer at B (map keys and values, channel elements, literals) refuses an A-tagged value by name"
    (tagMismatch (GoCore.normalizeValueForTy ctx tyB (vA 3))))
  passed := passed && (← expectTrue "BUG-134/F1: the root store (storeLoc) into the B cell of an A-tagged value refuses by name"
    (tagMismatch (GoCore.storeLoc ctx s2 locB (vA 3))))
  passed := passed && (← expectTrue "BUG-134/F1: the emitting store (Mem.store) into the B cell of an A-tagged value refuses by name"
    (tagMismatch (GoCore.Mem.store ctx s2 locB (vA 3))))
  -- The CONVERSION routes.
  passed := passed && (← expectTrue "BUG-134/F1 control: the write through a target of a B value into the A cell (the store through (*B)(&a)) lands under the cell's tag"
    (match GoCore.Machine.storeTarget ctx s2 (.chain (.addr locA) [] []) (vB 9) with
      | .ok (s', tr) =>
          tr == [.access .write (.data locA.canon)] &&
          (match GoCore.loadLoc ctx s' locA with
            | .ok (.struct t fs) => t == tA && fs == #[("X", .int 9 .int)]
            | _ => false)
      | _ => false))
  passed := passed && (← expectTrue "BUG-134/F1 control: the deref read of the A cell at static type B is B-tagged"
    (match GoCore.Machine.applyStrictOp ctx s2 id (.deref tyB) [.addr locA] with
      | .ok (.struct t fs, _, _) => t == tB && fs == #[("X", .int 1 .int)]
      | _ => false))
  let recvB : GoCore.Func := { id := ⟨"main.B.M"⟩, args := #[⟨0, tyB⟩], results := #[], body := .seqn #[] }
  passed := passed && (← expectTrue "BUG-134/F1 control: a value receiver read through a pointer (the deref adjust) is retagged at the receiver's type; the asIs adjust is untouched"
    (GoCore.receiverRetag ctx recvB .deref (vA 1) == vB 1 &&
     GoCore.receiverRetag ctx recvB .asIs (vA 1) == vA 1))
  -- The retry never absorbs an INCOMPATIBLE tag: C into the A cell through a target.
  passed := passed && (← expectTrue "BUG-134/F1: an incompatible tag (C) stored through a target into the A cell is refused by name (the strict store's own text)"
    (match GoCore.Machine.storeTarget ctx s2 (.chain (.addr locA) [] []) (vC 5) with
      | .error (Stop.stuck msg) =>
          (msg.splitOn "struct value type mismatch: expected main.A, got main.C").length == 2
      | _ => false))
  pure passed

/-- `stepLabelControls`, `seedFacts`, then `observationShapeFacts` (all always run). -/
private def stepLabelAndSeedControls : IO Bool := do
  let a ← stepLabelControls
  let b ← seedFacts
  let c ← observationShapeFacts
  let d ← structRetagBoundaryFacts
  pure (a && b && c && d)

/-- BUG-078 / F2 (2026-10-13, lane frontend/decl-budgets-1013 [AGENT]): the frontend applies
the materialization budgets PER DECLARATION and reads their numbers from
`tools/nativefrontend/budgets.tsv` (embedded; it never spells them). This is the pin that keeps
that table equal to the Lean constants it transcribes — the decoder's `arrayLenBudget` /
`arrayFootprintBudget` (the whole-wire backstop), the machine's `sliceCapBudget` and the
platform's `maxAllocBytes` (the make site's precedence). Exactly these four rows, each equal;
a missing file, a malformed row, an extra or a missing name FAILS (fail closed). Run from the
repository root, as `scripts/ci` runs this executable. -/
private def budgetsTableTests : IO Bool := do
  let path := "tools/nativefrontend/budgets.tsv"
  let expected : List (String × Nat) :=
    [("arrayLenBudget", GoLean.NativeToIR.arrayLenBudget),
     ("arrayFootprintBudget", GoLean.GoCore.Machine.arrayFootprintBudget),
     ("sliceCapBudget", GoLean.GoCore.Machine.sliceCapBudget),
     ("maxAllocBytes", GoLean.GoCore.maxAllocBytes)]
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"FAIL: BUG-078/F2 budgets table: {path} unreadable ({e}) — the frontend's numbers cannot be pinned"
    return false
  let rows := text.splitOn "\n" |>.filter (fun l => !(l.all Char.isWhitespace) && !l.startsWith "#")
  match rows with
  | [] =>
      IO.eprintln s!"FAIL: BUG-078/F2 budgets table: {path} has no header"
      return false
  | header :: body =>
      if header != "name\tvalue\tlean" then
        IO.eprintln s!"FAIL: BUG-078/F2 budgets table: header is {repr header}, want name/value/lean"
        return false
      let mut seen : List (String × Nat) := []
      for l in body do
        match l.splitOn "\t" with
        | [name, value, _] =>
            match value.toNat? with
            | some v =>
                if seen.any (·.1 == name) then
                  IO.eprintln s!"FAIL: BUG-078/F2 budgets table: duplicate row {name}"
                  return false
                seen := seen ++ [(name, v)]
            | none =>
                IO.eprintln s!"FAIL: BUG-078/F2 budgets table: row {name} value {repr value} is not a decimal"
                return false
        | _ =>
            IO.eprintln s!"FAIL: BUG-078/F2 budgets table: malformed row {repr l}"
            return false
      if seen.length != expected.length then
        IO.eprintln s!"FAIL: BUG-078/F2 budgets table: {seen.length} row(s), want exactly {expected.length} ({expected.map (·.1)})"
        return false
      for (name, want) in expected do
        match seen.find? (·.1 == name) with
        | some (_, got) =>
            if got != want then
              IO.eprintln s!"FAIL: BUG-078/F2 budgets table: {name} = {got} in {path}, but the Lean constant is {want} — move the table with the constant"
              return false
        | none =>
            IO.eprintln s!"FAIL: BUG-078/F2 budgets table: row {name} missing"
            return false
      IO.println s!"ok: BUG-078/F2: {path} equals the Lean budgets (arrayLenBudget, arrayFootprintBudget, sliceCapBudget, maxAllocBytes)"
      return true

/-- Release-readiness row 31(d) (2026-10-25, [USER] ruling relayed): the `makeSlice` arm's
RUN-TIME footprint guard — `cap × tyLeafCount(elem) > Machine.arrayFootprintBudget` refuses by
name, after gc's own `makeslice` panic and after `sliceCapBudget`, before any backing is built.
The count arrives as the subject's ARGUMENT, a run-time value the decoder's constant check
(`checkMakeFootprint`) never sees; the programs are hand-built GoCore, run on the sequential
driver (`runProgramIntsM`). Its own definition (the file's split pattern). -/
private def makeFootprintRuntimeTests : IO Bool := do
  let mut passed := true
  let row1024 : GoCore.Ty := .array 1024 (.int .uint8)
  -- `F(n int) { b := make([]elem, n) }` / `F(n int) { b := make([]elem, 1, n) }`
  let prog (types : GoCore.TypeEnv) (elem : GoCore.Ty) (capForm : Bool) : GoCore.Program := {
    funcs := #[{
      id := ⟨"F"⟩,
      args := #[{ id := vid "n", typ := .int .int }],
      results := #[],
      body := .block #[{ id := vid "b", typ := .slice elem }] #[
        if capForm
          then .makeSlice (.var (vid "b")) elem (.intLit 1 .int) (some (.var (vid "n")))
          else .makeSlice (.var (vid "b")) elem (.var (vid "n")) none] }],
    typeDefs := types }
  let run (types : GoCore.TypeEnv) (elem : GoCore.Ty) (capForm : Bool) (n : Int) : Except Stop GoCore.Readout :=
    GoCore.Machine.runProgramIntsM 1000 (prog types elem capForm) "F" #[n]
  let refusesWith (r : Except Stop GoCore.Readout) (needles : List String) (absent : List String) : Bool :=
    match r with
    | .error (.unsupported msg) => needles.all (fun s => (msg.splitOn s).length > 1) && absent.all (fun s => (msg.splitOn s).length == 1)
    | _ => false
  let panicsWith (r : Except Stop GoCore.Readout) (text : String) : Bool :=
    match r with
    | .error (.panic msg) => msg == text
    | _ => false
  let budget := GoCore.Machine.arrayFootprintBudget
  passed := passed && (← expectTrue "row 31(d): make([][1024]uint8, n) at n = 1<<15 (2^25 leaves) REFUSES by name — the count, the leaves per element, the product, the budget, the cause"
    (refusesWith (run GoCore.TypeEnv.reserved row1024 false (1 <<< 15))
      ["cap 32768", "32768 elements of 1024 scalar elements each", s!"materializes {32768 * 1024} scalar elements", "footprint budget for a run-time-length make", s!"({budget} elements, arrayFootprintBudget", "BUG-131"]
      ["sliceCapBudget"]))
  passed := passed && (← expectTrue "row 31(d): one element past the budget refuses (1<<14 + 1 rows of 1024 leaves = 2^24 + 1024)"
    (refusesWith (run GoCore.TypeEnv.reserved row1024 false ((1 <<< 14) + 1)) ["footprint budget for a run-time-length make", s!"materializes {((1 <<< 14) + 1) * 1024} scalar elements"] []))
  passed := passed && (← expectTrue "row 31(d): a RUN-TIME cap past the budget refuses even with len 1 (the backing is cap-sized)"
    (refusesWith (run GoCore.TypeEnv.reserved row1024 true (1 <<< 15)) ["len 1, cap 32768", "footprint budget for a run-time-length make"] []))
  passed := passed && (← expectTrue "row 31(d): well inside the budget the backing is built and the run ends ok (8 rows = 8192 leaves)"
    (run GoCore.TypeEnv.reserved row1024 false 8).isOk)
  passed := passed && (← expectTrue "row 31(d): a scalar element at a count the row shape refuses runs fine (make([]uint8, 1<<15): the element footprint is what the count-only bound misses)"
    (run GoCore.TypeEnv.reserved (.int .uint8) false (1 <<< 15)).isOk)
  -- PRECEDENCE, the make site's order: gc's own panic first, then the
  -- count bound, only then the footprint.
  passed := passed && (← expectTrue "row 31(d) precedence (i): make([][1024]uint8, 1<<40) — 2^50 bytes, past maxAllocBytes — is gc's own `makeslice: len out of range` panic, never pre-empted by the footprint guard"
    (panicsWith (run GoCore.TypeEnv.reserved row1024 false (1 <<< 40)) "runtime error: makeslice: len out of range"))
  passed := passed && (← expectTrue "row 31(d) precedence (i'): a negative run-time count is gc's panic too"
    (panicsWith (run GoCore.TypeEnv.reserved row1024 false (-1)) "runtime error: makeslice: len out of range"))
  passed := passed && (← expectTrue "row 31(d) precedence (ii): make([][1024]uint8, 1<<24) — a count past sliceCapBudget — keeps the COUNT bound's refusal, not the footprint's"
    (refusesWith (run GoCore.TypeEnv.reserved row1024 false (1 <<< 24)) ["sliceCapBudget", "BUG-090"] ["run-time-length"]))
  -- A DEFINED struct element: the leaves are the SUM of its fields through the
  -- type table (the decoder's `typeDefFootprint?` restated), so two [1024]uint8
  -- fields cost 2048 per element and 1<<13 + 1 elements are over.
  let sIdx : TypeIdx := GoCore.TypeEnv.reserved.size
  let types : GoCore.TypeEnv := GoCore.TypeEnv.reserved.push
    (⟨"main.S"⟩, .struct #[{ name := "a", typ := row1024 }, { name := "b", typ := row1024 }])
  passed := passed && (← expectTrue "row 31(d): a defined struct element's leaves are the sum of its fields (2 × 1024): make([]S, 1<<13 + 1) refuses naming 2048 per element"
    (refusesWith (run types (.defined sIdx) false ((1 <<< 13) + 1)) ["elements of 2048 scalar elements each", "footprint budget for a run-time-length make"] []))
  passed := passed && (← expectTrue "row 31(d): the same struct element at 4 elements runs"
    (run types (.defined sIdx) false 4).isOk)
  -- BUG-227 (2026-10-27, lane core/fix-bug227-236-1027): the nil slice-base arm's facts, folded
  -- in here so `main`'s do-block does not grow (it is at the elaborator's recursion-depth limit).
  passed := passed && (← nilSliceBaseFacts)
  pure passed

/-- raft-proofs' G23 (1) (2026-11-10, relayed by the [USER] the same day): the `.interface` arm
of the normal form is CLOSED, in lockstep with the normalizer. An interface slot holds the nil
interface or a box; every other constructor is not normal and is refused by name. A box's payload
agrees with the box's DYNAMIC type at its HEAD (`GoValue.boxesNormal`, one level since the
[USER]'s ruling of 2026-11-25): per dynamic type, a payload with the right head passes unchanged
and one with the wrong head is refused by name — never repaired; what lies BELOW the head (a
boxed struct's fields, a boxed array's elements, a box inside a payload) is not looked at. The
old C1 F3 stores (an interface cell holding an array or a struct) are out of `HeapNormal`;
`Store.alloc`, the whole-cell store and the path write refuse a bad box at the write. -/
private def g23IfaceNormalTests : IO Bool := do
  let mut passed := true
  -- A table: 0 = struct A {n int8; x any}, 1 = the runtime-error slot's stand-in (opaque),
  -- 2 = type MyInt int16, 3 = interface definition, 4 = struct Node {next any},
  -- 5 = an imported named type (opaque).
  let anyT : GoCore.Ty := .interface ⟨"any"⟩
  let types : GoCore.TypeEnv :=
    #[(⟨"main.A"⟩, .struct #[{ name := "n", typ := .int .int8 }, { name := "x", typ := anyT }]),
      (GoCore.runtimeErrorTypeId, .opaqueDecl "the runtime error sentinel"),
      (⟨"main.MyInt"⟩, .defined (.int .int16)),
      (⟨"main.I"⟩, .interfaceDef #[]),
      (⟨"main.Node"⟩, .struct #[{ name := "next", typ := anyT }]),
      (⟨"time.Duration"⟩, .opaqueDecl "an imported named type")]
  let tctx : GoLean.GoCore.ProgramCtx := GoLean.GoCore.ProgramCtx.ofTables (types := types)
  let norm (ty : GoCore.Ty) (v : GoValue) : Except Stop GoValue :=
    GoCore.normalizeValueForTy tctx ty v
  let isN (ty : GoCore.Ty) (v : GoValue) : Bool := GoCore.isNormalForTy types ty v
  let unchanged (ty : GoCore.Ty) (v : GoValue) : Bool :=
    isN ty v && (match norm ty v with | .ok w => w == v | _ => false)
  let refusedAs (ty : GoCore.Ty) (v : GoValue) (needle : String) : Bool :=
    !isN ty v && (match norm ty v with
      | .error (.stuck msg) => (msg.splitOn needle).length > 1
      | _ => false)
  let rawNeedle := "expected interface value, got"
  let boxNeedle := "a box whose payload's head does not agree with its dynamic type"
  let box (dyn : GoCore.Ty) (v : GoValue) : GoValue := .interface dyn v
  let nilSlice : GoValue := .slice { base := none, offset := 0, len := 0, cap := 0 }
  let nilMap : GoValue := .map { base := none }
  let nilChan : GoValue := .chan { base := none }
  let addr : GoValue := .addr (.base ⟨0⟩)
  let str : GoValue := .string GoString.empty
  let aVal (x : GoValue) : GoValue := .struct ⟨"main.A"⟩ #[("n", .int 3 .int8), ("x", x)]
  -- The two admitted constructors.
  passed := passed && (← expectTrue "G23 interface: the nil interface is normal and passes unchanged"
    (unchanged anyT .nil && unchanged (.interface ⟨"error"⟩) .nil))
  passed := passed && (← expectTrue "G23 interface: a box is normal and passes unchanged"
    (unchanged anyT (box .bool (.bool true)) && unchanged (.interface ⟨"error"⟩) (box .string str)))
  -- Every other constructor at an interface slot.
  passed := passed && (← expectTrue "G23 interface: every raw constructor (bool, int, float, string, addr, unit, array, struct, slice, map, chan, func, sync) is NOT normal and the normalizer refuses `expected interface value`"
    ([.bool true, .int 7 .int, .float 0 .float64, str, addr, .unit, .array #[.int 0 .int],
      .struct ⟨"main.A"⟩ #[("n", .int 0 .int8), ("x", .nil)], nilSlice, nilMap, nilChan,
      .funcVal ⟨"F"⟩ [], .syncData (GoCore.SyncKind.zero .mutex)].all fun v =>
      refusedAs anyT v rawNeedle))
  -- Per dynamic type: (dyn, a normal payload, a non-normal payload).
  let pairs : List (String × GoCore.Ty × GoValue × GoValue) :=
    [("bool", .bool, .bool true, .int 1 .int),
     ("int8", .int .int8, .int 3 .int8, .int 300 .int8),
     ("int8, kind", .int .int8, .int (-3) .int8, .int 3 .int),
     ("float64", .float .float64, .float 0 .float64, .float 0 .float32),
     ("string", .string, str, .bool true),
     ("slice", .slice .int, nilSlice, .nil),
     ("map", .map .int .int, nilMap, .nil),
     ("chan", .chan .both .int, nilChan, .nil),
     ("pointer", .pointer .int, addr, .int 0 .int),
     ("pointer, nil", .pointer (.defined 0), .nil, str),
     ("func", .funcType [] [] false, .funcVal ⟨"F"⟩ [], addr),
     ("array", .array 2 .bool, .array #[.bool true, .bool false], .array #[.bool true]),
     ("sync", .sync .mutex, .syncData (GoCore.SyncKind.zero .mutex), .nil),
     ("defined struct", .defined 0, aVal .nil, .struct ⟨"main.B"⟩ #[("n", .int 3 .int8), ("x", .nil)]),
     ("defined struct, field count", .defined 0, aVal (box .bool (.bool true)), .struct ⟨"main.A"⟩ #[("n", .int 3 .int8)]),
     ("defined alias", .defined 2, .int 5 .int16, .int 70000 .int16)]
  for (name, dyn, good, bad) in pairs do
    passed := passed && (← expectTrue s!"G23 box at dynamic type {name}: a payload with the right head passes unchanged, one with the wrong head is refused by name"
      (unchanged anyT (box dyn good) && refusedAs anyT (box dyn bad) boxNeedle))
  -- An OPAQUE dynamic type (an imported named type carried by name only): no declared
  -- structure, so the payload is admitted unchecked — the corpus boxes `time.Duration` (an
  -- int64) and `sort.IntSlice` (a slice) this way. The runtime-error payload is the same case
  -- in a table with the reserved entries, and admitted by name, as a string, in any other.
  passed := passed && (← expectTrue "G23 box at an OPAQUE dynamic type: the payload is admitted unchecked (an int64, a slice, a string under the reserved index)"
    (unchanged anyT (box (.defined 5) (.int 5 .int64))
      && unchanged anyT (box (.defined 5) nilSlice)
      && unchanged anyT (box (.defined GoCore.runtimeErrorTypeIdx) str)
      && unchanged anyT (box (.defined GoCore.runtimeErrorTypeIdx) (.int 0 .int))))
  passed := passed && (← expectTrue "G23 box at the reserved runtime-error index over a table WITHOUT the reserved entries: a string is admitted by name, anything else refused"
    (GoCore.isNormalForTy #[] anyT (box (.defined GoCore.runtimeErrorTypeIdx) str)
      && !GoCore.isNormalForTy #[] anyT (box (.defined GoCore.runtimeErrorTypeIdx) (.int 0 .int))
      && (match GoCore.normalizeValueForTy emptyCtx anyT (box (.defined GoCore.runtimeErrorTypeIdx) (.int 0 .int)) with
          | .error (.stuck msg) => (msg.splitOn boxNeedle).length > 1
          | _ => false)))
  -- Dynamic types no box carries.
  passed := passed && (← expectTrue "G23 box: an INTERFACE dynamic type is refused (Go never double-boxes), named or defined; so are an unsupported and an unknown one"
    (refusedAs anyT (box anyT (box .bool (.bool true))) boxNeedle
      && refusedAs anyT (box anyT .nil) boxNeedle
      && refusedAs anyT (box (.defined 3) .nil) boxNeedle
      && refusedAs anyT (box (.unsupported "x") (.bool true)) boxNeedle
      && refusedAs anyT (box (.defined 99) (.bool true)) boxNeedle))
  -- ONE LEVEL: what lies below a payload's head is not looked at — a bad box inside a boxed
  -- array or a boxed struct, a boxed struct's ill-typed field, a boxed array's ill-typed element.
  passed := passed && (← expectTrue "G23 one level: a box inside a boxed array / a boxed struct field is NOT checked — good or bad, the outer box passes unchanged"
    (unchanged anyT (box (.array 1 anyT) (.array #[box (.int .int8) (.int 3 .int8)]))
      && unchanged anyT (box (.array 1 anyT) (.array #[box (.int .int8) (.int 300 .int8)]))
      && unchanged anyT (box (.defined 0) (aVal (box (.defined 0) (aVal .nil))))
      && unchanged anyT (box (.defined 0) (aVal (box (.defined 0) (aVal (box .bool str)))))))
  passed := passed && (← expectTrue "G23 one level: a boxed struct's ill-typed field and a boxed array's ill-typed element are NOT checked; its tag, field count and length are"
    (unchanged anyT (box (.defined 0) (aVal (.int 1 .int)))
      && unchanged anyT (box (.array 2 .bool) (.array #[.int 1 .int, .int 2 .int]))
      && refusedAs anyT (box (.defined 0) (.struct ⟨"main.B"⟩ #[("n", .int 3 .int8), ("x", .nil)])) boxNeedle
      && refusedAs anyT (box (.array 2 .bool) (.array #[.bool true])) boxNeedle))
  -- A list linked through an interface field: only the first box's head is checked, so the
  -- list's depth and its tail do not matter — and the check costs the same at any depth.
  let node (next : GoValue) : GoValue := .struct ⟨"main.Node"⟩ #[("next", next)]
  let rec chain : Nat → GoValue → GoValue
    | 0, tail => tail
    | n + 1, tail => box (.defined 4) (node (chain n tail))
  passed := passed && (← expectTrue "G23 one level: a 40-deep list through an interface field is normal whatever its tail (a bad box 40 levels down is not looked at); a bad box in the FIRST field is refused"
    (unchanged (.defined 4) (node (chain 40 .nil))
      && unchanged (.defined 4) (node (chain 40 (box .bool (.int 1 .int))))
      && refusedAs (.defined 4) (node (box .bool (.int 1 .int))) boxNeedle))
  passed := passed && (← expectTrue "G23 one level: a 200000-deep list through an interface field answers (normal)"
    (GoCore.isNormalForTy types (.defined 4) (node (chain 200000 .nil))
      && (match norm (.defined 4) (node (chain 200000 .nil)) with | .ok _ => true | _ => false)))
  -- The boxes of a NON-interface slot's value: a struct field, an array element.
  passed := passed && (← expectTrue "G23: a struct cell with an interface field and an array of interfaces check their boxes too"
    (unchanged (.defined 0) (aVal (box .string str))
      && refusedAs (.defined 0) (aVal (box .string (.bool true))) boxNeedle
      && unchanged (.array 2 anyT) (.array #[.nil, box .bool (.bool true)])
      && refusedAs (.array 2 anyT) (.array #[.nil, box .bool .nil]) boxNeedle
      && refusedAs (.array 2 anyT) (.array #[.nil, .bool true]) rawNeedle))
  -- The machine's own payloads.
  passed := passed && (← expectTrue "G23: the machine's panic payloads (runtimeErrorValue, stringPanicValue) are normal at an interface slot, over the reserved table too"
    (unchanged anyT (GoCore.Machine.runtimeErrorValue "boom")
      && unchanged anyT (GoCore.Machine.stringPanicValue "boom")
      && GoCore.isNormalForTy GoCore.TypeEnv.reserved anyT (GoCore.Machine.runtimeErrorValue "boom")
      && GoCore.isNormalForTy #[] anyT (GoCore.Machine.runtimeErrorValue "boom")))
  -- The heap invariant.
  let wf (s : GoCore.Store) : Bool := decide (GoCore.Machine.StateWf tctx s)
  let normal (s : GoCore.Store) : Bool := decide (GoCore.HeapNormal tctx s)
  let cell (ty : GoCore.Ty) (v : GoValue) : GoCore.Store := { heap := #[.value ty v] }
  passed := passed && (← expectTrue "G23 heap: an interface cell holding an int, an array or a struct (the old C1 F3 stores) is NOT HeapNormal, so not StateWf"
    (!normal (cell anyT (.int 7 .int)) && !wf (cell anyT (.int 7 .int))
      && !normal (cell anyT (.array #[.int 0 .int, .int 1 .int]))
      && !normal (cell anyT (.struct ⟨"main.A"⟩ #[("f", .int 0 .int)]))))
  passed := passed && (← expectTrue "G23 heap: a cell holding a bad box at the top or in a field is NOT StateWf; a bad box INSIDE a payload is not looked at"
    (!wf (cell anyT (box .bool (.int 7 .int)))
      && !wf (cell (.defined 0) (aVal (box .bool (.int 7 .int))))
      && wf (cell anyT (box (.defined 0) (aVal (box .string .nil))))))
  let goodStore : GoCore.Store :=
    { heap := #[.value anyT .nil, .value anyT (box .bool (.bool true)),
                .value (.defined 0) (aVal (box (.defined 2) (.int 5 .int16))),
                .value (.interface ⟨"error"⟩) (GoCore.Machine.runtimeErrorValue "boom"),
                .value (.pointer anyT) (.addr (.base ⟨0⟩))] }
  passed := passed && (← expectTrue "G23 heap: nil interfaces, boxes with normal payloads (nested, the runtime-error payload) are HeapNormal and StateWf"
    (normal goodStore && wf goodStore))
  -- The writes refuse at the write.
  passed := passed && (← expectTrue "G23: Store.alloc at an interface type refuses a raw value and a bad box by name, and births a good box"
    ((match GoCore.Store.alloc tctx ({} : GoCore.Store) (.int 7 .int) anyT with
      | .error (.stuck msg) => (msg.splitOn rawNeedle).length > 1
      | _ => false)
      && (match GoCore.Store.alloc tctx ({} : GoCore.Store) (box .bool (.int 7 .int)) anyT with
      | .error (.stuck msg) => (msg.splitOn boxNeedle).length > 1
      | _ => false)
      && (match GoCore.Store.alloc tctx ({} : GoCore.Store) (box .bool (.bool true)) anyT with
      | .ok (_, s) => wf s
      | _ => false)))
  let fieldX : Loc := .field (.base ⟨2⟩) ⟨"main.A"⟩ "x"
  passed := passed && (← expectTrue "G23: a whole-cell store and a path write (a struct's interface field) refuse a raw value and a bad box by name; a good box lands and the store stays StateWf"
    ((match GoCore.storeLoc tctx goodStore (.base ⟨0⟩) (.bool true) with
      | .error (.stuck msg) => (msg.splitOn rawNeedle).length > 1
      | _ => false)
      && (match GoCore.storeLoc tctx goodStore (.base ⟨0⟩) (box .string (.int 1 .int)) with
      | .error (.stuck msg) => (msg.splitOn boxNeedle).length > 1
      | _ => false)
      && (match GoCore.storeLoc tctx goodStore fieldX (.int 1 .int) with
      | .error (.stuck msg) => (msg.splitOn rawNeedle).length > 1
      | _ => false)
      && (match GoCore.storeLoc tctx goodStore fieldX (box (.slice .int) .nil) with
      | .error (.stuck msg) => (msg.splitOn boxNeedle).length > 1
      | _ => false)
      && (match GoCore.storeLoc tctx goodStore fieldX (box (.slice .int) nilSlice) with
      | .ok s => wf s && (match GoCore.loadLoc tctx s fieldX with
          | .ok v => v == box (.slice .int) nilSlice
          | _ => false)
      | _ => false)))
  passed := passed && (← expectTrue "G23: a path write INTO an interface-declared cell holding an array (impossible under HeapNormal) refuses by name at the leaf"
    (match GoCore.storeLoc tctx (cell anyT (.array #[.int 0 .int, .int 1 .int]))
        (.index (.base ⟨0⟩) 0) (.int 5 .int) with
     | .error (.stuck msg) => (msg.splitOn rawNeedle).length > 1
     | _ => false))
  pure passed

/-- raft-proofs' G21 (1) (2026-10-27; the [USER]'s relay of 2026-10-26): the five former
catch-all arms of the normal form (`isNormalForTyTy` at `.bool`, `.string`, `.slice`, `.map`,
`.pointer`) are SHAPE-CHECKED, in lockstep with the normalizer. Per type: the admitted
constructors are normal and pass the normalizer unchanged; a raw `.nil` at a slice/map type is
canonicalized (not normal; normalizes to the machine's nil value, which is); every other
constructor is NOT normal and the normalizer refuses it by name. The ill-typed store the old
pin `address_bound_admits_ill_typed` asserted `StateWf` is refused by `HeapNormal` now, and
`Store.alloc` refuses the value at the cell's birth. -/
private def g21NormalFormTests : IO Bool := do
  let mut passed := true
  let norm (ty : GoCore.Ty) (v : GoValue) : Except Stop GoValue :=
    GoCore.normalizeValueForTy emptyCtx ty v
  let isN (ty : GoCore.Ty) (v : GoValue) : Bool := GoCore.isNormalForTy #[] ty v
  let unchanged (ty : GoCore.Ty) (v : GoValue) : Bool :=
    isN ty v && (match norm ty v with | .ok w => w == v | _ => false)
  let refusedAs (ty : GoCore.Ty) (v : GoValue) (needle : String) : Bool :=
    !isN ty v && (match norm ty v with
      | .error (.stuck msg) => (msg.splitOn needle).length > 1
      | _ => false)
  let canonical (ty : GoCore.Ty) (v w : GoValue) : Bool :=
    !isN ty v && (match norm ty v with | .ok w' => w' == w | _ => false) && isN ty w
  let nilSlice : GoValue := .slice { base := none, offset := 0, len := 0, cap := 0 }
  let someSlice : GoValue := .slice { base := some (.base ⟨3⟩), offset := 1, len := 2, cap := 4 }
  let nilMap : GoValue := .map { base := none }
  let someMap : GoValue := .map { base := some (.base ⟨5⟩) }
  let addr : GoValue := .addr (.base ⟨0⟩)
  let str : GoValue := .string GoString.empty
  -- The constructors no cell of the five types ever holds.
  let foreign : List GoValue :=
    [.int 7 .int, .float 0 .float64, .unit, .array #[.int 0 .int],
     .struct ⟨"main.A"⟩ #[("f", .int 0 .int)], .funcVal ⟨"F"⟩ [], .chan { base := none },
     .interface .bool (.bool true), .syncData (GoCore.SyncKind.zero .mutex)]
  -- bool
  passed := passed && (← expectTrue "G21 (1) bool: `.bool` is normal and passes unchanged"
    (unchanged .bool (.bool true) && unchanged .bool (.bool false)))
  passed := passed && (← expectTrue "G21 (1) bool: every other constructor (nil, string, addr, slice, map included) is NOT normal and the normalizer refuses `expected bool value`"
    ((foreign ++ [.nil, str, addr, nilSlice, someSlice, nilMap, someMap]).all fun v =>
      refusedAs .bool v "expected bool value, got"))
  -- string
  passed := passed && (← expectTrue "G21 (1) string: `.string` is normal and passes unchanged"
    (unchanged .string str && unchanged .string (.string (GoString.fromLeanString "héllo"))))
  passed := passed && (← expectTrue "G21 (1) string: every other constructor is NOT normal and the normalizer refuses `expected string value`"
    ((foreign ++ [.nil, .bool true, addr, nilSlice, someSlice, nilMap, someMap]).all fun v =>
      refusedAs .string v "expected string value, got"))
  -- slice
  passed := passed && (← expectTrue "G21 (1) slice: a `.slice` value (nil-based or backed) is normal and passes unchanged"
    (unchanged (.slice .int) nilSlice && unchanged (.slice (.array 3 .bool)) someSlice))
  passed := passed && (← expectTrue "G21 (1) slice: a raw `.nil` is NOT normal and normalizes to the canonical nil slice (the typed nil literal's value)"
    (canonical (.slice .int) .nil nilSlice))
  passed := passed && (← expectTrue "G21 (1) slice: every other constructor is NOT normal and the normalizer refuses `expected slice value`"
    ((foreign ++ [.bool true, str, addr, nilMap, someMap]).all fun v =>
      refusedAs (.slice .int) v "expected slice value, got"))
  -- map
  passed := passed && (← expectTrue "G21 (1) map: a `.map` value (nil-based or backed) is normal and passes unchanged"
    (unchanged (.map .int .int) nilMap && unchanged (.map .string .bool) someMap))
  passed := passed && (← expectTrue "G21 (1) map: a raw `.nil` is NOT normal and normalizes to the canonical nil map"
    (canonical (.map .int .int) .nil nilMap))
  passed := passed && (← expectTrue "G21 (1) map: every other constructor is NOT normal and the normalizer refuses `expected map value`"
    ((foreign ++ [.bool true, str, addr, nilSlice, someSlice]).all fun v =>
      refusedAs (.map .int .int) v "expected map value, got"))
  -- pointer
  passed := passed && (← expectTrue "G21 (1) pointer: `.addr` and `.nil` are normal and pass unchanged"
    (unchanged (.pointer .int) addr && unchanged (.pointer (.defined 0)) .nil))
  passed := passed && (← expectTrue "G21 (1) pointer: every other constructor is NOT normal and the normalizer refuses `expected pointer value`"
    ((foreign ++ [.bool true, str, nilSlice, someSlice, nilMap, someMap]).all fun v =>
      refusedAs (.pointer .int) v "expected pointer value, got"))
  -- The heap invariant, closed: the old pin's store is out; the zero values are in.
  let illTypedStore : GoCore.Store := { heap := #[.value .bool (.int 7)] }
  let nestedStore : GoCore.Store :=
    { heap := #[.value (.pointer (.int .uint8)) (.struct ⟨"main.A"⟩ #[("f", .addr (.base ⟨0⟩))]),
                .value (.slice .int) (.array #[.int 0 .int, .int 1 .int])] }
  let zeroStore : GoCore.Store :=
    { heap := #[.value .bool (.bool false), .value .string str, .value (.slice .int) nilSlice,
                .value (.map .int .int) nilMap, .value (.pointer .int) .nil,
                .value (.pointer .int) (.addr (.base ⟨0⟩))] }
  passed := passed && (← expectTrue "G21 (1): a `.bool` cell holding an int is NOT HeapNormal (so not StateWf); a `*uint8` cell holding a struct and a `[]int` cell holding an array are not either"
    (!(decide (GoCore.HeapNormal emptyCtx illTypedStore))
      && !(decide (GoCore.Machine.StateWf emptyCtx illTypedStore))
      && !(decide (GoCore.HeapNormal emptyCtx nestedStore))))
  passed := passed && (← expectTrue "G21 (1): a heap of the five types' zero values (and a backed pointer) is HeapNormal and StateWf"
    (decide (GoCore.HeapNormal emptyCtx zeroStore) && decide (GoCore.Machine.StateWf emptyCtx zeroStore)))
  passed := passed && (← expectTrue "G21 (1): Store.alloc at `.bool` refuses an int by name — the cell is never born"
    (match GoCore.Store.alloc emptyCtx ({} : GoCore.Store) (.int 7) .bool with
     | .error (.stuck msg) => (msg.splitOn "expected bool value, got").length > 1
     | _ => false))
  passed := passed && (← expectTrue "G21 (1): a path write INTO a `[]int`-declared cell (impossible under HeapNormal) refuses by name at the leaf"
    (match GoCore.storeLoc emptyCtx
        ({ heap := #[.value (.slice .int) (.array #[.int 0 .int, .int 1 .int])] } : GoCore.Store)
        (.index (.base ⟨0⟩) 0) (.int 5 .int) with
     | .error (.stuck msg) => (msg.splitOn "expected slice value, got").length > 1
     | _ => false))
  -- G23 (2026-11-10): the interface arm, folded in here so `main`'s do-block does not grow.
  passed := passed && (← g23IfaceNormalTests)
  pure passed

/-- The wide operators' value forms (raft-proofs' request, 2026-11-27; defined in `GoLean/GoCore/Machine.lean`, the equations in `WideValue.lean`):
on concrete stores, for each targeted operator, the machine's `applyStmtOp` at an address target
answers exactly what the value form answers followed by `storeValue` into the target — the
store, the stream, the picks and the trace each compared whole, on a non-empty stream where
the operator draws — and the value is the one expected; a store that refuses and a validate
panic agree on both sides; an operator with no target has no value form and is refused by
name; the machine's arity refusal is the value form's, one operand shorter. -/
private def wideValueTests : IO Bool := do
  let mut passed := true
  let target (ty : GoCore.Ty) (v : GoValue) : GoCore.Store := { heap := #[.value ty v] }
  let t : Loc := .base ⟨0⟩
  -- The machine's answer and the value form's answer followed by `storeValue`, compared whole:
  -- the store cell by cell, the residual stream, the pick records and the trace by `==`.
  let agreeOn (ch : GoCore.Choices) (s : GoCore.Store) (op : GoCore.Machine.StmtOp)
      (vs : List GoValue) (expect : GoValue → Bool) : Bool :=
    match GoCore.Machine.applyStmtOp emptyCtx s ch op 0 (.addr t :: vs),
          GoCore.Machine.applyStmtOpValue emptyCtx s ch op 0 vs with
    | .ok (sM, chM, psM, trM), .ok r =>
        expect r.1 &&
        (match GoCore.Machine.storeValue emptyCtx t r with
         | .ok (s', ch', ps', tr') =>
             GoCore.Machine.Store.eqb sM s' && chM == ch' && psM == ps' && trM == tr'
         | .error _ => false)
    | _, _ => false
  let agree := agreeOn []
  passed := passed && (← expectTrue "wide value: allocNew — the value is the new cell's address, and storing it gives the machine's store"
    (agree (target (.pointer .int) .nil) (.allocNew .int) [.int 5 .int]
      (fun v => match v with | .addr (.base ⟨1⟩) => true | _ => false)))
  passed := passed && (← expectTrue "wide value: makeSlice — the value is the slice header over the new backing"
    (agree (target (.slice .int) (.slice { base := none, offset := 0, len := 0, cap := 0 }))
      (.makeSlice .int false) [.int 3 .int]
      (fun v => match v with
        | .slice sv => sv.len == 3 && sv.cap == 3 && sv.offset == 0 && sv.base.isSome
        | _ => false)))
  passed := passed && (← expectTrue "wide value: makeMap and makeChan — the value is the reference to the new payload cell"
    (agree (target (.map .int .int) (.map { base := none })) (.makeMap false) []
        (fun v => match v with | .map mv => mv.base.isSome | _ => false)
      && agree (target (.chan .both .int) (.chan { base := none })) (.makeChan .int true) [.int 2 .int]
        (fun v => match v with | .chan cv => cv.base.isSome | _ => false)))
  passed := passed && (← expectTrue "wide value: randIntn on the stream [3, 1] — the value is the pick 3, the stream left at [1], the pick record the machine's"
    (agreeOn [3, 1] (target .int (.int 0 .int)) .randIntn [.int 4 .int]
        (fun v => match v with | .int 3 .int => true | _ => false)
      && (match GoCore.Machine.applyStmtOpValue emptyCtx (target .int (.int 0 .int)) [3, 1] .randIntn 0 [.int 4 .int] with
          | .ok (_, _, ch, ps, _) => ch == [1] && ps.length == 1
          | .error _ => false)))
  -- append and copy over a real backing: cell 1 is a [4]int backing, the slice sees its first two.
  let backed : GoCore.Store :=
    { heap := #[.value (.slice .int) (.slice { base := none, offset := 0, len := 0, cap := 0 }),
                .value (.array 4 .int) (.array #[.int 1 .int, .int 2 .int, .int 0 .int, .int 0 .int]),
                .value (.array 2 .int) (.array #[.int 8 .int, .int 9 .int])] }
  let sl : GoValue := .slice { base := some (.base ⟨1⟩), offset := 0, len := 2, cap := 4 }
  let src : GoValue := .slice { base := some (.base ⟨2⟩), offset := 0, len := 2, cap := 2 }
  let full : GoValue := .slice { base := some (.base ⟨2⟩), offset := 0, len := 2, cap := 2 }
  passed := passed && (← expectTrue "wide value: appendSlice in place — the value is the lengthened header, the element writes are the operator's own"
    (agree backed (.appendSlice .int) [sl, src]
      (fun v => match v with | .slice sv => sv.len == 4 && sv.cap == 4 | _ => false)))
  passed := passed && (← expectTrue "wide value: appendSlice spilling on the stream [1, 7] — the value is the header over a fresh backing, the spill pick drawn from the stream as the machine draws it"
    (agreeOn [1, 7] backed (.appendSlice .int) [full, src]
      (fun v => match v with
        | .slice sv => sv.len == 4 && sv.cap >= 4 && sv.base == some (.base ⟨3⟩)
        | _ => false)))
  let intTarget : GoCore.Store := { backed with heap := backed.heap.set! 0 (.value .int (.int 0 .int)) }
  passed := passed && (← expectTrue "wide value: copySlice — the value is the count, the destination writes are the operator's own"
    (agree intTarget .copySlice [sl, src]
      (fun v => match v with | .int 2 .int => true | _ => false)))
  -- The store left out can refuse (the target cell's declared type), and then both sides do, by
  -- the same text; a validate-phase panic is the same panic on both sides.
  passed := passed && (← expectTrue "wide value: a target cell of the wrong type refuses the final store on both sides, by the same text"
    (match GoCore.Machine.applyStmtOp emptyCtx (target .bool (.bool false)) [] (.allocNew .int) 0 [.addr t, .int 5 .int],
           GoCore.Machine.applyStmtOpValue emptyCtx (target .bool (.bool false)) [] (.allocNew .int) 0 [.int 5 .int] with
     | .error (.stuck a), .ok r =>
         (match GoCore.Machine.storeValue emptyCtx t r with
          | .error (.stuck b) => a == b
          | _ => false)
     | _, _ => false))
  passed := passed && (← expectTrue "wide value: makeSlice with a negative length panics on both sides, by the same text"
    (match GoCore.Machine.applyStmtOp emptyCtx (target (.slice .int) (.slice { base := none, offset := 0, len := 0, cap := 0 })) []
             (.makeSlice .int false) 0 [.addr t, .int (-1) .int],
           GoCore.Machine.applyStmtOpValue emptyCtx (target (.slice .int) (.slice { base := none, offset := 0, len := 0, cap := 0 })) []
             (.makeSlice .int false) 0 [.int (-1) .int] with
     | .error (Stop.panic a), .error (Stop.panic b) => a == b
     | _, _ => false))
  -- randIntn without a target shares the value form's operand list: the same draw, the pick returned.
  passed := passed && (← expectTrue "wide value: randIntn's untargeted machine form and the value form make the same draw on the same operands"
    (match GoCore.Machine.applyStmtOp emptyCtx (target .int (.int 0 .int)) [3, 1] .randIntn 0 [.int 4 .int],
           GoCore.Machine.applyStmtOpValue emptyCtx (target .int (.int 0 .int)) [3, 1] .randIntn 0 [.int 4 .int] with
     | .ok (_, chM, psM, _), .ok (v, _, ch, ps, _) =>
         chM == ch && psM == ps && (match v with | .int 3 .int => true | _ => false)
     | _, _ => false))
  -- The untargeted machine form is the value form with the value dropped, as a whole result.
  passed := passed && (← expectTrue "wide value: randIntn untargeted — the machine's result is the value form's with the value dropped"
    (match GoCore.Machine.applyStmtOp emptyCtx backed [2, 5] .randIntn 0 [.int 3 .int],
           GoCore.Machine.applyStmtOpValue emptyCtx backed [2, 5] .randIntn 0 [.int 3 .int] with
     | .ok (sM, chM, psM, trM), .ok (_, s₁, ch, ps, tr) =>
         GoCore.Machine.Store.eqb sM s₁ && chM == ch && psM == ps && trM == tr
     | _, _ => false))
  -- The one existing root a value form may write: copy's destination, append's slice; none else.
  passed := passed && (← expectTrue "wide value: wideWrittenRoot? names the destination backing for copySlice and appendSlice, and nothing for the allocating operators"
    (GoCore.Machine.wideWrittenRoot? .copySlice [sl, src] == some ⟨1⟩
      && GoCore.Machine.wideWrittenRoot? (.appendSlice .int) [sl, src] == some ⟨1⟩
      && GoCore.Machine.wideWrittenRoot? (.allocNew .int) [.int 5 .int] == none
      && GoCore.Machine.wideWrittenRoot? (.makeMap false) [] == none))
  passed := passed && (← expectTrue "wide value: copySlice leaves every root but the destination backing as it was, and the heap's size"
    (match GoCore.Machine.applyStmtOpValue emptyCtx intTarget [] .copySlice 0 [sl, src] with
     | .ok (_, s₁, _, _, _) =>
         let same (i : Nat) : Bool :=
           match s₁.heap[i]?, intTarget.heap[i]? with
           | some a, some b => GoCore.Machine.HeapCell.eqb a b
           | _, _ => false
         s₁.heap.size == intTarget.heap.size && same 0 && same 2 && !same 1
     | .error _ => false))
  -- No target, no value form; and the two forms refuse a wrong arity with the same text.
  passed := passed && (← expectTrue "wide value: an operator with no target (clearMap, print, mapDelete) is refused by name"
    ([GoCore.Machine.StmtOp.clearMap, .print true, .mapDelete .int].all fun op =>
      match GoCore.Machine.applyStmtOpValue emptyCtx backed [] op 0 [] with
      | .error (.stuck msg) => (msg.splitOn "it has no value form").length > 1
      | _ => false))
  passed := passed && (← expectTrue "wide value: a wrong arity is the machine's refusal, by the same text"
    (match GoCore.Machine.applyStmtOp emptyCtx backed [] (.allocNew .int) 0 [.addr t],
           GoCore.Machine.applyStmtOpValue emptyCtx backed [] (.allocNew .int) 0 [] with
     | .error (.stuck a), .error (.stuck b) => a == b
     | _, _ => false))
  -- WHERE each targeted operator examines its target (the single-source redefinition of
  -- 2026-11-28 keeps each arm's position: the machine runs the value forms' text with the
  -- target's check placed where the arm had it). A nil target is the nil-dereference panic, and
  -- which stop wins against another failing operand says where the check sits.
  let stopOf (op : GoCore.Machine.StmtOp) (vs : List GoValue) (ch : GoCore.Choices := []) :
      Option Stop :=
    match GoCore.Machine.applyStmtOp emptyCtx backed ch op 0 vs with
    | .error e => some e
    | .ok _ => none
  let isNilDeref (e : Option Stop) : Bool :=
    match e with
    | some (Stop.panic msg) => (msg.splitOn "nil pointer dereference").length > 1
    | _ => false
  let panicHas (e : Option Stop) (text : String) : Bool :=
    match e with
    | some (Stop.panic msg) => (msg.splitOn text).length > 1
    | _ => false
  let stuckHas (e : Option Stop) (text : String) : Bool :=
    match e with
    | some (.stuck msg) => (msg.splitOn text).length > 1
    | _ => false
  passed := passed && (← expectTrue "wide target check: a nil target alone is the nil-dereference panic for all seven operators"
    (isNilDeref (stopOf (.allocNew .int) [.nil, .int 5 .int])
      && isNilDeref (stopOf (.makeSlice .int false) [.nil, .int 3 .int])
      && isNilDeref (stopOf (.makeMap false) [.nil])
      && isNilDeref (stopOf (.makeChan .int false) [.nil])
      && isNilDeref (stopOf .copySlice [.nil, sl, src])
      && isNilDeref (stopOf (.appendSlice .int) [.nil, sl, src])
      && isNilDeref (stopOf .randIntn [.nil, .int 4 .int])))
  passed := passed && (← expectTrue "wide target check: makeSlice and makeChan validate their sizes BEFORE the target — a bad size with a nil target is the size panic"
    (panicHas (stopOf (.makeSlice .int false) [.nil, .int (-1) .int]) "makeslice: len out of range"
      && panicHas (stopOf (.makeChan .int true) [.nil, .int (-1) .int]) "makechan: size out of range"))
  -- BUG-434/435 (2026-12-11, [AGENT lane fix/bug-434-435-make-range]): gc converts a size
  -- operand to `int`, so an unsigned operand at or past 2^63 is its negative size. A ZERO-SIZE
  -- element (`[0]int` here) is the case the byte-size test cannot see.
  let zs : GoCore.Ty := .array 0 .int
  let big : GoValue := .int ((2 : Int) ^ 63) .uint64
  let umax : GoValue := .int ((2 : Int) ^ 64 - 1) .uint64
  passed := passed && (← expectTrue "BUG-435: make([][0]int, n) with n >= 2^63 is gc's `len out of range` — len alone, len huge under a small cap, and both huge"
    (panicHas (stopOf (.makeSlice zs false) [.nil, big]) "makeslice: len out of range"
      && panicHas (stopOf (.makeSlice zs true) [.nil, big, .int 5 .int]) "makeslice: len out of range"
      && panicHas (stopOf (.makeSlice zs true) [.nil, umax, umax]) "makeslice: len out of range"))
  passed := passed && (← expectTrue "BUG-435: make([][0]int, 5, n) with n >= 2^63 is gc's `cap out of range`"
    (panicHas (stopOf (.makeSlice zs true) [.nil, .int 5 .int, big]) "makeslice: cap out of range"
      && panicHas (stopOf (.makeSlice zs true) [.nil, .int 5 .int, umax]) "makeslice: cap out of range"))
  passed := passed && (← expectTrue "BUG-434: make(chan [0]int, n) with n >= 2^63 is gc's `makechan: size out of range`; 2^63 - 1 passes the size check (the nil target is what stops it)"
    (panicHas (stopOf (.makeChan zs true) [.nil, big]) "makechan: size out of range"
      && panicHas (stopOf (.makeChan zs true) [.nil, umax]) "makechan: size out of range"
      && isNilDeref (stopOf (.makeChan zs true) [.nil, .int ((2 : Int) ^ 63 - 1) .int])))
  passed := passed && (← expectTrue "wide target check: makeMap evaluates its hint and copySlice its slices BEFORE the target — a non-int hint or a non-slice operand with a nil target is the operand's refusal"
    ((match stopOf (.makeMap true) [.nil, .bool true] with | some (.stuck _) => true | _ => false)
      && (match stopOf .copySlice [.nil, .int 1 .int, src] with | some (.stuck _) => true | _ => false)))
  -- A slice over a cell that does not exist: it passes `validateSlice` and fails at the load.
  let dangling : GoValue := .slice { base := some (.base ⟨77⟩), offset := 0, len := 1, cap := 1 }
  let refusesNotNil (e : Option Stop) : Bool := e.isSome && !isNilDeref e
  passed := passed && (← expectTrue "wide target check: appendSlice examines its target AFTER reading the appended elements — with a nil target, a non-slice operand and an unreadable element run each refuse first"
    ((match stopOf (.appendSlice .int) [.nil, .int 1 .int, src] with | some (.stuck _) => true | _ => false)
      && refusesNotNil (stopOf (.appendSlice .int) [.nil, sl, dangling])))
  passed := passed && (← expectTrue "wide target check: appendSlice examines its target BEFORE the spill's validations — a spilling append at an element type with no size is the nil-dereference panic at a nil target and the size refusal at an address"
    (isNilDeref (stopOf (.appendSlice (.defined 99)) [.nil, full, src] [1, 7])
      && isNilDeref (stopOf (.appendSlice .int) [.nil, full, src] [1, 7])
      && refusesNotNil (stopOf (.appendSlice (.defined 99)) [.addr t, full, src] [1, 7])))
  passed := passed && (← expectTrue "wide target check: makeSlice's materialization budget and copySlice's source read come BEFORE the target — at a nil target an over-budget make is the budget refusal and an unreadable source is the read's refusal"
    ((match stopOf (.makeSlice .int false) [.nil, .int (Int.ofNat (GoCore.Machine.sliceCapBudget + 1)) .int] with
      | some (.unsupported _) => true | _ => false)
      && refusesNotNil (stopOf .copySlice [.nil, sl, dangling])))
  passed := passed && (← expectTrue "wide target check: a target that is neither nil nor an address is stuck `expected address value` for all seven operators, and randIntn on two ints reads the first as its target"
    ([stopOf (.allocNew .int) [.int 1 .int, .int 5 .int],
      stopOf (.makeSlice .int false) [.int 1 .int, .int 3 .int],
      stopOf (.makeMap false) [.int 1 .int],
      stopOf (.makeChan .int false) [.int 1 .int],
      stopOf .copySlice [.int 1 .int, sl, src],
      stopOf (.appendSlice .int) [.int 1 .int, sl, src],
      stopOf .randIntn [.int 1 .int, .int 4 .int]].all fun e => stuckHas e "expected address value"))
  -- Absolute pins (the comparisons above set the machine against the value form, and since
  -- 2026-11-28 both run one text): the stores, stream and picks themselves.
  passed := passed && (← expectTrue "wide absolute: allocNew at an address target leaves the target holding the new cell's address and the new cell holding the value; no draw"
    (match GoCore.Machine.applyStmtOp emptyCtx (target (.pointer .int) .nil) [5] (.allocNew .int) 0 [.addr t, .int 5 .int] with
     | .ok (s', ch, ps, _) =>
         ch == [5] && ps.isEmpty && s'.heap.size == 2
           && (match s'.heap[0]?, s'.heap[1]? with
               | some c0, some c1 =>
                   GoCore.Machine.HeapCell.eqb c0 (.value (.pointer .int) (.addr (.base ⟨1⟩)))
                     && GoCore.Machine.HeapCell.eqb c1 (.value .int (.int 5 .int))
               | _, _ => false)
     | .error _ => false))
  passed := passed && (← expectTrue "wide absolute: appendSlice in place writes the elements into the backing and the lengthened header into the target, with no draw; spilling on [1, 7] makes one appendSpill draw and leaves [7]"
    ((match GoCore.Machine.applyStmtOp emptyCtx backed [1, 7] (.appendSlice .int) 0 [.addr t, sl, src] with
      | .ok (s', ch, ps, tr) =>
          ch == [1, 7] && ps.isEmpty && !tr.isEmpty && s'.heap.size == 3
            && (match s'.heap[0]?, s'.heap[1]? with
                | some c0, some c1 =>
                    GoCore.Machine.HeapCell.eqb c0 (.value (.slice .int) (.slice { base := some (.base ⟨1⟩), offset := 0, len := 4, cap := 4 }))
                      && GoCore.Machine.HeapCell.eqb c1 (.value (.array 4 .int) (.array #[.int 1 .int, .int 2 .int, .int 8 .int, .int 9 .int]))
                | _, _ => false)
      | .error _ => false)
      && (match GoCore.Machine.applyStmtOp emptyCtx backed [1, 7] (.appendSlice .int) 0 [.addr t, full, src] with
          | .ok (s', ch, ps, _) =>
              ch == [7] && s'.heap.size == 4
                && (match ps with | [p] => p.site == .appendSpill && p.pick == 1 | _ => false)
          | .error _ => false)))
  passed := passed && (← expectTrue "wide target check: randIntn examines its target FIRST — a nil target with a forged bound ≤ 0 is the nil-dereference panic, an address target with that bound is the forged-wire refusal"
    (isNilDeref (stopOf .randIntn [.nil, .int 0 .int])
      && stuckHas (stopOf .randIntn [.addr t, .int 0 .int]) "forged wire"))
  passed := passed && (← expectTrue "wide target check: a malformed operand list is the arity refusal, with no look at the target — for an empty list and for a nil target with a wrong count"
    (stuckHas (stopOf (.allocNew .int) []) "malformed allocNew operands"
      && stuckHas (stopOf (.allocNew .int) [.nil]) "malformed allocNew operands"
      && stuckHas (stopOf (.makeMap false) []) "malformed makeMap operands"
      && stuckHas (stopOf (.makeMap false) [.nil, .int 1 .int]) "malformed makeMap operands"
      && stuckHas (stopOf (.appendSlice .int) []) "malformed appendSlice operands"
      && stuckHas (stopOf (.appendSlice .int) [.nil, sl]) "malformed appendSlice operands"
      && stuckHas (stopOf .randIntn []) "malformed rand-intn operands"
      && stuckHas (stopOf .randIntn [.nil]) "malformed rand-intn operands"
      && stuckHas (stopOf .randIntn [.nil, .bool true]) "malformed rand-intn operands"))
  pure passed

/-- The dead cell (raft-proofs' rung-2 request, 2026-11-24; `GoLean/GoCore/DeadCell.lean`): a
marked cell keeps its address and refuses every reader and writer as `stuck` (never a panic,
never a value), a cell rooted elsewhere is untouched, the allocator's next address is
unchanged, a machine step that reads a dead variable cell is stuck while its neighbour reads
on, and the stores the allocator and a step build are `NoDead` (decided) where a marked one is
not. -/
private def deadCellTests : IO Bool := do
  let mut passed := true
  let stuckWith {α : Type} (x : Except Stop α) (text : String) : Bool :=
    match x with
    | .error (.stuck msg) => (msg.splitOn text).length > 1
    | _ => false
  let s0 : GoCore.Store :=
    { heap := #[.value .int (.int 7 .int), .value (.array 2 .int) (.array #[.int 1 .int, .int 2 .int]),
                .mapPayload #[] 0, .chanPayload #[] 1 false] }
  let a1 : Addr := ⟨1⟩
  let s1 := s0.markDead a1
  passed := passed && (← expectTrue "dead cell: markDead keeps the heap size and the next address"
    (s1.heap.size == s0.heap.size && s1.nextAddr == s0.nextAddr))
  passed := passed && (← expectTrue "dead cell: isDead decides it — the marked cell only"
    (s1.heap.toList.map (·.isDead) == [false, true, false, false]))
  passed := passed && (← expectTrue "dead cell: a root load is stuck, by name"
    (stuckWith (GoCore.loadLoc emptyCtx s1 (.base a1)) "value load from a dead cell"))
  passed := passed && (← expectTrue "dead cell: a load under a path is stuck, by name"
    (stuckWith (GoCore.loadLoc emptyCtx s1 (.index (.base a1) 0)) "value load from a dead cell"))
  passed := passed && (← expectTrue "dead cell: a root store is stuck, by name"
    (stuckWith (GoCore.storeLoc emptyCtx s1 (.base a1) (.int 3 .int)) "value store into a dead cell"))
  passed := passed && (← expectTrue "dead cell: a store under a path is stuck"
    (stuckWith (GoCore.storeLoc emptyCtx s1 (.index (.base a1) 0) (.int 3 .int)) "dead cell"))
  passed := passed && (← expectTrue "dead cell: the map and channel payload readers and writers are stuck"
    (let d := (s0.markDead ⟨2⟩).markDead ⟨3⟩
     stuckWith (GoCore.mapPayload? d (.base ⟨2⟩)) "got a dead cell"
       && stuckWith (GoCore.chanPayload? d (.base ⟨3⟩)) "got a dead cell"
       && stuckWith (GoCore.storeMapPayload d (.base ⟨2⟩) #[] 0) "got a dead cell"
       && stuckWith (GoCore.storeChanPayload d (.base ⟨3⟩) #[] 1 false) "got a dead cell"))
  passed := passed && (← expectTrue "dead cell: a cell rooted elsewhere loads and stores as before"
    ((match GoCore.loadLoc emptyCtx s1 (.base ⟨0⟩) with
      | .ok (.int 7 .int) => true
      | _ => false)
     && (match GoCore.storeLoc emptyCtx s1 (.base ⟨0⟩) (.int 9 .int),
            GoCore.storeLoc emptyCtx s0 (.base ⟨0⟩) (.int 9 .int) with
         | .ok t1, .ok t0 => GoCore.Machine.Store.eqb t1 (t0.markDead a1)
         | _, _ => false)))
  passed := passed && (← expectTrue "dead cell: the next allocation takes the address past the dead cell, as without it"
    (match GoCore.Store.alloc emptyCtx s1 (.int 0 .int) .int, GoCore.Store.alloc emptyCtx s0 (.int 0 .int) .int with
     | .ok (l1, t1), .ok (l0, _) => l1 == l0 && t1.heap.size == s0.heap.size + 1
     | _, _ => false))
  passed := passed && (← expectTrue "dead cell: marking out of range changes nothing"
    (GoCore.Machine.Store.eqb (s0.markDead ⟨9⟩) s0))
  passed := passed && (← expectTrue "dead cell: equality sees it — a marked store is not the unmarked one, and is itself"
    (!GoCore.Machine.Store.eqb s1 s0 && GoCore.Machine.Store.eqb s1 s1))
  passed := passed && (← expectTrue "dead cell: NoDead is decided — true of the unmarked store and of what the allocator builds on it, false of the marked one"
    (decide s0.NoDead && !decide s1.NoDead
      && (match GoCore.Store.alloc emptyCtx s0 (.int 0 .int) .int with
          | .ok (_, t) => decide t.NoDead
          | .error _ => false)))
  passed := passed && (← expectTrue "dead cell: a machine step reading a variable bound to a dead cell is stuck, by name"
    (stuckWith (GoCore.Machine.stepFn emptyCtx (s0.markDead ⟨0⟩)
      (.evalE (.var (vid "x")) [[(vid "x", .base ⟨0⟩)]] .stop) []) "value load from a dead cell"))
  passed := passed && (← expectTrue "dead cell: the same step at a neighbouring live variable answers its value, and leaves the store as it was"
    (match GoCore.Machine.stepFn emptyCtx s1 (.evalE (.var (vid "x")) [[(vid "x", .base ⟨0⟩)]] .stop) [] with
     | .ok (.retV (.int 7 .int) _, t, _, _) => GoCore.Machine.Store.eqb t s1
     | _ => false))
  passed := passed && (← expectTrue "dead cell: cellLeafTy has no type for a dead root, and the store through it is stuck"
    ((GoCore.cellLeafTy emptyCtx s1 (.base a1)).isNone
      && stuckWith (GoCore.Mem.storeThrough emptyCtx s1 (.base a1) (.int 1 .int)) "dead cell"))
  pure passed

/-- raft-proofs' G22 (2026-10-27; the [USER]'s relay of 2026-10-26): a map payload's entry
stamps are DISTINCT and BELOW its counter — `HeapCell.normal`'s `.mapPayload` arm is
`mapPayloadWf`, so `HeapNormal` and `StateWf` state it for every map cell. Hand-built: a
repeated stamp is refused, a stamp at or past the counter is refused, the shape every run
builds (gaps included — a deleted stamp is never reused) is admitted. Through the machine: the
payload `makeMap` births (`allocCell (.mapPayload #[] 0)`) edited by `mapAssignValue` (insert,
replace), `mapDelete` (present and absent key) and `clearMap` is `StateWf` after every edit,
with exactly the stamps and the counter the clause describes. -/
private def g22MapStampTests : IO Bool := do
  let mut passed := true
  let wf (s : GoCore.Store) : Bool := decide (GoCore.Machine.StateWf emptyCtx s)
  let normal (s : GoCore.Store) : Bool := decide (GoCore.HeapNormal emptyCtx s)
  let e (id : Nat) (k : Int) (v : Bool) : Nat × GoValue × GoValue := (id, .int k, .bool v)
  let payload (es : Array (Nat × GoValue × GoValue)) (n : Nat) : GoCore.Store :=
    { heap := #[.mapPayload es n] }
  passed := passed && (← expectTrue "G22: a hand-built payload with a REPEATED stamp is not HeapNormal, so not StateWf"
    (!normal (payload #[e 0 1 true, e 0 2 false] 2) && !wf (payload #[e 0 1 true, e 0 2 false] 2)))
  passed := passed && (← expectTrue "G22: a hand-built payload with a stamp AT the counter is not StateWf; one PAST it is not either"
    (!wf (payload #[e 0 1 true, e 2 2 false] 2) && !wf (payload #[e 5 1 true] 3)))
  passed := passed && (← expectTrue "G22: distinct stamps below the counter are StateWf — with a gap, empty at 0, empty at a kept counter"
    (wf (payload #[e 0 1 true, e 3 2 false] 4) && wf (payload #[] 0) && wf (payload #[] 7)))
  passed := passed && (← expectTrue "G22: mapPayloadWf is the clause, and mapStamps reads the stamps in entry order"
    (GoCore.mapPayloadWf #[e 0 1 true, e 3 2 false] 4
      && !GoCore.mapPayloadWf #[e 0 1 true, e 0 2 false] 2
      && !GoCore.mapPayloadWf #[e 2 1 true] 2
      && GoCore.mapStamps #[e 4 1 true, e 1 2 false] == [4, 1]))
  -- Through the machine: the cell `makeMap` births, edited by the three payload writers.
  let (base, s0) := ({} : GoCore.Store).allocCell (.mapPayload #[] 0)
  let mapV : GoValue := .map { base := some base }
  let stampsAt (s : GoCore.Store) : Option (List Nat × Nat) :=
    match GoCore.mapPayload? s base with
    | .ok (es, n) => some (GoCore.mapStamps es, n)
    | .error _ => none
  let assign (s : GoCore.Store) (k : Int) (v : Bool) : Option GoCore.Store :=
    match GoCore.Machine.mapAssignValue emptyCtx s .int .bool mapV (.int k) (.bool v) with
    | .ok (s', _) => some s'
    | .error _ => none
  let delete (s : GoCore.Store) (k : Int) : Option GoCore.Store :=
    match GoCore.Machine.applyStmtOpCore emptyCtx s (.mapDelete .int) [mapV, .int k] with
    | .ok (s', _) => some s'
    | .error _ => none
  let clear (s : GoCore.Store) : Option GoCore.Store :=
    match GoCore.Machine.applyStmtOpCore emptyCtx s .clearMap [mapV] with
    | .ok (s', _) => some s'
    | .error _ => none
  -- Every edit must answer: a refusal fails the pin, it never skips it.
  let check (name : String) (s? : Option GoCore.Store) (stamps : List Nat) (counter : Nat) :
      IO Bool :=
    match s? with
    | none => expectTrue s!"G22 machine: {name} answered" false
    | some s => expectTrue s!"G22 machine: after {name} the stamps are {stamps} with counter {counter}, and the store is StateWf"
        (stampsAt s == some (stamps, counter) && wf s)
  passed := passed && (← expectTrue "G22 machine: the born payload is StateWf — no stamps, counter 0"
    (wf s0 && stampsAt s0 == some ([], 0)))
  let s1? := assign s0 1 true
  passed := passed && (← check "the first insert" s1? [0] 1)
  let s3? := (s1?.bind (assign · 2 true)).bind (assign · 3 false)
  passed := passed && (← check "three inserts" s3? [0, 1, 2] 3)
  let s4? := s3?.bind (assign · 2 false)
  passed := passed && (← check "a replace at a present key (the entry keeps its stamp)" s4? [0, 1, 2] 3)
  let s5? := s4?.bind (delete · 2)
  passed := passed && (← check "a delete (the stamp leaves, the counter stays)" s5? [0, 2] 3)
  let s6? := s5?.bind (assign · 2 true)
  passed := passed && (← check "re-inserting the deleted key (a FRESH stamp, never the old one)" s6? [0, 2, 3] 4)
  let s7? := s6?.bind (delete · 9)
  passed := passed && (← check "an absent-key delete (the payload rewritten unchanged)" s7? [0, 2, 3] 4)
  let s8? := s7?.bind clear
  passed := passed && (← check "clear (empty, the counter kept)" s8? [] 4)
  let s9? := s8?.bind (assign · 1 true)
  passed := passed && (← check "an insert after clear (stamped from the kept counter)" s9? [4] 5)
  pure passed

/-- raft-proofs' G21 (2) (2026-10-27): the append SPILL and the string conversions are
guarded by `arrayFootprintBudget` on their REALIZED capacity — the make site's guard at the
two doors BUG-131's scope sentence named. The append pins use `[1<<20]uint8` rows (2^20
leaves each) so that a cap of 17 rows or more is over the 2^24-leaf budget. -/
private def g21SpillBudgetTests : IO Bool := do
  let mut passed := true
  let budget := GoCore.Machine.arrayFootprintBudget
  let refusesWith (r : Except Stop GoCore.Readout) (needles : List String) (absent : List String) : Bool :=
    match r with
    | .error (.unsupported msg) =>
        needles.all (fun s => (msg.splitOn s).length > 1) && absent.all (fun s => (msg.splitOn s).length == 1)
    | _ => false
  let answers (r : Except Stop GoCore.Readout) (v : Int) : Bool :=
    match r with
    | .ok ro => ro.values == #[.int v]
    | _ => false
  -- `F() int { s := make([]elem, oldCap, oldCap); e := make([]elem, extra); s = append(s, e...); return cap(s) }`
  let appendProg (elem : GoCore.Ty) (oldCap extra : Int) : GoCore.Program := {
    funcs := #[{
      id := ⟨"F"⟩,
      args := #[],
      results := #[coreParam "z"],
      body := .block
        #[{ id := vid "s", typ := .slice elem }, { id := vid "e", typ := .slice elem }]
        #[
          .makeSlice (.var (vid "s")) elem (.intLit oldCap) (some (.intLit oldCap)),
          .makeSlice (.var (vid "e")) elem (.intLit extra) none,
          .appendSlice (.var (vid "s")) elem (.var (vid "s")) (.var (vid "e")),
          .assign (.var (vid "z")) (.capacity (.var (vid "s")))
        ] }],
    typeDefs := GoCore.TypeEnv.reserved }
  let run (elem : GoCore.Ty) (oldCap extra : Int) (tape : List Nat := []) : Except Stop GoCore.Readout :=
    GoCore.Machine.runProgramIntsM 100000 (appendProg elem oldCap extra) "F" #[] tape
  let row : GoCore.Ty := .array (1 <<< 20) (.int .uint8)
  -- The default tape: gc's realized capacity. 8 rows + 8 rows = 16 rows: cap 16 (doubling),
  -- 16 × 2^20 = 2^24 = the budget exactly — admitted (strict `>`). 8 + 9 = 17 rows: cap 17,
  -- over the budget — REFUSED by name after the consult, before the backing is built.
  passed := passed && (← expectTrue "G21 (2) append: a spill whose realized capacity is exactly the budget (16 rows × 2^20 leaves) is admitted; cap 16"
    (answers (run row 8 8) 16))
  passed := passed && (← expectTrue "G21 (2) append: a spill whose realized capacity is one row past the budget (17 × 2^20 leaves) REFUSES by name — the cap, the length, the leaves per element, the product, the budget, the constant, BUG-131"
    (refusesWith (run row 8 9)
      ["append([]T", "a grown slice backing of 17 elements (len 17)", s!"of {1 <<< 20} scalar elements each",
       s!"materializes {17 * (1 <<< 20)} scalar elements", "footprint budget for an append spill",
       s!"({budget} elements, arrayFootprintBudget", "BUG-131"]
      ["run-time-length make", "sliceCapBudget"]))
  -- The REALIZED capacity is what is charged, not the length: at cap 1 + 1 the default pick
  -- realizes cap 2 (2^21 leaves, admitted); the envelope is [2, 32], and the pick that realizes
  -- cap 32 (2^25 leaves) refuses — the same append, the same length, a different pick.
  passed := passed && (← expectTrue "G21 (2) append: the same append answers at the default pick (cap 2) …"
    (answers (run row 1 1) 2))
  passed := passed && (← expectTrue "G21 (2) append: … and refuses at the envelope pick that realizes cap 32 — the realized capacity is what is built and charged"
    (refusesWith (run row 1 1 [30])
      ["a grown slice backing of 32 elements (len 2)", s!"materializes {32 * (1 <<< 20)} scalar elements",
       "footprint budget for an append spill"] []))
  -- The element footprint: a scalar element at the refused row count is far inside the budget.
  passed := passed && (← expectTrue "G21 (2) append: `[]uint8` at 8 + 9 answers (gc's size class rounds the 17-byte request to cap 24): the element footprint is what the count misses"
    (answers (run (.int .uint8) 8 9) 24))
  -- PRECEDENCE: gc's own `growslice: len out of range` panic comes first — a crafted header
  -- whose new length's byte size is past `maxAllocBytes` (the operands handed to the plan
  -- directly: no gc-buildable program has such a slice, R16's note).
  let store : GoCore.Store :=
    { heap := #[.value (.slice row) (.slice { base := none, offset := 0, len := 0, cap := 0 }),
                .value (.array 1 row) (.array #[.array #[]])] }
  let huge : GoValue := .slice { base := some (.base ⟨1⟩), offset := 0, len := 1 <<< 38, cap := 1 <<< 38 }
  let one : GoValue := .slice { base := some (.base ⟨1⟩), offset := 0, len := 1, cap := 1 }
  passed := passed && (← expectTrue "G21 (2) precedence: a spill whose new length's byte size is past maxAllocBytes is gc's own `growslice: len out of range` panic, never the footprint refusal"
    (match GoCore.Machine.applyStmtOp.plan emptyCtx store [] (.appendSlice row) 1 [.addr (.base ⟨0⟩), huge, one] with
     | .error (.panic msg) => msg == "runtime error: growslice: len out of range"
     | _ => false))
  -- The conversions: the count is read before anything is built; the realized capacity is
  -- charged. One past the budget refuses; at the budget the backing is built.
  let convProg (kind : GoCore.ConvKind) (n : Nat) : GoCore.Program :=
    let s : GoString := { bytes := Array.replicate n 97 }
    { funcs := #[{
        id := ⟨"F"⟩,
        args := #[],
        results := #[coreParam "z"],
        body := .block
          #[{ id := vid "b", typ := .slice kind.elemTy }]
          #[
            .assign (.var (vid "b"))
              (match kind with
               | .bytes => .bytesFromString (.stringLit s)
               | .runes => .runesFromString (.stringLit s)),
            .assign (.var (vid "z")) (.capacity (.var (vid "b")))
          ] }],
      typeDefs := GoCore.TypeEnv.reserved }
  let runConv (kind : GoCore.ConvKind) (n : Nat) : Except Stop GoCore.Readout :=
    GoCore.Machine.runProgramIntsM 100000 (convProg kind n) "F" #[]
  passed := passed && (← expectTrue "G21 (2) conversion: `[]byte(s)` of a string one byte past the budget REFUSES by name — the cap, the length, the budget, the constant, BUG-131"
    (refusesWith (runConv .bytes (budget + 1))
      ["[]byte(s)", s!"a conversion backing of {budget + 1} elements (len {budget + 1})",
       "footprint budget for a string conversion", s!"({budget} elements, arrayFootprintBudget", "BUG-131"]
      ["append spill", "run-time-length make"]))
  passed := passed && (← expectTrue "G21 (2) conversion: `[]rune(s)` of the same string REFUSES by name"
    (refusesWith (runConv .runes (budget + 1)) ["[]rune(s)", "footprint budget for a string conversion"] []))
  passed := passed && (← expectTrue "G21 (2) conversion: `[]byte(s)` of a 1<<16-byte string answers its realized capacity (page-rounded: 65536)"
    (answers (runConv .bytes (1 <<< 16)) (1 <<< 16)))
  pure passed

/-- BUG-078 residuals (3) and (2b), the decoder's budgets (2026-10-12; its own definition so
`main`'s LCNF compile stays inside the heartbeat budget — the file's existing split pattern). -/
private def bug078BudgetTests : IO Bool := do
  let mut passed := true
  let intLit (v : String) : String := "{\"expr\":\"int\",\"value\":\"" ++ v ++ "\",\"type\":{\"kind\":\"int\",\"int\":\"int\"}}"
  let decodeMsg (wire : String) : Except String Unit :=
    match Lean.Json.parse wire with
    | .error e => .error s!"json parse failed: {e}"
    | .ok j => (GoLean.NativeToIR.decodeProgram j).map (fun _ => ())
  -- BUG-078 residual (3) (2026-10-12): the NESTED bound — the type's
  -- footprint through nesting, defined entries and struct fields against
  -- `arrayFootprintBudget` (1<<24). Every dimension here is inside
  -- `arrayLenBudget`; only the product is over.
  let u8 : String := "{\"kind\":\"int\",\"int\":\"uint8\"}"
  let arrTy (len : Nat) (elem : String) : String :=
    "{\"kind\":\"array\",\"len\":" ++ toString len ++ ",\"elem\":" ++ elem ++ "}"
  let nestedWire (types : String) (globalTy : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[" ++ types ++ "],\"methods\":[],\"methodSets\":[],\"promotions\":[]," ++
    "\"globals\":[{\"name\":\"main.big\",\"type\":" ++ globalTy ++ "}]}"
  let refusesNested (w : String) (needles : List String) : Bool :=
    match decodeMsg w with
    | .error msg => needles.all (fun n => (msg.splitOn n).length > 1)
    | .ok _ => false
  passed := passed && (← expectTrue "BUG-078 (3): decode admits a nested array type AT the footprint budget (4096 x 4096 = 1<<24)"
    (decodeMsg (nestedWire "" (arrTy 4096 (arrTy 4096 u8)))).isOk)
  passed := passed && (← expectTrue "BUG-078 (3): decode REFUSES a nested array type one row past the footprint budget (4096 x 4097), naming the shape, the product, the budget and BUG-078"
    (refusesNested (nestedWire "" (arrTy 4096 (arrTy 4097 u8)))
      ["nested materialization budget", "BUG-078", "[4096][4097]uint8", toString (4096 * 4097), toString GoLean.NativeToIR.arrayFootprintBudget]))
  passed := passed && (← expectTrue "BUG-078 (3): the residual's own shape [1024][1024][128]byte (2^27) refuses by name"
    (refusesNested (nestedWire "" (arrTy 1024 (arrTy 1024 (arrTy 128 u8))))
      ["nested materialization budget", "[1024][1024][128]uint8", toString (1024 * 1024 * 128)]))
  -- Through the TABLE: `type Row [4096]uint8` then `[4097]Row` — the
  -- array arm resolves the defined element's footprint from its slot.
  let rowDef : String :=
    "{\"name\":\"main.Row\",\"display\":\"main.Row\",\"pkg\":\"main\",\"def\":{\"kind\":\"defined\",\"target\":" ++ arrTy 4096 u8 ++ "}}"
  let rowRef : String := "{\"kind\":\"named\",\"name\":\"main.Row\"}"
  passed := passed && (← expectTrue "BUG-078 (3): [4096]Row over `type Row [4096]uint8` (exactly 1<<24) decodes"
    (decodeMsg (nestedWire rowDef (arrTy 4096 rowRef))).isOk)
  passed := passed && (← expectTrue "BUG-078 (3): [4097]Row over `type Row [4096]uint8` refuses by name, the defined element resolved through its table slot"
    (refusesNested (nestedWire rowDef (arrTy 4097 rowRef))
      ["nested materialization budget", "[4097]defined#2", toString (4097 * 4096)]))
  -- A STRUCT whose fields SUM past the budget with no single array over
  -- it refuses at its TypeDef, by the entry's key.
  let sumStruct (n2 : Nat) : String :=
    "{\"name\":\"main.S\",\"display\":\"main.S\",\"pkg\":\"main\",\"def\":{\"kind\":\"struct\",\"fields\":[" ++
    "{\"name\":\"a\",\"type\":" ++ arrTy 4096 (arrTy 2048 u8) ++ ",\"embedded\":false}," ++
    "{\"name\":\"b\",\"type\":" ++ arrTy 4096 (arrTy n2 u8) ++ ",\"embedded\":false}]}}"
  passed := passed && (← expectTrue "BUG-078 (3): a struct of two [4096][2048]uint8 fields (sum exactly 1<<24) decodes"
    (decodeMsg (nestedWire (sumStruct 2048) u8)).isOk)
  passed := passed && (← expectTrue "BUG-078 (3): a struct whose fields sum one row past the budget refuses at its TypeDef, naming the type"
    (refusesNested (nestedWire (sumStruct 2049) u8)
      ["type main.S (program.types[0])", "nested materialization budget", toString (4096 * 2048 + 4096 * 2049), "BUG-078"]))
  -- BUG-078 residual (2b), the decoder's half (fix round 2026-10-12,
  -- MEDIUM-1): a `make` whose CONSTANT len or cap times the element
  -- footprint is past the budget refuses at the statement arm; the
  -- wire is the frontend's own `make-slice` shape (a declare target).
  let makeWire (elem : String) (len : String) (cap : Option String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]," ++
    "\"funcs\":[{\"name\":\"mk\",\"params\":[],\"variadic\":false,\"locals\":[],\"results\":[]," ++
    "\"body\":{\"stmt\":\"block\",\"body\":[{\"stmt\":\"make-slice\",\"elem\":" ++ elem ++ ",\"len\":" ++ intLit len ++
    (match cap with | some c => ",\"cap\":" ++ intLit c | none => "") ++
    ",\"target\":{\"id\":\"$c0\",\"target\":\"declare\",\"type\":{\"kind\":\"slice\",\"elem\":" ++ elem ++ "}}}]}}]}"
  let row1024 := arrTy 1024 u8
  passed := passed && (← expectTrue "BUG-078 (2b): make([][1024]uint8, 1<<14) — exactly 1<<24 leaves — decodes"
    (decodeMsg (makeWire row1024 (toString (1 <<< 14)) none)).isOk)
  passed := passed && (← expectTrue "BUG-078 (2b): make([][1024]uint8, 1<<19) refuses by name — the count, the per-element footprint, the product, the budget, BUG-078"
    (refusesNested (makeWire row1024 (toString (1 <<< 19)) none)
      ["make([][1024]uint8, 524288)", "524288 × 1024", toString (524288 * 1024), "footprint budget for a constant-length make", toString GoLean.NativeToIR.arrayFootprintBudget, "BUG-078"]))
  passed := passed && (← expectTrue "BUG-078 (2b): a constant CAP past the budget refuses even with a small len (the backing is cap-sized)"
    (refusesNested (makeWire row1024 "1" (some (toString (1 <<< 15))))
      ["make([][1024]uint8, 32768)", "footprint budget for a constant-length make"]))
  passed := passed && (← expectTrue "BUG-078 (2b): a scalar element type at the same count is far inside the budget (the element footprint is what the count-only sliceCapBudget misses)"
    (decodeMsg (makeWire u8 (toString (1 <<< 19)) none)).isOk)
  -- PRECEDENCE (the lane's first --diff catch, builtins/make-maxalloc):
  -- the bound sits BEHIND gc's own makeslice panic and the machine's
  -- count refusal — both stay the machine's, so the wire decodes.
  passed := passed && (← expectTrue "BUG-078 (2b): make([]uint8, 1<<48+1) — gc's own `len out of range` panic at run time — DECODES (never pre-empted by the decoder's bound)"
    (decodeMsg (makeWire u8 (toString ((1 <<< 48) + 1)) none)).isOk)
  passed := passed && (← expectTrue "BUG-078 (2b): make([][1024]uint8, 1<<24) — a count past sliceCapBudget — DECODES (the machine's own named refusal, not the decoder's)"
    (decodeMsg (makeWire row1024 (toString (1 <<< 24)) none)).isOk)
  -- The MIXED form (the confirmation pass's MEDIUM): a constant len
  -- beside a RUN-TIME cap — `make([][1024]byte, 1<<19, n)` with `n` a
  -- parameter — drives nothing: a smaller run-time cap is gc's own
  -- «cap out of range» panic before any backing. The frontend's own
  -- wire shape (a `param` local read by `ident`).
  let mixedWire : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]," ++
    "\"funcs\":[{\"name\":\"mk\",\"params\":[{\"id\":\"n\",\"local\":0,\"type\":{\"kind\":\"int\",\"int\":\"int\"}}],\"variadic\":false," ++
    "\"locals\":[{\"kind\":\"param\",\"name\":\"n\",\"pos\":\"main.go:3:12\"}],\"results\":[]," ++
    "\"body\":{\"stmt\":\"block\",\"body\":[{\"stmt\":\"make-slice\",\"elem\":" ++ row1024 ++ ",\"len\":" ++ intLit (toString (1 <<< 19)) ++
    ",\"cap\":{\"expr\":\"ident\",\"local\":0,\"name\":\"n\",\"type\":{\"kind\":\"int\",\"int\":\"int\"}}" ++
    ",\"target\":{\"id\":\"$c0\",\"target\":\"declare\",\"type\":{\"kind\":\"slice\",\"elem\":" ++ row1024 ++ "}}}]}}]}"
  passed := passed && (← expectTrue "BUG-078 (2b): make([][1024]uint8, 1<<19, n) with a RUN-TIME cap DECODES — the constant len is no bound (a smaller cap is gc's `cap out of range` panic first)"
    (decodeMsg mixedWire).isOk)
  pure passed

/-- The pool enumerator's pins and, with them, BUG-433's (channel traffic before the first `go`
statement), out of `main` to keep its compilation within the heartbeat budget (the first six
moved here unchanged when BUG-433's were added, 2026-12-11). -/
private def poolEnumeratorPins : IO Bool := do
  let mut passed := true
  -- Slice 4: the POOL engine's pins (stepwise explorer + consumption
  -- accountant), per pool consumption-site class.
  passed := passed && (← expectEnumMembers "GoCore pool enumerator: fork/join rendezvous is confluent (singleton over all schedules)"
    (enumerate poolProgram "poolSpawnMain_F" (some ["ok"])) 1)
  passed := passed && (← expectPoolDriverAgreement "GoCore pool enumerator agrees with the pool driver (fork/join; L1 + pairing)"
    poolProgram "poolSpawnMain_F" (some ["ok"]) [[], [1], [1, 1, 1], [9, 8, 7, 6]])
  passed := passed && (← expectEnumMembers "GoCore pool enumerator: waiter-extended select-with-default set is {7, 99} (the S2 audit envelope)"
    (enumerate prioProgram "prioSelectDefaultRecvMain_F" (some ["ok"])) 2)
  passed := passed && (← expectPoolDriverAgreement "GoCore pool enumerator agrees with the pool driver (waiter-extended select-with-default; L1 + L4)"
    prioProgram "prioSelectDefaultRecvMain_F" (some ["ok"]) [[], [1], [1, 1], [9, 8, 7, 6]])
  passed := passed && (← expectEnumMembers "GoCore pool enumerator: every enumerated path of write/write refuses (lane d, full strength)"
    (enumerate raceProgram "raceWriteWriteMain_F" (some ["race"])) 1)
  passed := passed && (← expectEnumMembers "GoCore pool enumerator: exit-no-sync has BOTH leaves (value + race — why the class is eval-pinned, not a corpus race case)"
    (enumerate raceProgram "raceExitNoSyncMain_F" none) 2)
  -- BUG-433: channel traffic before the first `go` statement (the programs' section says what
  -- each shape pins). Before the fix the first and third held a `race` member and the second a
  -- third member, `ok 1` — the child's write read by main with no refusal.
  passed := passed && (← expectEnumMembers "BUG-433: a send on a capacity-2 channel before the first go keeps the race-free program at ONE answer on every schedule (no false race)"
    (enumerate bug433Program "bug433FreeMain_F" (some ["ok"])) 1)
  passed := passed && (← expectEnumMembers "BUG-433: the racy twin's set is {race, ok 0} — no member reads the child's write unflagged (no missed race)"
    (enumerate bug433Program "bug433RacyMain_F" none) 2)
  passed := passed && (← expectEnumMembers "BUG-433: the same send made by $pkginit, which runs with no detector state — ONE answer on every schedule"
    (enumerate bug433InitProgram "bug433InitMain_F" (some ["ok"])) 1)
  -- The seeding itself: only a buffer of capacity ≥ 2 holding 0 < n < capacity elements is
  -- seeded, with the send counter at n; every other cell leaves the state untouched.
  passed := passed && (← expectTrue "BUG-433 seedChans: capacity 3 holding 2 is seeded at sendCount 2 over three empty slot clocks, keyed by the cell's address; empty, full, capacity-1, unbuffered and non-channel cells are not"
    (let s : GoCore.Store := { heap := #[
        .value .int (.int 0),
        .chanPayload #[.int 7, .int 8] 3 false,
        .chanPayload #[] 2 false,
        .chanPayload #[.int 1, .int 2] 2 false,
        .chanPayload #[.int 1] 1 false,
        .chanPayload #[] 0 true] }
     let r := (({} : GoCore.Machine.RaceState).seedChans s)
     r == { chans := [(.base ⟨1⟩, { slots := #[#[], #[], #[]], sendCount := 2 })] }))
  pure passed

/-- `native-json-run`'s choice report pins (F1 of the 2026-10-13 fail-closed pass), out of `main`
to keep its compilation within the heartbeat budget. -/
private def choiceReportPins : IO Bool := do
  let mut passed := true
  -- `native-json-run`'s choice report (F1 of the 2026-10-13 fail-closed pass): the tracer's pass
  -- on the production run. A consulted site is named with its count and bound; no consultation
  -- says nothing (an ok run, an init panic); a stream is named; a result the accounting does not
  -- reproduce, or a setup verdict it does not share, REFUSES by name — never an unmarked answer.
  passed := passed && (← expectChoiceLine "choice report (full): the append spill is named (count 1, bound 32), canonical member"
    (choiceReport enumCapPanicProgram "enum_cap_panic_F" []) ["consulted 1 choice site(s)", "appendSpill=1 (bound 32)", "the canonical member"])
  passed := passed && (← expectChoiceLine "choice report (full): a given stream is named"
    (choiceReport enumFirstKeyProgram "enum_first_key_F" [1]) ["mapIter=", "the stream [1] selects"])
  passed := passed && (← expectChoiceLine "choice report (full): the $pkginit phase's pick counts"
    (choiceReport enumInitPickProgram "enum_init_read_F" []) ["mapIter="])
  passed := passed && (← expectNoChoiceLine "choice report (full): a $pkginit panic consulting nothing says nothing"
    (choiceReport enumInitPanicProgram "enum_init_read_F" []))
  passed := passed && (← expectNoChoiceLine "choice report (full): a pick-free ok run says nothing"
    (choiceReport { funcs := #[coreEnumInitReadFunction], globals := #[{ name := "g", typ := .int }] } "enum_init_read_F" []))
  passed := passed && (← expectNoChoiceLine "choice report (full): a setup refusal shared with the driver says nothing"
    (choiceReport enumCapPanicProgram "no_such_F" []))
  passed := passed && (← expectChoiceRefusal "choice report (full): a result the accounting does not reproduce refuses"
    (choiceReport enumCapPanicProgram "enum_cap_panic_F" [] (some (.ok { values := #[.int 999], output := GoString.empty })))
    "engine/enumerator observation mismatch")
  passed := passed && (← expectChoiceRefusal "choice report (full): a setup verdict the driver does not share refuses"
    (choiceReport enumCapPanicProgram "no_such_F" [] (some (.ok { values := #[], output := GoString.empty })))
    "the accounting setup refused")
  -- The DEFAULT report (zero replay): the padding equation over the driver, and the count against
  -- the tracer's `wide`, per consumption-site class (append spill, map range, the $pkginit pick,
  -- the pool's scheduler sites) and on given tapes (incl. one the run outlives).
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver (append spill incl. the panic member)"
    enumCapPanicProgram "enum_cap_panic_F" [[], [1], [3], [7], [12, 9]])
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver (map range)"
    enumFirstKeyProgram "enum_first_key_F" [[], [1], [2], [5, 3, 1]])
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver ($pkginit pick)"
    enumInitPickProgram "enum_init_read_F" [[], [1], [2]])
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver ($pkginit panic)"
    enumInitPanicProgram "enum_init_read_F" [[], [3]])
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver (pool fork/join)"
    poolProgram "poolSpawnMain_F" [[], [1], [1, 1, 1], [9, 8, 7, 6]])
  passed := passed && (← expectPaddedEqual "choice count: padded run = driver (pool deadlock)"
    poolProgram "poolDeadlockMain_F" [[], [1]])
  passed := passed && (← expectCountIsWide "choice count = the tracer's wide (append spill)"
    enumCapPanicProgram "enum_cap_panic_F" [[], [1], [12, 9]])
  passed := passed && (← expectCountIsWide "choice count = the tracer's wide (map range)"
    enumFirstKeyProgram "enum_first_key_F" [[], [1], [5, 3, 1]])
  passed := passed && (← expectCountIsWide "choice count = the tracer's wide ($pkginit pick)"
    enumInitPickProgram "enum_init_read_F" [[], [2]])
  passed := passed && (← expectCountIsWide "choice count = the tracer's wide (pool scheduler sites)"
    poolProgram "poolSpawnMain_F" [[], [1], [9, 8, 7, 6]])
  -- The default line's forms (`choiceCountLine`).
  passed := passed && (← expectTrue "choice count line: zero consultations say nothing"
    (CLI.choiceCountLine [] "ok" (some { given := 0, consulted := 0, exact := true })).isNone)
  passed := passed && (← expectTrue "choice count line: a count, one member, the certified set and the sites"
    ((CLI.choiceCountLine [] "ok" (some { given := 0, consulted := 3, exact := true })).any fun l =>
      contains l "consulted 3 choice site(s); the observation is one member of a set — see coverage-observations (the certified set) and choice-trace (the sites)"))
  passed := passed && (← expectTrue "choice count line: a given stream, exhausted at #3"
    ((CLI.choiceCountLine [4, 5] "ok" (some { given := 2, consulted := 5, exact := true })).any fun l =>
      contains l "the member the stream [4,5] selects" && contains l "(stream exhausted at consultation #3; the rest drew the canonical 0)"))
  passed := passed && (← expectTrue "choice count line: beyond the pad says «at least»"
    ((CLI.choiceCountLine [] "ok" (some { given := 0, consulted := CLI.choicePadLength, exact := false })).any fun l =>
      contains l s!"consulted at least {CLI.choicePadLength} choice site(s)"))
  passed := passed && (← expectTrue "choice count line: an uncertified status drops the certified-set pointer"
    ((CLI.choiceCountLine [] "unsupported" (some { given := 0, consulted := 1, exact := true })).any fun l =>
      contains l "no enumerator certificate for status unsupported" && !contains l "certified set"))
  passed := passed && (← expectTrue "choice count line: a Stop ending says the count is unavailable (fuel-out: no certificate)"
    ((CLI.choiceCountLine [] "fuel-out" none).any fun l =>
      contains l "choice consultations not counted" && contains l "no enumerator certificate for status fuel-out"))
  -- The outcome (`choiceReportOutcome`): off / count / full, and the full pass's refusals with a
  -- FORGED reporter — exit 1, the observation withheld, the refusal named.
  passed := passed && (← expectTrue "choice outcome: --no-choice-report prints the observation only"
    (CLI.choiceReportOutcome .off (fun _ => .error "unused") (outcomeInput []) (some { given := 0, consulted := 2, exact := true }) "ok" okObs
      == (okObs.compress, none, 0)))
  passed := passed && (← expectTrue "choice outcome: the default prints the count line, exit unchanged"
    (match CLI.choiceReportOutcome .count (fun _ => .error "unused") (outcomeInput []) (some { given := 0, consulted := 2, exact := true }) "ok" okObs with
     | (o, some l, 0) => o == okObs.compress && contains l "consulted 2 choice site(s)"
     | _ => false))
  passed := passed && (← expectTrue "choice outcome: a refusing full reporter → status error, exit 1, observation withheld"
    (match CLI.choiceReportOutcome .full (fun _ => .error "forged disagreement") (outcomeInput []) (some { given := 0, consulted := 1, exact := true }) "ok" okObs with
     | (o, none, 1) => contains o "consumption accounting disagrees with the driver" && contains o "forged disagreement" && contains o "\"status\":\"error\""
     | _ => false))
  passed := passed && (← expectTrue "choice outcome: a full reporter whose count differs from the padded count → refused"
    (match CLI.choiceReportOutcome .full (fun _ => .ok { wide := 5, line := some "x" }) (outcomeInput []) (some { given := 0, consulted := 1, exact := true }) "ok" okObs with
     | (o, none, 1) => contains o "the padded-tape count is 1, the tracer counted 5"
     | _ => false))
  passed := passed && (← expectTrue "choice outcome: an agreeing full reporter prints its line"
    (CLI.choiceReportOutcome .full (fun _ => .ok { wide := 1, line := some "site line" }) (outcomeInput []) (some { given := 0, consulted := 1, exact := true }) "ok" okObs
      == (okObs.compress, some "site line", 0)))
  return passed

-- `main` is one `do` block of several hundred `expect*` steps, whose elaboration nests
-- deeper than the default `maxRecDepth` (512) and needs the raised limit (the stripped file
-- fails here and nowhere else; measured 2026-10-26, lane core/dc12-warnings-1026).
set_option maxRecDepth 4096 in

def main : IO UInt32 := do
  let mut passed := true
  passed := passed && (← expectFloatVectors "FloatBits hardware-oracle vectors")
  passed := passed && (← expectIntResult "GoCore float arithmetic/compare/neg (IEEE, no div panic)"
    (GoCore.Machine.runFunctionM 100000 coreFloatArithFunction #[]) 1111)
  passed := passed && (← expectIntResult "GoCore float conversions (round-once paths)"
    (GoCore.Machine.runFunctionM 100000 coreFloatConvertFunction #[]) 111)
  passed := passed && (← expectErrorStatus "GoCore float→int out-of-range refuses (fail closed)"
    (GoCore.Machine.runFunctionM 100000 coreFloatToIntRefusalFunction #[]) "unsupported")
  passed := passed && (← expectIntResult "GoCore NaN map keys are distinct entries"
    (GoCore.Machine.runFunctionM 100000 coreFloatNaNMapFunction #[]) 2)
  passed := passed && (← expectIntResult "GoCore add function" (GoCore.Machine.runFunctionM 100000 coreAddFunction #[.int 2, .int 3]) 5)
  passed := passed && (← expectBoolResult "GoCore pointer identity" (GoCore.Machine.runFunctionM 100000 corePointerIdentityFunction #[]) false)
  passed := passed && (← expectIntResult "GoCore struct field update" (GoCore.Machine.runFunctionWithTypesM 100000 coreCellTypes coreStructFunction #[]) 17)
  passed := passed && (← expectIntResult "GoCore shared-heap function call"
    (GoCore.Machine.runFunctionWithContextM 100000 coreCellTypes #[coreSetCellFunction, coreCallFunction] coreCallFunction #[]) 9)
  -- BUG-085 guard (fail-closed heap store; grumpy-professor review §2 U5 /
  -- §3 A2): a store to a `.base` address with NO heap cell must REFUSE,
  -- never materialize a phantom untyped cell. No corpus row can reach this
  -- arm (allocation goes through `Store.alloc`, which creates the cell
  -- before any store; `StateWf` bounds every address), so the guard lives
  -- here at the Lean level. Positive control first: the same store to an
  -- ALLOCATED cell succeeds, so the refusal below is not "refuses everything".
  passed := passed && (← expectTrue "GoCore storeLoc to an ALLOCATED .base cell succeeds (positive control for the BUG-085 guard)"
    (match GoCore.Store.alloc (GoCore.ProgramCtx.ofTables (types := #[])) ({} : GoCore.Store) (.int 0) .int with
     | .error _ => false
     | .ok (loc, s) =>
     match GoCore.storeLoc (GoCore.ProgramCtx.ofTables (types := #[])) s loc (.int 7) with
     | .ok s' =>
         match GoCore.loadLoc (GoCore.ProgramCtx.ofTables (types := #[])) s' loc with
         | .ok (.int 7 _) => true
         | _ => false
     | .error _ => false))
  passed := passed && (← expectTrue "GoCore storeLoc to an UNALLOCATED .base address REFUSES `.internal` (BUG-085: no phantom cell, fail closed)"
    (match GoCore.storeLoc (GoCore.ProgramCtx.ofTables (types := #[])) ({} : GoCore.Store) (.base ⟨0⟩) (.int 7) with
     | .error (.internal _) => true
     | _ => false))
  passed := passed && (← expectIntResult "GoCore scalar operators" (GoCore.Machine.runFunctionM 100000 coreScalarFunction #[.int 10, .int 3]) 7)
  passed := passed && (← expectIntResult "GoCore int8 wrap" (GoCore.Machine.runFunctionM 100000 coreInt8WrapFunction #[]) (-128))
  passed := passed && (← expectIntResult "GoCore byte conversion wrap" (GoCore.Machine.runFunctionM 100000 coreByteConversionFunction #[]) 44)
  passed := passed && (← expectErrorStatus "GoCore unsupported non-integer conversion" (GoCore.Machine.runFunctionM 100000 coreUnsupportedConversionFunction #[]) "unsupported")
  -- BUG-103: malformed machine operands cannot be generated by go/types.
  -- Check the normalizing array arm's boundary directly, alongside the
  -- corpus's real-Go copy/alias cases. Normalization is not static typing.
  passed := passed && (← expectTrue "GoCore array conversion normalizes narrow integer elements"
    (match GoCore.convertValueToTy emptyCtx (.array 2 (.int .uint8))
        (.array #[.int 300, .int (-1)]) with
     | .ok (.array #[.int 44 .uint8, .int 255 .uint8]) => true
     | _ => false))
  passed := passed && (← expectTrue "GoCore array conversion refuses wrong length"
    (match GoCore.convertValueToTy emptyCtx (.array 2 .int) (.array #[.int 7]) with
     | .error (.stuck "array value length mismatch: expected 2, got 1") => true
     | _ => false))
  passed := passed && (← expectTrue "GoCore array conversion refuses malformed nested element"
    (match GoCore.convertValueToTy emptyCtx (.array 1 (.array 2 .int))
        (.array #[.array #[.int 7]]) with
     | .error (.stuck "array value length mismatch: expected 2, got 1") => true
     | _ => false))
  passed := passed && (← expectTrue "GoCore array conversion refuses mismatched float element kind"
    (match GoCore.convertValueToTy emptyCtx (.array 1 (.float .float32))
        (.array #[.float 0 .float64]) with
     | .error (.stuck "expected float32 value, got float64") => true
     | _ => false))
  passed := passed && (← expectIntResult "GoCore shifts" (GoCore.Machine.runFunctionM 100000 coreShiftFunction #[]) (-2))
  passed := passed && (← expectErrorStatus "GoCore negative shift panic" (GoCore.Machine.runFunctionM 100000 coreNegativeShiftFunction #[]) "panic")
  passed := passed && (← expectValues "GoCore bitwise operators"
    (GoCore.Machine.runFunctionM 100000 coreBitwiseFunction #[])
    #[.int 5 .uint8, .int 15 .uint8, .int 10 .uint8, .int 10 .uint8, .int 255 .uint8, .int (-1) .int8])
  passed := passed && (← expectIntResult "GoCore array indexing" (GoCore.Machine.runFunctionM 100000 coreArrayFunction #[]) 11)
  passed := passed && (← expectIntResult "GoCore array len cap" (GoCore.Machine.runFunctionM 100000 coreArrayLenCapFunction #[]) 6)
  passed := passed && (← expectIntResult "GoCore array default value" (GoCore.Machine.runFunctionM 100000 coreArrayDefaultFunction #[]) 0)
  passed := passed && (← expectIntResult "GoCore pointer-to-array indexing" (GoCore.Machine.runFunctionM 100000 corePointerArrayFunction #[]) 14)
  passed := passed && (← expectIntResult "GoCore nil slice len cap" (GoCore.Machine.runFunctionM 100000 coreNilSliceLenCapFunction #[]) 0)
  passed := passed && (← expectIntResult "GoCore array slice alias" (GoCore.Machine.runFunctionM 100000 coreArraySliceAliasFunction #[]) 229)
  passed := passed && (← expectIntResult "GoCore slice reslice" (GoCore.Machine.runFunctionM 100000 coreSliceResliceFunction #[]) 213)
  passed := passed && (← expectIntResult "GoCore slice extend to capacity" (GoCore.Machine.runFunctionM 100000 coreSliceExtendToCapacityFunction #[]) 3444)
  passed := passed && (← expectIntResult "GoCore full slice" (GoCore.Machine.runFunctionM 100000 coreFullSliceFunction #[]) 5)
  passed := passed && (← expectIntResult "GoCore make slice" (GoCore.Machine.runFunctionM 100000 coreMakeSliceFunction #[]) 537)
  passed := passed && (← expectIntResult "GoCore map basic" (GoCore.Machine.runFunctionM 100000 coreMapBasicFunction #[]) 1070)
  passed := passed && (← expectIntResult "GoCore channel make/send/recv/close (FIFO, comma-ok, close-does-not-drain)"
    (GoCore.Machine.runFunctionM 100000 coreChanBasicFunction #[]) 2278)
  passed := passed && (← expectErrorStatus "GoCore blocked channel op classifies deadlock"
    (GoCore.Machine.runFunctionM 100000 coreChanDeadlockFunction #[]) "deadlock")
  passed := passed && (← expectErrorStatus "GoCore close of nil channel panics"
    (GoCore.Machine.runFunctionM 100000 coreChanCloseNilFunction #[]) "panic")
  passed := passed && (← expectIntResult "GoCore select exactly-one-ready receive (nil never ready)"
    (GoCore.Machine.runFunctionM 100000 coreChanSelectFunction #[]) 15)
  passed := passed && (← expectIntResult "GoCore select default fallthrough (none ready)"
    (GoCore.Machine.runFunctionM 100000 coreChanSelectDefaultFunction #[]) 444)
  passed := passed && (← expectIntResult "GoCore pool spawn + rendezvous pairing"
    (GoCore.Machine.runProgramPoolM 100000 poolProgram "poolSpawnMain_F" #[]) 42)
  passed := passed && (← expectErrorStatus "GoCore pool multi-goroutine deadlock (all asleep)"
    (GoCore.Machine.runProgramPoolM 100000 poolProgram "poolDeadlockMain_F" #[]) "deadlock")
  passed := passed && (← expectIntResult "GoCore pool main-exit kills parked goroutine (D6)"
    (GoCore.Machine.runProgramPoolM 100000 poolProgram "poolMainExit_F" #[]) 7)
  passed := passed && (← expectIntResult "GoCore pool close wakes parked receiver (drained zero)"
    (GoCore.Machine.runProgramPoolM 100000 poolProgram "poolCloseWakeMain_F" #[]) 55)
  passed := passed && (← expectErrorStatus "GoCore pool nil spawn callee is gc's runtime fatal (triage L10; the fatal class, not a refusal)"
    (GoCore.Machine.runProgramPoolM 100000 poolProgram "poolNilSpawn_F" #[]) "fatal")
  -- Stage D re-derivation (B2): the [2]*n family's picks now resolve
  -- against the backEdge-widened site sequence and no longer realize a
  -- deferral schedule; the [1]*n family does (slot 1 = the first
  -- non-current runnable at the postOp/backEdge menus): min fuel
  -- measured 59/74/90 at n=8/16/32 — still monotone in the stream, so
  -- the family's POINT (no uniform fuel bound over streams) survives
  -- the widening with new witnesses.
  passed := passed && (← expectIntResult "GoCore poller family: shorter stream completes at fuel 74 (min 74 at [1]*16; stage-D re-derivation — the deferral family is [1]*n under the widened sites)"
    (GoCore.Machine.runProgramPoolM 74 pollerProgram "pollerMain_F" #[]
      (List.replicate 16 1)) 42)
  passed := passed && (← expectErrorStatus "GoCore poller family: longer stream exhausts the same fuel (min 90 at [1]*32 — min fuel grows with the stream; no uniform bound)"
    (GoCore.Machine.runProgramPoolM 74 pollerProgram "pollerMain_F" #[]
      (List.replicate 32 1)) "fuel-out")
  passed := passed && (← expectIntResult "GoCore pool waiter priority: buffered send hands off to the parked receiver (len 0; gc chansend recvq-first)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "prioSendHandoffMain_F" #[] [1, 1]) 100)
  passed := passed && (← expectIntResult "GoCore pool waiter priority: receive refills from the parked sender (len preserved; gc recv same-slot)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "prioRecvRefillMain_F" #[] [1, 1]) 5191)
  passed := passed && (← expectIntResult "GoCore pool waiter-extended select: default loses to a parked sender"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "prioSelectDefaultRecvMain_F" #[] [1, 1]) 7)
  passed := passed && (← expectIntResult "GoCore pool waiter-extended select: default loses to a parked receiver (send clause)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "prioSelectDefaultSendMain_F" #[] [1, 1]) 13)
  passed := passed && (← expectIntResult "GoCore pool select default IS taken with no parked partner (envelope's other member, stream [])"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "prioSelectDefaultRecvMain_F" #[] []) 99)
  passed := passed && (← expectErrorStatus "GoCore pool arriving select: send clause on a CLOSED channel panics past a parked receiver (gc closed-before-dequeue)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "closedSelSendMain_F" #[] [1, 1]) "panic")
  -- BUG-045/BUG-046: the arriving-select-past-parked-sender guard is
  -- the chan-object race for BOTH waiter kinds (the corpus racy cases
  -- recv-parked-sender and send-close-race certify every-path
  -- refusal); the poll-read path is exercised green by the
  -- pairing-ordered twin below.
  passed := passed && (← expectErrorStatus "GoCore pool arriving select recv on CLOSED past a parked plain sender is the chan-object race (BUG-045)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "closedSelRecvMain_F" #[] [1, 1]) "race")
  passed := passed && (← expectErrorStatus "GoCore pool arriving select recv on CLOSED past a parked SELECT-send waiter is ALSO the chan-object race (BUG-046: selectgo's poll read)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "closedSelRecvSelWaiterMain_F" #[] [1, 1]) "race")
  passed := passed && (← expectIntResult "GoCore pool select-send poll read is HB-ordered by the op-x-select pairing: receive from the parked select-send, then close, race-free (BUG-046 green twin)"
    (GoCore.Machine.runProgramPoolM 100000 prioProgram "selSendPairedCloseMain_F" #[] [1, 1]) 7)
  -- Sync primitives (spec-parity slice 2; CORRECTED at the audit fix
  -- round 2026-08-10 — the original comment claimed the shape was
  -- "intrinsically TSan-racy" so the race "always precedes" the
  -- misuse panic, refuted by the verifier's two-waiter counterexample;
  -- the panic arm itself is retired with the reuse-window fix). The
  -- Add-from-0-beside-a-parked-waiter shape refuses as the WG-SEMA
  -- race exactly when the adder's read (waitgroup.go:111-116) is
  -- HB-uncovered against the parked waiter's first-waiter WRITE
  -- (waitgroup.go:185-190) — here it is (no edge exists), matching
  -- `go run -race` on the same shape. Stream [1,1,0]: worker picked
  -- at the fork's completion AND at its wgWait apply (parking it),
  -- main takes the final Add.
  passed := passed && (← expectErrorStatus "GoCore sync: Add-from-0 beside a parked waiter is the wg-sema race (misuse pair; the panic is the sub-detector member)"
    (GoCore.Machine.runProgramPoolM 100000 syncEvalProgram "syncWgMisuseMain_F" #[] [1, 1, 0]) "race")
  passed := passed && (← expectIntResult "GoCore sync: parked Lock wakes on Unlock and acquires (park -> wake -> acquire, worker-first stream)"
    (GoCore.Machine.runProgramPoolM 100000 syncEvalProgram "syncMuWakeMain_F" #[] [1, 0]) 5)
  -- The reuse window (audit fix round 2026-08-10): gc's zeroing Add
  -- RESETS the wait count before releasing the semaphores
  -- (waitgroup.go:135), so an Add issued in the wake window sees w == 0
  -- and gc's ADD side is silent; THIS shape is gc-clean end-to-end
  -- (the channel handoff resumes W1 before the Adds and HB-covers the
  -- first-waiter sema write; W2's exclusion is probed-empirical — see
  -- the program docstring; the general window's WAITER-side reuse
  -- panic is the recorded §8 narrowing). Stream [1,1,1,1] parks both
  -- waiters before main's zeroing Done and realizes exactly that
  -- window. NON-VACUITY (checkable): at the pre-fix machine — tip
  -- 8b8fa09f plus only this program+pin, before the Machine.lean
  -- waiter-reset landed in 537fa219 — `lake exe gocore-eval-tests`
  -- FAILED this pin with exactly `Stop.panic "sync: WaitGroup
  -- misuse: Add called concurrently with Wait"` (the Add-side arm
  -- since removed).
  passed := passed && (← expectIntResult "GoCore sync: Add in the reuse window is CLEAN (gc resets the wait count in the zeroing Add; two-waiter shape, both parked)"
    (GoCore.Machine.runProgramPoolM 100000 syncEvalProgram "syncWgReuseMain_F" #[] [1, 1, 1, 1]) 1)
  -- U5 (RE-ENCODED at delta-review round 2 — the first pin published
  -- before the spawns and was VACUOUS: the spawn edge ordered the pair
  -- under any release rule, and its "-race red (verified by the
  -- audit)" claim was refuted by probe, 60/60 green). This shape (see
  -- syncXUnlockMainFunction's docstring) is the delta-review
  -- verifiers' discriminator: `go run -race` RED on it (3/3, exit 66;
  -- .tmp/verify/u5disc + .tmp/verify-f2/true2.go, go1.26.5), and the
  -- machine realizes the same interleaving on the EMPTY stream
  -- (default picks: main runs publish/unlock/re-lock, parks at the
  -- recv; W1's owner-free unlock; W2's acquire + read). Sensitivity
  -- verified by MUTATION BUILD at this fix round (tree copy with
  -- syncRelease's merge replaced by TSan's overwrite `semA := vt`):
  -- this pin flips to raceDetected there — the exact discrimination
  -- the first version lacked.
  passed := passed && (← expectIntResult "GoCore sync: owner-free cross-goroutine unlock keeps the publish HB-ordered under the merge release (U5: TSan-red/ours-green, mutation-tested)"
    (GoCore.Machine.runProgramPoolM 100000 syncEvalProgram "syncXUnlockMain_F" #[] []) 1)
  passed := passed && (← expectErrorStatus "GoCore race: write/write refuses on the default stream"
    (GoCore.Machine.runProgramPoolM 100000 raceProgram "raceWriteWriteMain_F" #[] []) "race")
  passed := passed && (← expectErrorStatus "GoCore race: write/write refuses on the worker-first stream"
    (GoCore.Machine.runProgramPoolM 100000 raceProgram "raceWriteWriteMain_F" #[] [1, 1]) "race")
  -- BUG-040 FIXED (slice 4): the post-spawn reschedule point exists —
  -- `spawnStep` leaves the parent on the `.spawned` marker, a registry
  -- boundary of its own, so stream [1] picks the CHILD at the fork's
  -- completion: the child's write executes before main's read with no
  -- ordering edge (goroutine exit synchronizes nothing — go_mem), and
  -- the exit-no-sync race class is DETECTABLE (race leaf on the
  -- child-first stream). The main-first empty stream keeps the value
  -- leaf (the child never runs; gc's dominant schedule) — one racy
  -- leaf beside a value leaf is exactly why this class is eval-pinned,
  -- not a corpus race case (the enumerated set is mixed).
  passed := passed && (← expectErrorStatus "GoCore race BUG-040 fixed: exit-no-sync refuses on the child-first stream [1] (post-spawn reschedule point live)"
    (GoCore.Machine.runProgramPoolM 100000 raceProgram "raceExitNoSyncMain_F" #[] [1]) "race")
  passed := passed && (← expectIntResult "GoCore race BUG-040: exit-no-sync main-first stream stays a value leaf (child never runs; matches gc's dominant schedule)"
    (GoCore.Machine.runProgramPoolM 100000 raceProgram "raceExitNoSyncMain_F" #[] []) 0)
  passed := passed && (← expectIntResult "GoCore race: rendezvous HB edge keeps the ordered store/read green (worker-first stream)"
    (GoCore.Machine.runProgramPoolM 100000 raceProgram "raceHbGreenMain_F" #[] [1, 1]) 9)
  passed := passed && (← expectIntResult "GoCore string basic" (GoCore.Machine.runFunctionM 100000 coreStringFunction #[]) 22)
  passed := passed && (← expectIntResult "GoCore string byte length" (GoCore.Machine.runFunctionM 100000 coreStringByteLenFunction #[]) 6)
  passed := passed && (← expectValues "GoCore string byte indexing"
    (GoCore.Machine.runFunctionM 100000 coreStringIndexFunction #[]) #[.int 195 .uint8, .int 169 .uint8])
  passed := passed && (← expectIntResult "GoCore string byte slicing" (GoCore.Machine.runFunctionM 100000 coreStringSliceFunction #[]) 295)
  passed := passed && (← expectIntResult "GoCore string byte conversions"
    (GoCore.Machine.runFunctionM 100000 coreStringByteConversionFunction #[]) 5656855)
  passed := passed && (← expectIntResult "GoCore string rune conversions"
    (GoCore.Machine.runFunctionM 100000 coreStringRuneConversionFunction #[]) 1653953)
  passed := passed && (← expectIntResult "GoCore new allocation" (GoCore.Machine.runFunctionM 100000 coreNewFunction #[]) 70)
  passed := passed && (← expectErrorStatus "GoCore nil dereference panic" (GoCore.Machine.runFunctionM 100000 coreNilDerefFunction #[]) "panic")
  passed := passed && (← expectErrorStatus "GoCore divide by zero panic" (GoCore.Machine.runFunctionM 100000 coreDivideByZeroFunction #[]) "panic")
  passed := passed && (← expectErrorStatus "GoCore index address bounds panic" (GoCore.Machine.runFunctionM 100000 coreIndexAddrBoundsFunction #[]) "panic")
  passed := passed && (← expectErrorStatus "GoCore slice bounds panic" (GoCore.Machine.runFunctionM 100000 coreSliceBoundsFunction #[]) "panic")
  passed := passed && (← expectErrorStatus "GoCore nil map assignment panic" (GoCore.Machine.runFunctionM 100000 coreNilMapAssignFunction #[]) "panic")
  passed := passed && (← expectErrorStatus "GoCore mismatched equality stuck" (GoCore.Machine.runFunctionM 100000 coreMismatchedEqualityFunction #[]) "stuck")
  -- RETUNED at the BUG-052 order pin (S1 audit, 2026-08-09): the call
  -- write-back reads target operands AFTER the call (gc's realized
  -- point inside spec §Order of evaluation's unordered carve-out), so
  -- `a[i] = shiftIndex(&i)` with the callee setting i := 1 stores into
  -- a[1], not a[0]: 901 (operand-first, the retired order) → 91. The
  -- oracle-backed guards are multi-assign/call-write-back-order/*.
  passed := passed && (← expectIntResult "GoCore call target sequencing (BUG-052: operands read post-call)"
    (GoCore.Machine.runFunctionWithContextM 100000 #[] #[coreShiftIndexFunction, coreCallTargetSequencingFunction] coreCallTargetSequencingFunction #[]) 91)
  passed := passed && (← expectIntResult "GoCore simultaneous assignment sequencing"
    (GoCore.Machine.runFunctionM 100000 coreAssignManySequencingFunction #[]) 1200)
  passed := passed && (← expectIntResult "GoCore if return positive" (GoCore.Machine.runFunctionM 100000 coreIfReturnFunction #[.int 7]) 7)
  passed := passed && (← expectIntResult "GoCore if return negative" (GoCore.Machine.runFunctionM 100000 coreIfReturnFunction #[.int (-3)]) 103)
  passed := passed && (← expectIntResult "GoCore break continue" (GoCore.Machine.runFunctionM 100000 coreBreakContinueFunction #[]) 8)
  passed := passed && (← expectIntResult "GoCore closure shares captured cell"
    (GoCore.Machine.runFunctionWithContextM 100000 #[]
      #[coreClosureBodyFunction, coreClosureShareFunction] coreClosureShareFunction #[]) 2)
  passed := passed && (← expectIntResult "GoCore recover catches panic-path defer"
    (GoCore.Machine.runFunctionWithContextM 100000 #[]
      #[coreRecoverBodyFunction, coreRecoverCatchFunction] coreRecoverCatchFunction #[]) 7)
  passed := passed && (← expectIntResult "GoCore recover nil on normal drain"
    (GoCore.Machine.runFunctionWithContextM 100000 #[]
      #[coreRecoverBodyFunction, coreRecoverNormalNilFunction] coreRecoverNormalNilFunction #[]) 5)
  passed := passed && (← expectErrorStatus "GoCore unrecovered panic aborts"
    (GoCore.Machine.runFunctionM 100000 corePanicAbortFunction #[]) "panic")
  -- Fuel exhaustion is its OWN classification, distinct from stuck
  -- (sem-adequacy arc slice 2, 2026-08-03: interpreter-side Progress says
  -- "only .ok or fuel-out" — that reading is meaningless if the machine
  -- reports running out of fuel as being stuck). Guardrail authored
  -- BEFORE the Stop.fuelOut refinement; red against the old core.
  passed := passed && (← expectErrorStatus "GoCore fuel exhaustion is fuel-out, not stuck"
    (GoCore.Machine.runFunctionWithContextM 1 #[]
      #[coreClosureBodyFunction, coreClosureShareFunction] coreClosureShareFunction #[]) "fuel-out")
  passed := passed && (← expectErrorStatus "GoCore zero fuel is fuel-out"
    (GoCore.Machine.runFunctionM 0 corePanicAbortFunction #[]) "fuel-out")
  -- Membership-lane pins (audit response 2026-08-05; see the section
  -- comment above the enum shapes).
  -- F3: appendGrowthCap value pins — the machine side of the cap-zero
  -- envelope (the growth formula is the envelope's CENTER and the
  -- empty-stream point since F2's widening to [newLen, max(32,
  -- 2*growth)]; the old [0,8) window is gone) plus the formula's other
  -- regimes.
  -- TypeId.unqualified: the observation channel's reflect.Type.Name()
  -- contract, extended to MANGLED generic-instantiation keys (generics
  -- design note 2026-08-05 §3.1/§3.4 — probe outputs pinned verbatim).
  -- Only the LEADING package segment strips; type-argument qualifiers
  -- inside the brackets are part of Name().
  passed := passed && (← expectStrEq "TypeId.unqualified plain qualified key"
    (TypeId.unqualified ⟨"main.T"⟩) "T")
  passed := passed && (← expectStrEq "TypeId.unqualified unqualified key unchanged"
    (TypeId.unqualified ⟨"struct{}"⟩) "struct{}")
  -- FR-19 scope ordinals (design note 2026-09-05 §2.2): the `·N` marker
  -- is identity only — reflect.Name() of a function-local type is bare;
  -- inside a generic function it keeps the instantiation bracket (BUG-018).
  passed := passed && (← expectStrEq "TypeId.unqualified strips the local-type scope ordinal"
    (TypeId.unqualified ⟨"main.L·2"⟩) "L")
  passed := passed && (← expectStrEq "TypeId.unqualified strips ordinal, keeps the instantiation bracket"
    (TypeId.unqualified ⟨"main.box·1[int]"⟩) "box[int]")
  passed := passed && (← expectStrEq "TypeId.unqualified sub-path package qualifier"
    (TypeId.unqualified ⟨"red/inner.T"⟩) "T")
  passed := passed && (← expectStrEq "TypeId.unqualified of an anonymous interface key is the unnamed type's empty Name()"
    (TypeId.unqualified ⟨"interface{Get() red/inner.T}"⟩) "")
  passed := passed && (← expectStrEq "TypeId.unqualified predeclared key unchanged"
    (TypeId.unqualified ⟨"error"⟩) "error")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, builtin arg"
    (TypeId.unqualified ⟨"main.Pair[int]"⟩) "Pair[int]")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, package-qualified arg"
    (TypeId.unqualified ⟨"main.Pair[main.Inner]"⟩) "Pair[main.Inner]")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, pointer arg"
    (TypeId.unqualified ⟨"main.Pair[*main.Inner]"⟩) "Pair[*main.Inner]")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, nested instantiation"
    (TypeId.unqualified ⟨"main.Pair[main.Pair[int]]"⟩) "Pair[main.Pair[int]]")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, two args"
    (TypeId.unqualified ⟨"main.keyPair[int,string]"⟩) "keyPair[int,string]")
  passed := passed && (← expectStrEq "TypeId.unqualified mangled key, map arg with qualified value"
    (TypeId.unqualified ⟨"main.Vec[map[string]main.Inner]"⟩) "Vec[map[string]main.Inner]")
  passed := passed && (← expectNatEq "GoCore appendGrowthCap zero-cap single elem (cap-zero window base)"
    (GoCore.appendGrowthCap 0 1) 4)
  passed := passed && (← expectNatEq "GoCore appendGrowthCap zero-cap beyond floor"
    (GoCore.appendGrowthCap 0 7) 7)
  passed := passed && (← expectNatEq "GoCore appendGrowthCap small doubling"
    (GoCore.appendGrowthCap 1 2) 2)
  passed := passed && (← expectNatEq "GoCore appendGrowthCap doubling regime"
    (GoCore.appendGrowthCap 4 5) 8)
  passed := passed && (← expectNatEq "GoCore appendGrowthCap overshoot takes newLen"
    (GoCore.appendGrowthCap 2 5) 5)
  passed := passed && (← expectNatEq "GoCore appendGrowthCap large-cap 1.25x regime"
    (GoCore.appendGrowthCap 256 257) 512)
  -- G18 (2026-10-23, backlog row 49): the default tape's spill capacity IS gc's realized
  -- capacity, through the arm (`tySizeBytes` + `tyHasPointers` in context, then
  -- `appendSpillCapAt … 0`): the customer's `[]*T` 64 → 65 is 143 (the malloc header on a
  -- 1024-byte pointerful backing), its noscan twin 128, a 1024-byte pointerful element
  -- 4 → 5 is 9 where its noscan twin is 8, a zero-size element is newLen, and bytes 3 → 4
  -- is the heap 8 (the stack buffer's 32 is another member). gc-probed 2026-10-23.
  passed := passed && (← expectIntResult "G18 default spill capacity: []*int 64 -> 65 is 143 (malloc header)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_ptr_F" (.pointer .int) 64) #[]) 143)
  passed := passed && (← expectIntResult "G18 default spill capacity: []int 64 -> 65 is 128 (noscan)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_int_F" .int 64) #[]) 128)
  passed := passed && (← expectIntResult "G18 default spill capacity: [][128]*int 4 -> 5 is 9 (header on a 1024-byte element)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_bigptr_F" (.array 128 (.pointer .int)) 4) #[]) 9)
  passed := passed && (← expectIntResult "G18 default spill capacity: [][128]int 4 -> 5 is 8 (noscan 1024-byte element)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_bignoscan_F" (.array 128 .int) 4) #[]) 8)
  passed := passed && (← expectIntResult "G18 default spill capacity: [][0]int 4 -> 5 is 5 (zero-size element: newLen)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_zero_F" (.array 0 .int) 4) #[]) 5)
  passed := passed && (← expectIntResult "G18 default spill capacity: []uint8 3 -> 4 is 8 (heap bytes)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_byte_F" (.int .uint8) 3) #[]) 8)
  passed := passed && (← expectIntResult "G18 default spill capacity: []int 100 -> 101 is 224 (size-class rounding)"
    (GoCore.Machine.runFunctionM 100000 (coreAppendCapFunction "append_cap_sizeclass_F" .int 100) #[]) 224)
  -- F1 guardrail: the stream-panicking shape (panic iff spill capacity
  -- lands on 7) must FAIL an expect-status=ok enumeration loudly.
  passed := passed && (← expectEnumFailure "GoCore enumerator rejects stream-dependent panic under expect-status ok"
    (enumerate enumCapPanicProgram "enum_cap_panic_F" (some ["ok"])) "status divergence")
  -- Without a status expectation the same shape enumerates 32 members:
  -- the widened envelope [newLen, max(32, 2*growth)] = [1, 32] gives 31
  -- ok capacities + the cap-7 panic observation (arc-final audit F2 —
  -- was 8 under the old growth+[0,8) window).
  passed := passed && (← expectEnumMembers "GoCore enumerator admits the panic member without a status expectation"
    (enumerate enumCapPanicProgram "enum_cap_panic_F" none) 32)
  passed := passed && (← expectEnumMembers "GoCore enumerator first-key set is {1,2,3}"
    (enumerate enumFirstKeyProgram "enum_first_key_F" (some ["ok"])) 3)
  -- F5: driver-agreement pins, per consumption-site class (incl. the
  -- panic-observation path via stream [6] on the append shape: the
  -- envelope offset puts extra 6 on cap 7 — newLen 1 +
  -- ((realized 1 - 1 + 6) % 32) = 7, slot 0 being gc's heap capacity
  -- roundupsize(1 · 8) / 8 = 1 for an 8-byte noscan element since G18
  -- (2026-10-23; before it the growth-formula point 4 put extra 3 there)).
  passed := passed && (← expectDriverAgreement "GoCore enumerator agrees with the single-run driver (append spill incl. panic path)"
    enumCapPanicProgram "enum_cap_panic_F" none [[], [1], [6], [7], [12, 9]])
  passed := passed && (← expectDriverAgreement "GoCore enumerator agrees with the single-run driver (map-range pick-next)"
    enumFirstKeyProgram "enum_first_key_F" (some ["ok"]) [[], [1], [2], [5, 3, 1], [9, 8, 7, 6]])
  -- Init slice: $pkginit's choice consumption is part of the run in
  -- BOTH drivers (globals seeded, init run per stream).
  passed := passed && (← expectEnumMembers "GoCore enumerator init-phase pick set is {1,2,3}"
    (enumerate enumInitPickProgram "enum_init_read_F" (some ["ok"])) 3)
  passed := passed && (← expectDriverAgreement "GoCore enumerator agrees with the whole-program driver ($pkginit map-range pick)"
    enumInitPickProgram "enum_init_read_F" (some ["ok"]) [[], [1], [2], [5, 3, 1], [9, 8, 7, 6]])
  -- Audit response 2026-08-05, C4: the enumerator's init-phase PANIC
  -- branch — a panicking $pkginit is the run's single (panic) member,
  -- and both drivers surface the same observation.
  passed := passed && (← expectEnumMembers "GoCore enumerator surfaces the $pkginit panic member"
    (enumerate enumInitPanicProgram "enum_init_read_F" (some ["panic"])) 1)
  passed := passed && (← expectDriverAgreement "GoCore enumerator agrees with the whole-program driver ($pkginit panic)"
    enumInitPanicProgram "enum_init_read_F" (some ["panic"]) [[], [3], [7, 1]])
  passed := passed && (← choiceReportPins)
  passed := passed && (← poolEnumeratorPins)
  -- The wake-path head-commit discriminator (L2 envelope: NO
  -- re-randomization on the blocked path): under the pinned stream the
  -- select parks, BOTH channels close, and the wake commits the FIRST
  -- wake-ready clause in clause order (b-first => 2) — the trailing 1s
  -- prove no further pick is drawn at the wake (a re-randomizing wake
  -- would consume one and commit the a-clause instead).
  -- Stream [0,0,0,1,1,1] (re-derived at stage C — B1's post-op
  -- boundaries consume at new positions): picks — spawn-completion 0
  -- (main runs), main's select-apply boundary 0 (main parks),
  -- close-b COMPLETION (.opDone postOp, main now wake-ready) 0
  -- (worker continues), worker's close-a apply boundary 1 (worker
  -- closes a before the wake). The wake then sees BOTH clauses ready
  -- and head-commits b (listed first) WITHOUT consuming: the trailing
  -- 1s would flip the commit to the a-clause under a re-randomizing
  -- wake.
  passed := passed && (← expectIntResult "GoCore pool wake-path head-commit: both-closed wake commits the first clause in clause order, consuming nothing"
    (GoCore.Machine.runProgramPoolM 100000 wakeMultiProgram "wakeMultiMain_F" #[] [0, 0, 0, 1, 1, 1]) 2)
  passed := passed && (← expectEnumMembers "GoCore pool enumerator: wake/entry multi-ready select set is {1, 2}"
    (enumerate wakeMultiProgram "wakeMultiMain_F" (some ["ok"])) 2)
  -- S4 audit (the TWO-SIDED sentinel drift alarm's detection
  -- primitive, pinned both ways): at a consumption site the machine
  -- DRAWS the appended sentinel (so an accountant that missed the site
  -- — answering none — would trip poolStepDFS's leftover-!=-[sentinel]
  -- alarm), and away from a site the sentinel SURVIVES untouched. The
  -- site here is the L1 scheduler pick over two runnable no-clause
  -- selects (both at boundaries).
  passed := passed && (← expectTrue "GoCore accountant sentinel: an L1 site draws the sentinel (stepNeeds some 2, sentinel-run leftover [])"
    (let selB : GoCore.Machine.Config :=
      .exec (.selectStmt #[] (some (.seqn #[]))) [] .stop
     CLI.stepNeeds emptyCtx ⟨#[.running selB none, .running selB none], {}, 0⟩ [] == some 2
      && (match GoCore.Machine.stepMulti emptyCtx ⟨#[.running selB none, .running selB none], {}, 0⟩ [0] with
          | .ok (_, leftover, _) => leftover.isEmpty
          | .error _ => false)))
  passed := passed && (← expectTrue "GoCore accountant sentinel: a non-site leaves the sentinel (stepNeeds none, leftover [0])"
    (let selB : GoCore.Machine.Config :=
      .exec (.selectStmt #[] (some (.seqn #[]))) [] .stop
     CLI.stepNeeds emptyCtx ⟨#[.running selB none], {}, 0⟩ [] == none
      && (match GoCore.Machine.stepMulti emptyCtx ⟨#[.running selB none], {}, 0⟩ [0] with
          | .ok (_, leftover, _) => leftover == [0]
          | .error _ => false)))
  -- Audit response 2026-08-05, C6 (made NON-VACUOUS by delta-review M2 —
  -- the wp_assign lesson in test form: the original used the
  -- SUCCEEDING-init program, on which the OLD divergent orders already
  -- agreed byte-for-byte, so the pin passed on the very bug it guarded):
  -- the two drivers' pre-init wiring is ORDER-IDENTICAL (find -> arity
  -- -> seed -> init-shape). The DISCRIMINATING witness is the
  -- PANICKING-init program: under the old orders runProgramM ran init
  -- first and reported its panic while enumSetup reported the arity
  -- stuck; post-fix both refuse the arity BEFORE the init phase, with
  -- the same error. The succeeding-init shape stays as a second
  -- assertion.
  passed := passed && (← do
    let check (name : String) (program : GoCore.Program) : IO Bool := do
      let fromRun :=
        match GoCore.Machine.runProgramM 1000000 program "enum_init_read_F" #[.int 1] [] with
        | .error e => some (repr e).pretty
        | .ok _ => none
      let fromEnum :=
        match CLI.enumSetup program "enum_init_read_F" #[.int 1] with
        | .error e => some (repr e).pretty
        | .ok _ => none
      match fromRun, fromEnum with
      | some a, some b =>
          if a == b then
            if (a.splitOn "expected 0 argument(s)").length > 1 then
              IO.println s!"ok: {name}"
              pure true
            else do
              IO.eprintln s!"FAIL: {name}: both drivers refused but not with the arity error: {a}"
              pure false
          else do
            IO.eprintln s!"FAIL: {name}: driver errors diverge: {a} vs {b}"
            pure false
      | _, _ => do
          IO.eprintln s!"FAIL: {name}: expected both drivers to refuse the wrong-arity call"
          pure false
    let r₁ ← check
      "GoCore drivers agree on wrong-arity refusal before the init phase (panicking init — the discriminating shape)"
      enumInitPanicProgram
    let r₂ ← check
      "GoCore drivers agree on wrong-arity refusal before the init phase (succeeding init)"
      enumInitPickProgram
    pure (r₁ && r₂))
  -- F15 (spec-parity s1): the observation channel carries the integer
  -- KIND. The distinguishing pin is the BUG-042 family's exact hidden
  -- shape — same numeric value, different kind — which the value-only
  -- channel rendered IDENTICAL (this assertion is red against the old
  -- encoder; verified red-first before the encoder change landed).
  passed := passed && (← expectTrue "F15: observation channel distinguishes right-value wrong-kind (red under the value-only channel)"
    (CLI.observationOfRun ⟨#[], #[.int .int]⟩ (.ok { values := #[.int 6 .int] })
      != CLI.observationOfRun ⟨#[], #[.int .uint8]⟩ (.ok { values := #[.int 6 .uint8] })))
  -- The wire shape itself, pinned verbatim (both encoders must emit it).
  passed := passed && (← expectStrEq "F15: kind-carrying int observation shape"
    (CLI.observationOfRun ⟨#[], #[.int .uint8]⟩ (.ok { values := #[.int 6 .uint8] })).compress
    "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"kind\":\"uint8\",\"tag\":\"int\",\"value\":6}]}")
  -- Fail-closed decode discipline for the new fields (the float arm's
  -- mold): unknown kinds and out-of-range values refuse; the machine
  -- encoder's own output round-trips. `uintptr` is refused HERE, at the
  -- observation seam, by name: since BUG-124's repair (2026-10-12) the
  -- machine carries the kind (`IntKind.uintptr`) and its encoder would
  -- spell `{"kind":"uintptr"}`, but `golean-observation-v1`'s kind set
  -- stays the ten concrete kinds and the Go observer refuses
  -- `reflect.Uintptr` first ([USER] Mike 2026-10-12 approved items 1 and 3-6,
  -- item 4 = the repair note's D1–D5, D2 = O1, both seams keep
  -- refusing, relayed; `docs/2026-10-12_uintptr-repair-design.md` §2.4).
  passed := passed && (← expectTrue "F15: decode accepts the machine encoder's kind-carrying output"
    (CLI.decodeObservation "left"
      (CLI.observationOfRun ⟨#[], #[.int .int8, .int .uint8]⟩ (.ok { values := #[.int (-5) .int8, .int 255 .uint8] })).compress).isOk)
  passed := passed && (← expectTrue "F15 / BUG-124 D2: decode refuses the integer kind uintptr by name (the seam's refusal, not the frontend's)"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"tag\":\"int\",\"kind\":\"uintptr\",\"value\":1}]}").isOk)
  passed := passed && (← expectTrue "BUG-124 D2 (O1): the machine's own encoding of a uintptr result is refused by its own decoder (a returned uintptr stays unobservable)"
    (let enc := (CLI.observationOfRun ⟨#[], #[.int .uintptr]⟩ (.ok { values := #[.int 7 .uintptr] })).compress
     (enc.splitOn "\"kind\":\"uintptr\"").length == 2 && !(CLI.decodeObservation "left" enc).isOk))
  -- BUG-124 FIXED (2026-10-12, lane core/uintptr-repair-impl-1012; [USER]
  -- Mike 2026-10-12 agreed to D6's both halves — refuse now, repair soon —
  -- and approved items 1 and 3-6 (item 4 = the repair note's D1–D5), relayed):
  -- `uintptr` is a DISTINCT integer kind, so the release-trust review's
  -- six identity-bearing shapes answer as gc does — every one through
  -- `Ty.eqb`'s structural equality (`.int k₁, .int k₂ => k₁ == k₂`), no
  -- identity site edited. The box payloads are legal Go values (a boxed
  -- `uintptr(1)`; a boxed nil `[]uintptr` / nil `*uintptr`).
  passed := passed && (← expectTrue "BUG-124: any(uintptr(1)).(uint64) comma-ok is false (gc false; was true)"
    (match GoCore.typeAssertValue emptyCtx (.interface (.int .uintptr) (.int 1 .uintptr)) (.int .uint64) with
      | .ok (_, ok) => !ok
      | .error _ => false))
  passed := passed && (← expectTrue "BUG-124: any(uintptr(1)).(uintptr) comma-ok is true with the value — the type switch takes `case uintptr` (gc 1; was `case uint64`)"
    (match GoCore.typeAssertValue emptyCtx (.interface (.int .uintptr) (.int 1 .uintptr)) (.int .uintptr) with
      | .ok (v, ok) => ok && v == .int 1 .uintptr
      | .error _ => false))
  passed := passed && (← expectTrue "BUG-124: any(uintptr(1)) == any(uint64(1)) is false (gc false; was true)"
    (match GoCore.valueEq emptyCtx (.interface ⟨"any"⟩)
        (.interface (.int .uintptr) (.int 1 .uintptr)) (.interface (.int .uint64) (.int 1 .uint64)) with
      | .ok eq => !eq
      | .error _ => false))
  passed := passed && (← expectTrue "BUG-124: map[any]int{uintptr(1): 7, uint64(1): 9} keeps two keys — uint64(1) finds no entry among {uintptr(1)} (gc 2; was 1)"
    (match GoCore.mapEntryIndex? emptyCtx (.interface ⟨"any"⟩)
        #[(0, .interface (.int .uintptr) (.int 1 .uintptr), .int 7)]
        (.interface (.int .uint64) (.int 1 .uint64)) true with
      | .ok none => true
      | _ => false))
  passed := passed && (← expectTrue "BUG-124: any([]uintptr(nil)).([]uint64) comma-ok is false (gc false; was true)"
    (match GoCore.typeAssertValue emptyCtx
        (.interface (.slice (.int .uintptr)) (.slice { base := none, offset := 0, len := 0, cap := 0 }))
        (.slice (.int .uint64)) with
      | .ok (_, ok) => !ok
      | .error _ => false))
  passed := passed && (← expectTrue "BUG-124: any((*uintptr)(nil)).(*uint64) comma-ok is false (gc false; was true)"
    (match GoCore.typeAssertValue emptyCtx (.interface (.pointer (.int .uintptr)) .nil) (.pointer (.int .uint64)) with
      | .ok (_, ok) => !ok
      | .error _ => false))
  passed := passed && (← expectTrue "BUG-124: the kind's name is `uintptr` on both the panic text and the observation `dynamic` field (reflect.Type.Name())"
    (GoCore.goTypeNameForMessage emptyCtx (.int .uintptr) == "uintptr" &&
      GoCore.Ty.dynamicName (fun _ => none) (.int .uintptr) == "uintptr" &&
      GoCore.goTypeNameForMessage emptyCtx (.pointer (.int .uintptr)) == "*uintptr"))
  passed := passed && (← expectTrue "BUG-124: width arithmetic unchanged — uintptr is 64 bits and unsigned at the pin (bitsAt reads intBits; ^uintptr(0)+1 wraps to 0)"
    (GoCore.IntKind.uintptr.bits? == some 64 && !GoCore.IntKind.uintptr.signed &&
      GoCore.IntKind.bitsAt GoCore.gcAmd64 .uintptr == some GoCore.gcAmd64.intBits &&
      GoCore.IntKind.uintptr.normalize ((2 : Int) ^ 64) == 0 &&
      GoCore.IntKind.uintptr.normalize (-1) == (2 : Int) ^ 64 - 1 &&
      GoCore.IntKind.uintptr.normalize 7 == 7))
  passed := passed && (← expectTrue "F15: decode refuses a kindless int observation (the retired shape)"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"tag\":\"int\",\"value\":1}]}").isOk)
  passed := passed && (← expectTrue "F15: decode refuses an out-of-range unsigned value (256 at uint8)"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"tag\":\"int\",\"kind\":\"uint8\",\"value\":256}]}").isOk)
  passed := passed && (← expectTrue "F15: decode refuses a negative value at an unsigned kind"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"tag\":\"int\",\"kind\":\"uint64\",\"value\":-1}]}").isOk)
  passed := passed && (← expectTrue "F15: decode refuses an out-of-range signed value (128 at int8)"
    !(CLI.decodeObservation "left"
      "{\"output\":\"\",\"schema\":\"golean-observation-v1\",\"status\":\"ok\",\"values\":[{\"tag\":\"int\",\"kind\":\"int8\",\"value\":128}]}").isOk)
  -- MS: the method-set record contract's WIRE-BOUNDARY pins (class
  -- closure of BUG-053, docs/2026-08-10_method-set-record-contract.md
  -- §3 item 3): hand-crafted wires with a method-CARRYING type whose
  -- record is deliberately absent must REFUSE satisfaction — never
  -- answer, never stuck — and the same wire WITH the record answers
  -- the definite no (the refusal is the record's absence, nothing
  -- else). These are the pins that make a re-introduction of the
  -- class visible forever.
  passed := passed && (← expectTrue "MS: decode refuses a wire without methodSets (required field)"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[]}" with
     | .error _ => false
     | .ok j => !(GoLean.NativeToIR.decodeProgram j).isOk))
  -- G-P S1 (docs/2026-09-28_gp-method-promotion-design.md §4): the
  -- promotion records are REQUIRED — a wire without the field refuses BY
  -- NAME (the same discipline as methodSets; the byte-level mutants through
  -- the real CLI are scripts/check-wire-boundary's).
  passed := passed && (← expectTrue "G-P S1: decode REFUSES a wire without promotions, naming the field"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[]}" with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "program.promotions is missing").length > 1))
  -- G-P S2 (design §4, decision 9): the schema is golean-native-v3 — a v1
  -- wire (the wrappers era) refuses BY NAME, and a method carrying the retired
  -- `wrapper` key refuses BY NAME (the byte-level controls through the real
  -- CLI are scripts/check-wire-boundary's `prom-wire-v1`/`prom-wrapper-key`).
  passed := passed && (← expectTrue "G-P S2: decode REFUSES a golean-native-v1 wire, naming the schema move"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v1\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]}" with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "golean-native-v1 predates G-P S2").length > 1))
  passed := passed && (← expectTrue "G-P S2: decode REFUSES a method carrying the retired wrapper key, naming it"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[{\"name\":\"main.T\",\"display\":\"T\",\"pkg\":\"main\",\"def\":{\"kind\":\"struct\",\"fields\":[]}}],\"methods\":[{\"id\":{\"name\":\"M\",\"package\":\"\"},\"recvType\":\"main.T\",\"recv\":{\"id\":\"$recv\",\"type\":{\"kind\":\"named\",\"name\":\"main.T\"}},\"params\":[],\"results\":[],\"variadic\":false,\"locals\":[],\"wrapper\":true,\"body\":{\"stmt\":\"block\",\"body\":[]}}],\"methodSets\":[{\"type\":\"main.T\",\"coverage\":\"full\"}],\"promotions\":[]}" with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "wrapper").length > 1 && (e.splitOn "retired at G-P S2").length > 1))
  -- BUG-108 (lane fix/review-boundary-0911): the wire's file-selection
  -- target is REQUIRED and must equal this machine's pin — a wire
  -- without it predates the go/build-pinned selection (its file set is
  -- not known to be gc's); a wire lowered for another target selects a
  -- different program from the same directory. Both refuse BY NAME.
  let bcWire (bc : String) : String :=
    "{\"schema\":\"golean-native-v3\"," ++ bc ++ "\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]}"
  passed := passed && (← expectTrue "BUG-108: decode REFUSES a wire without buildContext, naming the field"
    (match Lean.Json.parse (bcWire "") with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "program.buildContext is missing").length > 1))
  passed := passed && (← expectTrue "BUG-108: decode REFUSES a wire lowered for windows/amd64, naming the target and the pin"
    (match Lean.Json.parse (bcWire "\"buildContext\":{\"goos\":\"windows\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},") with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "file-selection target").length > 1 && (e.splitOn "windows").length > 1 && (e.splitOn "gcAmd64").length > 1))
  passed := passed && (← expectTrue "BUG-108: decode REFUSES a buildContext with a -tags list (the pipeline passes none)"
    (match Lean.Json.parse (bcWire "\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[\"with_tla\"]},") with
     | .error _ => false
     | .ok j => !(GoLean.NativeToIR.decodeProgram j).isOk))
  passed := passed && (← expectTrue "BUG-108: decode ACCEPTS the pinned buildContext (control)"
    (match Lean.Json.parse (bcWire "\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},") with
     | .error _ => false
     | .ok j => (GoLean.NativeToIR.decodeProgram j).isOk))
  -- The `sort-slice` wire node (`Stmt.sortSlice`): REFUSED by name from
  -- 2026-09-04 (memo §3 row M; lane fr4-rowm audit fix round A3 — the
  -- frontend never emitted it) and DECODED AGAIN since 2026-10-25 ([USER]
  -- ruling of 2026-10-25, backlog row 50 option 1, relayed: the
  -- `slices.Sort` intercept re-admitted at integer element kinds, lane
  -- frontend/g19-sort-intercept-1025). The pin is now the acceptance: the
  -- node decodes to the op's statement beside its `clear-slice` twin of
  -- the same shape, and a node missing its `elem` field is refused by name
  -- (the strict decoder's field check, so a malformed node never reaches
  -- the op).
  let sortSliceWire (tag : String) (elemField : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[],\"globals\":[],\"funcs\":[{\"name\":\"f\",\"params\":[],\"results\":[],\"variadic\":false,\"locals\":[],\"body\":{\"stmt\":\"block\",\"body\":[{\"stmt\":\"" ++ tag ++ "\",\"base\":{\"expr\":\"nil\"}" ++ elemField ++ "}]}}]}"
  let elemInt := ",\"elem\":{\"kind\":\"int\",\"int\":\"int\"}"
  passed := passed && (← expectTrue "G19 (row 50): decode ACCEPTS the sort-slice statement as Stmt.sortSlice (re-admitted 2026-10-25)"
    (match Lean.Json.parse (sortSliceWire "sort-slice" elemInt) with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .error _ => false
       | .ok prog => prog.funcs.any fun f =>
           match f.body with
           | .block _ stmts => stmts.any fun st =>
               match st with
               | .sortSlice (.nil none) (.int .int) => true
               | _ => false
           | _ => false))
  passed := passed && (← expectTrue "G19 (row 50): a sort-slice node missing its elem field is refused by name"
    (match Lean.Json.parse (sortSliceWire "sort-slice" "") with
     | .error _ => false
     | .ok j => match GoLean.NativeToIR.decodeProgram j with
       | .ok _ => false
       | .error e => (e.splitOn "elem").length > 1))
  passed := passed && (← expectTrue "G19 (row 50): the clear-slice twin of the same shape decodes too (control)"
    (match Lean.Json.parse (sortSliceWire "clear-slice" elemInt) with
     | .error _ => false
     | .ok j => (GoLean.NativeToIR.decodeProgram j).isOk))
  -- C2 — the type-table ACCEPTANCE clause at the decoder (G-C2, 2026-09-05,
  -- `docs/2026-09-05_c-arc-c2-design.md` §3): the wire's `types` must be
  -- DEPENDENCY-ORDERED (struct fields / defined targets, through array
  -- elements, refer only to EARLIER entries), aliases never reach the
  -- table, `named` references resolve to table indices, and the two
  -- machine-reserved entries lead every accepted table. The frontend
  -- orders and self-checks; these pins are the machine's independent
  -- refusal — a hand-edited wire that violates the contract must refuse
  -- BY NAME, never decode into a table a fuel walk would have absorbed.
  let c2Wire (types : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[],\"types\":[" ++ types ++ "]}"
  -- (Every wire TypeDef carries its `display`/`pkg` record — REQUIRED
  -- since the identity/display split, design note 2026-09-05 §3.1.)
  let c2Struct (name : String) (fieldTy : String) : String :=
    "{\"name\":\"" ++ name ++ "\",\"display\":\"" ++ name ++ "\",\"pkg\":\"main\",\"def\":{\"kind\":\"struct\",\"fields\":[{\"name\":\"x\",\"type\":" ++ fieldTy ++ ",\"embedded\":false}]}}"
  let c2Named (n : String) : String := "{\"kind\":\"named\",\"name\":\"" ++ n ++ "\"}"
  let c2Int : String := "{\"kind\":\"int\",\"int\":\"int\"}"
  let c2Decode (w : String) : Except String GoCore.Program :=
    match Lean.Json.parse w with
    | .error e => .error e
    | .ok j => GoLean.NativeToIR.decodeProgram j
  let c2RefusesWith (w : String) (needle : String) : Bool :=
    match c2Decode w with
    | .ok _ => false
    | .error e => (e.splitOn needle).length > 1
  let c2Ordered := c2Wire (c2Struct "main.Inner" c2Int ++ "," ++ c2Struct "main.Outer" (c2Named "main.Inner"))
  passed := passed && (← expectTrue "C2: a dependency-ordered wire decodes; the table leads with the two reserved entries and Outer.x is `.defined 2` (Inner behind struct{} and $runtime.Error)"
    (match c2Decode c2Ordered with
     | .error _ => false
     | .ok prog =>
        prog.typeDefs.size == 4 && prog.typeDefs.hasReservedPrefix
          && decide prog.typeDefs.WellFounded
          -- the display records lead with the reserved entries' and sit
          -- in TABLE ORDER beside their TypeDefs (round-17 composition of
          -- the fr19 display records with the C2 index-keyed table)
          && prog.typeDisplays.size == 4
          && (prog.typeDisplays.extract 0 2 == GoCore.TypeEnv.reservedDisplays)
          && ((prog.typeDisplays[3]?).map (fun e => (e.1.key, e.2.name, e.2.pkg)) == some ("main.Outer", "main.Outer", "main"))
          && (prog.typeDisplays.zipWith (fun d t => d.1 == t.1) prog.typeDefs).all id
          && (match prog.typeDefs[3]? with
              | some (name, GoCore.TypeDef.struct fields) =>
                  name.key == "main.Outer" && fields.size == 1
                    && ((fields[0]?).map (·.typ) == some (GoCore.Ty.defined 2))
              | _ => false)))
  passed := passed && (← expectTrue "C2: a FORWARD reference through a struct field refuses at decode, naming the edge (entry 2 → entry 3)"
    (c2RefusesWith (c2Wire (c2Struct "main.Outer" (c2Named "main.Inner") ++ "," ++ c2Struct "main.Inner" c2Int))
      "not dependency-ordered — table entry 2 (main.Outer) depends on entry 3 (main.Inner)"))
  passed := passed && (← expectTrue "C2: a forward reference through an ARRAY element is an edge too (refused)"
    (c2RefusesWith (c2Wire (c2Struct "main.Outer" ("{\"kind\":\"array\",\"len\":2,\"elem\":" ++ c2Named "main.Inner" ++ "}") ++ "," ++ c2Struct "main.Inner" c2Int))
      "not dependency-ordered"))
  passed := passed && (← expectTrue "C2: a forward reference through a POINTER is NOT an edge (Go's recursion channel) — decodes"
    ((c2Decode (c2Wire (c2Struct "main.Outer" ("{\"kind\":\"pointer\",\"elem\":" ++ c2Named "main.Inner" ++ "}") ++ "," ++ c2Struct "main.Inner" c2Int))).isOk))
  passed := passed && (← expectTrue "C2: an `alias` TypeDef is refused by name (aliases are inlined by the frontend)"
    (c2RefusesWith (c2Wire ("{\"name\":\"main.A\",\"display\":\"main.A\",\"pkg\":\"main\",\"def\":{\"kind\":\"alias\",\"target\":" ++ c2Int ++ "}}")) "alias TypeDef main.A"))
  passed := passed && (← expectTrue "C2: a `named` reference with no TypeDef refuses (never minted an index)"
    (c2RefusesWith (c2Wire (c2Struct "main.Outer" (c2Named "main.Nope"))) "named type main.Nope"))
  passed := passed && (← expectTrue "C2: a wire TypeDef spelling a machine-reserved key refuses"
    (c2RefusesWith (c2Wire (c2Struct "struct{}" c2Int)) "machine-reserved TypeId struct{}"))
  passed := passed && (← expectTrue "C2: a duplicate TypeId refuses at the decoder (not only at the emitter)"
    (c2RefusesWith (c2Wire (c2Struct "main.Inner" c2Int ++ "," ++ c2Struct "main.Inner" c2Int)) "duplicate TypeId main.Inner"))
  -- The core's own decision: `TypeEnv.WellFounded` (the Prop the decoder
  -- decides) and `firstViolation?` (the edge it names) agree on hand
  -- tables; the reserved prefix is well-founded by itself.
  let c2Bad : GoCore.TypeEnv :=
    #[(⟨"main.A"⟩, .struct #[{ name := "x", typ := .defined 1 }]), (⟨"main.B"⟩, .struct #[{ name := "x", typ := .int }])]
  let c2Good : GoCore.TypeEnv :=
    #[(⟨"main.B"⟩, .struct #[{ name := "x", typ := .int }]), (⟨"main.A"⟩, .struct #[{ name := "x", typ := .defined 0 }])]
  passed := passed && (← expectTrue "C2: `TypeEnv.WellFounded` decides false on a forward reference and `firstViolation?` names (0, 1)"
    (!decide c2Bad.WellFounded && c2Bad.firstViolation? == some (0, 1)))
  passed := passed && (← expectTrue "C2: `TypeEnv.WellFounded` decides true on the ordered table and on the reserved prefix; no violation"
    (decide c2Good.WellFounded && c2Good.firstViolation? == none && decide GoCore.TypeEnv.reserved.WellFounded))
  -- Observation-channel identity through the index: a defined dynamic type
  -- renders its UNQUALIFIED key from the table (`reflect.Type.Name()`).
  passed := passed && (← expectTrue "C2: `Ty.dynamicName` renders a `.defined` index through the table (\"T\" for main.T at index 2)"
    (GoCore.Ty.dynamicName
      (GoCore.TypeEnv.reserved ++ (#[(⟨"main.T"⟩, .defined (.int .int))] : GoCore.TypeEnv)).nameOf?
      (.defined 2) == "T"))
  -- The reserved runtime-error index: the abort renderer recognizes the
  -- machine's runtime-error payload by INDEX, in a state whose table is
  -- just the reserved prefix.
  passed := passed && (← expectTrue "C2: renderPanicPayload renders a runtime-error payload by its reserved index"
    (GoCore.Machine.renderPanicPayload (GoCore.ProgramCtx.ofTables (types := GoCore.TypeEnv.reserved)) { value := GoCore.Machine.runtimeErrorValue "boom", recovered := false } == some ("boom", false)))
  -- Landing chunk L3 (docs/2026-09-07_land-panic-text-tape.md): the abort
  -- renderer over the `repanicCollapse` tape and the strict UTF-8 first
  -- line — the gc witness table's shapes at the machine's own renderer.
  let l3State : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := GoCore.TypeEnv.reserved)
  let l3Str := fun (t : String) (r : Bool) =>
    ({ value := GoCore.Machine.stringPanicValue t, recovered := r } : GoCore.Machine.PanicEntry)
  passed := passed && (← expectTrue "L3: an equal re-panic of a recovered head renders BOTH members by pick (slot 0 = collapse, slot 1 = the two-line form)"
    (GoCore.Machine.renderPanicHead l3State (l3Str "orig" true) [l3Str "orig" false] 0 == some "orig [recovered, repanicked]"
      && GoCore.Machine.renderPanicHead l3State (l3Str "orig" true) [l3Str "orig" false] 1 == some "orig [recovered]"
      && GoCore.Machine.repanicCollapseWidth (l3Str "orig" true) [l3Str "orig" false] == 2))
  passed := passed && (← expectTrue "L3: unequal adjacent payloads are the forced ` [recovered]` (width 1, pick inert); an unrecovered head carries no suffix"
    (GoCore.Machine.renderPanicHead l3State (l3Str "orig" true) [l3Str "next" false] 1 == some "orig [recovered]"
      && GoCore.Machine.repanicCollapseWidth (l3Str "orig" true) [l3Str "next" false] == 1
      && GoCore.Machine.renderPanicHead l3State (l3Str "a" false) [l3Str "a" false] 0 == some "a"
      && GoCore.Machine.repanicCollapseWidth (l3Str "a" false) [l3Str "a" false] == 1))
  passed := passed && (← expectTrue "L3: valid UTF-8 renders byte-exactly; the first line stops at the first LF and a multi-line payload's first line carries no suffix (gc witnesses w12/w14/w15)"
    (GoCore.Machine.renderPanicHead l3State (l3Str "aé界😀z" false) [] 0 == some "aé界😀z"
      && GoCore.Machine.renderPanicHead l3State (l3Str "first\nsecond" true) [l3Str "other" false] 0 == some "first"
      && GoCore.Machine.renderPanicHead l3State (l3Str "first\n" false) [] 0 == some "first"))
  passed := passed && (← expectTrue "L3/D5: a first line that is not valid UTF-8 has no member (both picks) and the abort REFUSES by name; a valid first line renders even when a later line is invalid (w16)"
    (let bad : GoCore.Machine.PanicEntry := { value := .interface .string (.string ⟨#[0xff, 0x5a]⟩), recovered := true }
     let badTail : GoCore.Machine.PanicEntry := { value := .interface .string (.string ⟨#[0x61, 0x0a, 0xff]⟩), recovered := false }
     (GoCore.Machine.renderPanicHead l3State bad [bad] 0).isNone
      && (GoCore.Machine.renderPanicHead l3State bad [bad] 1).isNone
      && (GoCore.Machine.abortMsg l3State bad [bad] 0 matches .error (.unsupported _))
      && (GoCore.Machine.abortRefusal l3State bad).startsWith "panic abort rendering: the string payload's first line is not valid UTF-8"
      && GoCore.Machine.renderPanicHead l3State badTail [] 0 == some "a"))
  passed := passed && (← expectTrue "L3: the abort consult pops exactly on the recovered-equal shape (G-U: bound 2 pops, bound 1 is inert) and `abortLeftover` mirrors it"
    (GoCore.Machine.abortConsult (l3Str "orig" true) [l3Str "orig" false] [1, 7] == (1, [7])
      && GoCore.Machine.abortConsult (l3Str "orig" true) [l3Str "next" false] [1, 7] == (0, [1, 7])
      && GoCore.Machine.abortLeftover (.panicking [l3Str "orig" true, l3Str "orig" false] .stop) [1, 7] == [7]
      && GoCore.Machine.seqConsumption l3State {} (.panicking [l3Str "orig" true, l3Str "orig" false] .stop) == some (.repanicCollapse, 2)
      && GoCore.Machine.seqConsumption l3State {} (.panicking [l3Str "orig" true, l3Str "next" false] .stop) == none))
  -- Audit fix R1 (2026-09-05): a `.defined` index the table does not
  -- have is a CARRIER whose key is unknown — `methodCarrierKey?` maps it
  -- to the unrecordable marker, so the record queries answer false
  -- (REFUSE at every consumer), where `none` had read "empty method set
  -- by the language" (the BUG-053 mechanism the docstring forbids).
  -- Genuine non-carriers still map to `none`.
  passed := passed && (← expectTrue "C2/R1: an unresolvable `.defined` index is a carrier with the unrecordable marker key — NOT recorded, NOT exported-only (refuse, never `empty by the language`)"
    (!GoCore.dynamicMethodSetRecorded (GoCore.ProgramCtx.ofTables (types := #[])) (.defined 99)
      && !GoCore.dynamicMethodSetExportedOnly (GoCore.ProgramCtx.ofTables (types := #[])) (.defined 99)
      && GoCore.methodCarrierKey? (GoCore.ProgramCtx.ofTables (types := #[])) (.defined 99) == some "$unresolved-type-index.99"
      && GoCore.methodCarrierKey? (GoCore.ProgramCtx.ofTables (types := #[])) (.pointer (.defined 99)) == some "$unresolved-type-index.99"
      && GoCore.methodCarrierKey? (GoCore.ProgramCtx.ofTables (types := #[])) .int == none
      && GoCore.dynamicMethodSetRecorded (GoCore.ProgramCtx.ofTables (types := #[])) (.slice .int)))
  -- Audit fix R2 (2026-09-05): `runtimeErrorTypeIdx = 1` is a machine
  -- constant, so both driver seams refuse BY NAME a `Program` whose table
  -- does not lead with `TypeEnv.reserved` (a user type at index 1 would
  -- otherwise render as the runtime-error payload); the `Program` default
  -- is the bare prefix, so a declaration-free hand-built program passes.
  let r2Func : GoCore.Func :=
    { id := ⟨"r2_F"⟩, args := #[], results := #[coreParam "z"], body := .assign (.var (vid "z")) (.intLit 3) }
  let r2Prog : GoCore.Program :=
    { typeDefs := #[(GoCore.emptyStructTypeId, .struct #[]), (⟨"main.T"⟩, .defined (.int .int))],
      funcs := #[r2Func] }
  let r2Needle := "does not lead with the two machine-reserved entries"
  passed := passed && (← expectTrue "C2/R2: runProgramM refuses a Program whose table has a user type at index 1 (no reserved prefix), naming the clause"
    (match GoCore.Machine.runProgramM 1000 r2Prog "r2_F" #[] with
     | .error (.internal msg) => (msg.splitOn r2Needle).length > 1
     | _ => false))
  passed := passed && (← expectEnumFailure "C2/R2: enumSetup refuses the same Program with the same text (driver agreement on the refusal)"
    (enumerate r2Prog "r2_F" none) r2Needle)
  passed := passed && (← expectTrue "C2/R2: the `Program` default table is the reserved prefix (accepted); the reserved prefix alone and a decoded table pass `hasReservedPrefix`, a bare user table does not"
    (({ funcs := #[] } : GoCore.Program).typeDefs.hasReservedPrefix
      && GoCore.TypeEnv.reserved.hasReservedPrefix
      && !GoCore.TypeEnv.hasReservedPrefix #[(⟨"main.T"⟩, .defined (.int .int))]
      && !GoCore.TypeEnv.hasReservedPrefix #[]))
  passed := passed && (← expectIntResult "C2/R2: the same function runs through runProgramM once the table leads with the prefix (control)"
    (GoCore.Machine.runProgramM 1000 { r2Prog with typeDefs := GoCore.TypeEnv.reserved ++ #[(⟨"main.T"⟩, .defined (.int .int))] } "r2_F" #[]) 3)
  passed := passed && (← expectTrue "MS: decode refuses an unknown coverage token"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[{\"type\":\"main.T\",\"coverage\":\"partial\"}],\"promotions\":[]}" with
     | .error _ => false
     | .ok j => !(GoLean.NativeToIR.decodeProgram j).isOk))
  passed := passed && (← expectTrue "MS: decode refuses a duplicate method-set record"
    (match Lean.Json.parse "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[{\"type\":\"main.T\",\"coverage\":\"full\"},{\"type\":\"main.T\",\"coverage\":\"full\"}],\"promotions\":[]}" with
     | .error _ => false
     | .ok j => !(GoLean.NativeToIR.decodeProgram j).isOk))
  -- TD (design note 2026-09-05 §3.1; audit fix round R6/R7): every
  -- `program.types[i]` entry REQUIRES `display` and `pkg` — an old wire or
  -- a forgetting emitter refuses at decode, naming the field — while the
  -- empty string is a legal `pkg` (unnamed/universe/synthetic types) and
  -- a duplicate TypeId refuses like the globals/funcs/methodSets siblings.
  let typesWire (entries : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[],\"types\":[" ++ entries ++ "]}"
  let tdEntry (name : String) (extra : String) : String :=
    "{\"name\":\"" ++ name ++ "\",\"def\":{\"kind\":\"defined\",\"target\":{\"kind\":\"int\",\"int\":\"int\"}}" ++ extra ++ "}"
  let decodeTypes (entries : String) : Except String Unit :=
    match Lean.Json.parse (typesWire entries) with
    | .error e => .error s!"json parse failed: {e}"
    | .ok j => (GoLean.NativeToIR.decodeProgram j).map (fun _ => ())
  let refusesNaming (r : Except String Unit) (needle : String) : Bool :=
    match r with
    | .error e => (e.splitOn needle).length > 1
    | .ok _ => false
  passed := passed && (← expectTrue "TD: a TypeDef with display and pkg decodes (control)"
    (decodeTypes (tdEntry "main.T" ",\"display\":\"main.T\",\"pkg\":\"main\"")).isOk)
  passed := passed && (← expectTrue "TD: an EMPTY pkg is accepted (unnamed/universe/synthetic types declare \"\")"
    (decodeTypes (tdEntry "error" ",\"display\":\"error\",\"pkg\":\"\"")).isOk)
  passed := passed && (← expectTrue "TD: a TypeDef missing `display` refuses at decode, naming the field"
    (refusesNaming (decodeTypes (tdEntry "main.T" ",\"pkg\":\"main\"")) "display"))
  passed := passed && (← expectTrue "TD: a TypeDef missing `pkg` refuses at decode, naming the field"
    (refusesNaming (decodeTypes (tdEntry "main.T" ",\"display\":\"main.T\"")) "pkg"))
  passed := passed && (← expectTrue "TD/R7: a duplicate TypeId in program.types refuses by name"
    (refusesNaming (decodeTypes (tdEntry "main.T" ",\"display\":\"main.T\",\"pkg\":\"main\"" ++ "," ++
                                 tdEntry "main.T" ",\"display\":\"main.T\",\"pkg\":\"main\""))
      "duplicate TypeId main.T"))
  passed := passed && (← expectTrue "TD/R7: a wire spelling the synthesized `struct{}` TypeDef collides with it and refuses"
    (refusesNaming (decodeTypes (tdEntry "struct{}" ",\"display\":\"struct {}\",\"pkg\":\"\""))
      "duplicate TypeId struct{}"))
  -- WIRE-CORRUPTION backstops in decodeReturn / decodeTy (audit fix
  -- round 2026-09-01). BLOCKER 1: the BUG-075 slice's n=1 return fast
  -- path ran BEFORE the arity check, so a one-operand `return` at a
  -- TWO-result function decoded (result 1 silently zero-filled: the
  -- auditor's hand-patched wire — a 2-result function's return with
  -- one operand removed — answered 70 where 79 was owed, and main
  -- refused "return arity 1 does not match 2 results"). The decoder
  -- must refuse BY NAME; the message pin is the arity text itself.
  let retWire (results : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]," ++
    "\"funcs\":[{\"name\":\"pair\",\"params\":[],\"variadic\":false,\"locals\":[]," ++
    "\"results\":[{\"id\":\"$res0\",\"type\":{\"kind\":\"int\",\"int\":\"int\"}},{\"id\":\"$res1\",\"type\":{\"kind\":\"int\",\"int\":\"int\"}}]," ++
    "\"body\":{\"stmt\":\"block\",\"body\":[{\"stmt\":\"return\",\"results\":[" ++ results ++ "]}]}}]}"
  let intLit (v : String) : String := "{\"expr\":\"int\",\"value\":\"" ++ v ++ "\",\"type\":{\"kind\":\"int\",\"int\":\"int\"}}"
  let decodeMsg (wire : String) : Except String Unit :=
    match Lean.Json.parse wire with
    | .error e => .error s!"json parse failed: {e}"
    | .ok j => (GoLean.NativeToIR.decodeProgram j).map (fun _ => ())
  passed := passed && (← expectTrue "RET: decode accepts a two-operand return at a two-result function (control)"
    (decodeMsg (retWire (intLit "7" ++ "," ++ intLit "9"))).isOk)
  passed := passed && (← expectTrue "RET: decode REFUSES a one-operand return at a two-result function, naming the arity (BLOCKER 1 — the n=1 fast path must not bypass the arity check)"
    (match decodeMsg (retWire (intLit "7")) with
     | .error msg => (msg.splitOn "return arity 1 does not match 2 results").length > 1
     | .ok _ => false))
  passed := passed && (← expectTrue "RET: decode REFUSES a three-operand return at a two-result function, naming the arity"
    (match decodeMsg (retWire (intLit "7" ++ "," ++ intLit "9" ++ "," ++ intLit "11")) with
     | .error msg => (msg.splitOn "return arity 3 does not match 2 results").length > 1
     | .ok _ => false))
  -- BUG-078: the array-type materialization budget refuses BY NAME at
  -- decode, one past the budget; at the budget it decodes. The wire
  -- carries only the TYPE (a global of that type), so the pin is on
  -- the decoder's bound, not on any materialization.
  let arrWire (len : Nat) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"types\":[],\"methods\":[],\"methodSets\":[],\"promotions\":[]," ++
    "\"globals\":[{\"name\":\"main.big\",\"type\":{\"kind\":\"array\",\"len\":" ++ toString len ++ ",\"elem\":{\"kind\":\"int\",\"int\":\"uint8\"}}}]}"
  passed := passed && (← expectTrue "BUG-078: decode admits an array type AT the materialization budget"
    (decodeMsg (arrWire GoLean.NativeToIR.arrayLenBudget)).isOk)
  passed := passed && (← expectTrue "BUG-078: decode REFUSES an array type one past the materialization budget, naming the budget and the entry"
    (match decodeMsg (arrWire (GoLean.NativeToIR.arrayLenBudget + 1)) with
     | .error msg => (msg.splitOn "materialization budget").length > 1 && (msg.splitOn "BUG-078").length > 1
     | .ok _ => false))
  passed := passed && (← bug078BudgetTests)
  passed := passed && (← budgetsTableTests)
  passed := passed && (← makeFootprintRuntimeTests)
  passed := passed && (← g21NormalFormTests)
  passed := passed && (← g21SpillBudgetTests)
  passed := passed && (← g22MapStampTests)
  passed := passed && (← deadCellTests)
  passed := passed && (← wideValueTests)
  -- The class pin proper: main.T has a TypeDef on the wire (the OLD
  -- guard's presence key) but NO method-set record — satisfaction must
  -- refuse `unsupported`, proving the guard keys on the RECORD.
  let msWire (records : String) : String :=
    "{\"schema\":\"golean-native-v3\",\"buildContext\":{\"goos\":\"linux\",\"goarch\":\"amd64\",\"compiler\":\"gc\",\"cgoEnabled\":true,\"buildTags\":[]},\"funcs\":[],\"methods\":[]," ++
    "\"types\":[{\"name\":\"main.T\",\"display\":\"main.T\",\"pkg\":\"main\",\"def\":{\"kind\":\"defined\",\"target\":{\"kind\":\"int\",\"int\":\"int\"}}}," ++
    "{\"name\":\"main.locker\",\"display\":\"main.locker\",\"pkg\":\"main\",\"def\":{\"kind\":\"interface\",\"methods\":[{\"id\":{\"name\":\"Lock\",\"package\":\"\"},\"params\":[],\"results\":[],\"variadic\":false}]}}]," ++
    "\"methodSets\":[" ++ records ++ "],\"promotions\":[]}"
  let msQuery (records : String) : Except String (Except Stop Bool) :=
    match Lean.Json.parse (msWire records) with
    | .error e => .error e
    | .ok j =>
        match GoLean.NativeToIR.decodeProgram j with
        | .error e => .error e
        | .ok prog =>
            let state : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
                (types := prog.typeDefs)
                (functions := prog.funcs)
                (methods := prog.methods)
                (methodSets := prog.methodSets)
            -- `main.T` is the decoded wire's first declared type: index 2
            -- behind the two reserved entries (C2).
            .ok (GoCore.dynamicImplementsInterface state
              (.defined 2) ⟨"main.locker"⟩)
  passed := passed && (← expectTrue "MS: satisfaction REFUSES a method-carrying type with no record (BUG-053 class pin; TypeDef present, record absent)"
    (match msQuery "" with
     | .ok (.error err) => err.status == "unsupported"
     | _ => false))
  passed := passed && (← expectTrue "MS: the same wire WITH the record answers the definite no (mutation sensitivity)"
    (match msQuery "{\"type\":\"main.T\",\"coverage\":\"full\"}" with
     | .ok (.ok b) => b == false
     | _ => false))
  -- The `.sync` carrier arm (the re-introduction pin): a sync box in a
  -- state with NO records refuses; with the exported record and the
  -- declaration-only stub it answers true — exactly the BUG-053
  -- polarity, now enforced for every carrier kind by one guard.
  let syncLockerTypes : GoCore.TypeEnv :=
    #[(⟨"main.locker"⟩, .interfaceDef #[{ id := ⟨"Lock", ""⟩, params := #[], results := #[] }])]
  let syncStubFunc : GoCore.Func :=
    { id := ⟨"sync.Mutex.Lock"⟩,
      args := #[{ id := vid "$recv", typ := .pointer (.sync .mutex) }],
      results := #[],
      body := .unsupported "test stub" }
  let syncNoRecord : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := syncLockerTypes)
  let syncWithRecord : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := syncLockerTypes)
      (functions := #[syncStubFunc])
      (methods := #[{ id := ⟨"Lock", ""⟩, funcId := ⟨"sync.Mutex.Lock"⟩,
                      recv := .pointer (.sync .mutex) }])
      (methodSets := #[{ key := "sync.Mutex", coverage := .exported }])
  passed := passed && (← expectTrue "MS: a sync carrier without a record refuses (re-introduction pin)"
    (match GoCore.dynamicImplementsInterface syncNoRecord
        (.pointer (.sync .mutex)) ⟨"main.locker"⟩ with
     | .error err => err.status == "unsupported"
     | .ok _ => false))
  passed := passed && (← expectTrue "MS: a sync carrier WITH the exported record and stub answers true"
    (match GoCore.dynamicImplementsInterface syncWithRecord
        (.pointer (.sync .mutex)) ⟨"main.locker"⟩ with
     | .ok b => b == true
     | .error _ => false))
  -- The DISPATCH half and RENDERER half of the record contract (S6
  -- audit fix: contract note §3 item 2 / §4 renderer bullet shipped
  -- these two consumer arms with NO pin — a revert of either would
  -- have passed every gate silently, since no corpus id and no MS pin
  -- above exercises them). State: an interface requirement
  -- (main.speaker/Speak, interface-receiver MethodInfo) and a defined
  -- carrier main.T with NO concrete Speak — the no-method arm.
  -- The table LEADS with the machine-reserved prefix (C2): index 1 is
  -- the runtime-error payload type, and a hand-built table that put a
  -- user type there would have its panic payload mistaken for a runtime
  -- error (the renderer's first check) — main.T is index 3.
  let dispTypes : GoCore.TypeEnv :=
    GoCore.TypeEnv.reserved ++
    #[(⟨"main.speaker"⟩, .interfaceDef #[{ id := ⟨"Speak", ""⟩, params := #[], results := #[] }]),
      (⟨"main.T"⟩, .defined (.int .int))]
  let speakIfaceFunc : GoCore.Func :=
    { id := ⟨"main.speaker.Speak"⟩,
      args := #[{ id := vid "$recv", typ := .interface ⟨"main.speaker"⟩ }],
      results := #[],
      body := .unsupported "test iface requirement stub" }
  let dispBox : GoValue := .interface (.defined 3) (.int 7 .int)
  let dispNoRecord : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := dispTypes)
      (functions := #[speakIfaceFunc])
      (methods := #[{ id := ⟨"Speak", ""⟩, funcId := ⟨"main.speaker.Speak"⟩,
                      recv := .interface ⟨"main.speaker"⟩ }])
  let dispWithRecord : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := dispNoRecord.types)
      (functions := dispNoRecord.functions)
      (methods := dispNoRecord.methods)
      (methodSets := #[{ key := "main.T", coverage := .full }])
      (typeDisplays := #[(⟨"main.T"⟩, { name := "main.T", pkg := "main" })])
  passed := passed && (← expectTrue "MS: dispatch on a carrier with NO record refuses unsupported (dispatch-half pin — never an answer from absence)"
    (match GoCore.dynamicDispatch? dispNoRecord {} speakIfaceFunc #[dispBox] with
     | .error err => err.status == "unsupported"
     | .ok _ => false))
  passed := passed && (← expectTrue "MS: the same dispatch WITH the record fails stuck (the invariant-break arm; mutation sensitivity — the refusal above is the record's absence, nothing else)"
    (match GoCore.dynamicDispatch? dispWithRecord {} speakIfaceFunc #[dispBox] with
     | .error err => err.status == "stuck"
     | .ok _ => false))
  passed := passed && (← expectTrue "MS: renderPanicPayload on a defined carrier with NO record is unrenderable (renderer-half pin — never a fabricated main.T(v))"
    (GoCore.Machine.renderPanicPayload dispNoRecord { value := dispBox, recovered := false }).isNone)
  passed := passed && (← expectTrue "MS: the same payload WITH the record renders main.T(7) (mutation sensitivity)"
    (GoCore.Machine.renderPanicPayload dispWithRecord { value := dispBox, recovered := false } == some ("main.T(7)", false)))
  -- Identity vs display (design note 2026-09-05 §3.2): the renderer reads
  -- the DISPLAY record, never the key — with the record present but no
  -- display, the payload renders the visible no-record marker, not the key.
  let dispRecordNoDisplay : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := dispNoRecord.types)
      (functions := dispNoRecord.functions)
      (methods := dispNoRecord.methods)
      (methodSets := #[{ key := "main.T", coverage := .full }])
      (typeDisplays := dispNoRecord.typeDisplays)
  passed := passed && (← expectTrue "DISPLAY: a defined-type payload with a method-set record but NO display record renders the marker, never the key"
    (GoCore.Machine.renderPanicPayload dispRecordNoDisplay { value := dispBox, recovered := false } == some ("<TypeId main.T has no display record>(7)", false)))
  -- The same split in the type-assertion text: identity by key
  -- (red/inner.T ≠ blue/inner.T), display by record (`inner.T` both),
  -- gc's suffix chosen by the declaring package path.
  -- (C2: the table leads with the reserved prefix; red/inner.T is index 2,
  -- blue/inner.T index 3 — the display records stay keyed by the entry's
  -- TypeId, which the renderers read back through the index.)
  let sameNameState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := GoCore.TypeEnv.reserved ++
         #[(⟨"red/inner.T"⟩, .defined (.int .int)), (⟨"blue/inner.T"⟩, .defined (.int .int))])
      (typeDisplays := #[(⟨"red/inner.T"⟩, { name := "inner.T", pkg := "red/inner" }),
                         (⟨"blue/inner.T"⟩, { name := "inner.T", pkg := "blue/inner" })])
  -- `typeAssertPanicMessage` is `Except Stop String` since the audit fix
  -- round (R1/R3/R10, 2026-09-05): the suffix's package paths can REFUSE.
  let assertText (r : Except Stop String) : String :=
    match r with
    | .ok t => t
    | .error e => s!"<refused: {e.status}>"
  let assertRefuses (r : Except Stop String) (needle : String) : Bool :=
    match r with
    | .error (.unsupported msg) => (msg.splitOn needle).length > 1
    | _ => false
  passed := passed && (← expectStrEq "DISPLAY: same-name different-path assert text is gc's (types from different packages)"
    (assertText (GoCore.typeAssertPanicMessage sameNameState
      (.interface (.defined 2) (.int 1 .int)) (.defined 3) none none))
    "interface conversion: interface {} is inner.T, not inner.T (types from different packages)")
  let scopesState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := GoCore.TypeEnv.reserved ++
         #[(⟨"main.L·1"⟩, .defined (.int .int)), (⟨"main.L·2"⟩, .defined (.int .int))])
      (typeDisplays := #[(⟨"main.L·1"⟩, { name := "main.L", pkg := "main" }),
                         (⟨"main.L·2"⟩, { name := "main.L", pkg := "main" })])
  passed := passed && (← expectStrEq "DISPLAY: same-name same-package (two local scopes) assert text is gc's (types from different scopes)"
    (assertText (GoCore.typeAssertPanicMessage scopesState
      (.interface (.defined 2) (.int 1 .int)) (.defined 3) none none))
    "interface conversion: interface {} is main.L, not main.L (types from different scopes)")
  passed := passed && (← expectStrEq "DISPLAY: distinct displays carry no suffix"
    (assertText (GoCore.typeAssertPanicMessage sameNameState
      (.interface (.defined 2) (.int 1 .int)) (.int .int) none none))
    "interface conversion: interface {} is inner.T, not int")
  -- R10: the pkgpath of a TypeId with NO display record REFUSES by name
  -- (the retired `.getD ""` answered `""` from nothing). Pinned on
  -- `typePkgForMessage` directly: through the assert text the arm is
  -- unreachable — a record-less type renders the no-record marker, so its
  -- display never EQUALS the other side's and no suffix is computed.
  let noRecordState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := GoCore.TypeEnv.reserved ++
         #[(⟨"red/inner.T"⟩, .defined (.int .int)), (⟨"blue/inner.T"⟩, .defined (.int .int))])
      (typeDisplays := #[(⟨"red/inner.T"⟩, { name := "inner.T", pkg := "red/inner" })])
  passed := passed && (← expectTrue "DISPLAY/R10: typePkgForMessage of a display-less TypeId refuses by name (never a `\"\"` pkg)"
    (assertRefuses (GoCore.typePkgForMessage noRecordState (.defined 3)) "has no display record"))
  passed := passed && (← expectTrue "DISPLAY/R10: typePkgForMessage of a recorded TypeId is its record's pkg (control)"
    (match GoCore.typePkgForMessage noRecordState (.defined 2) with
     | .ok p => p == "red/inner"
     | .error _ => false))
  passed := passed && (← expectStrEq "DISPLAY/R10: a display-less side renders the marker, so the assert text carries no suffix (the arm is not reached)"
    (assertText (GoCore.typeAssertPanicMessage noRecordState
      (.interface (.defined 2) (.int 1 .int)) (.defined 3) none none))
    "interface conversion: interface {} is inner.T, not <TypeId blue/inner.T has no display record>")
  -- R1 (audit BLOCKER): gc's pkgpath() of `*T` is T's package iff `*T`'s
  -- method set is non-empty (reflectdata uncommonSize/typePkg; probed
  -- go1.26.5: `*inner.Q, not *inner.Q (types from different packages)`
  -- for Q with a value OR pointer method, `(types from different scopes)`
  -- for method-less P). States: same-named Q in red/inner and blue/inner.
  let qTypes : GoCore.TypeEnv :=
    GoCore.TypeEnv.reserved ++ #[(⟨"red/inner.Q"⟩, .struct #[]), (⟨"blue/inner.Q"⟩, .struct #[])]
  let qDisplays : Array (TypeId × GoCore.TypeDisplay) :=
    #[(⟨"red/inner.Q"⟩, { name := "inner.Q", pkg := "red/inner" }),
      (⟨"blue/inner.Q"⟩, { name := "inner.Q", pkg := "blue/inner" })]
  let qRecords : Array GoCore.MethodSetRecord :=
    #[{ key := "red/inner.Q", coverage := .full }, { key := "blue/inner.Q", coverage := .full }]
  -- red/inner.Q is table index 2, blue/inner.Q index 3 (C2).
  let ptrQ (idx : Nat) : GoCore.Ty := .pointer (.defined idx)
  let ptrBox (idx : Nat) : GoValue := .interface (ptrQ idx) (.addr (.base ⟨0⟩))
  -- (i) value-receiver method on both Q's → `*Q` inherits it → packages.
  let valueMethodState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := qTypes)
      (methods := #[{ id := ⟨"M", ""⟩, funcId := ⟨"red/inner.Q.M"⟩, recv := .defined 2 },
                    { id := ⟨"M", ""⟩, funcId := ⟨"blue/inner.Q.M"⟩, recv := .defined 3 }])
      (methodSets := qRecords)
      (typeDisplays := qDisplays)
  passed := passed && (← expectStrEq "R1: *Q with a VALUE-receiver method — gc's (types from different packages)"
    (assertText (GoCore.typeAssertPanicMessage valueMethodState
      (ptrBox 2) (ptrQ 3) none none))
    "interface conversion: interface {} is *inner.Q, not *inner.Q (types from different packages)")
  -- (ii) pointer-receiver method → the same.
  let ptrMethodState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := valueMethodState.types)
      (functions := valueMethodState.functions)
      (methods := #[{ id := ⟨"M", ""⟩, funcId := ⟨"red/inner.Q.M"⟩, recv := ptrQ 2 },
                    { id := ⟨"M", ""⟩, funcId := ⟨"blue/inner.Q.M"⟩, recv := ptrQ 3 }])
      (methodSets := valueMethodState.methodSets)
      (typeDisplays := valueMethodState.typeDisplays)
  passed := passed && (← expectStrEq "R1: *Q with a POINTER-receiver method — gc's (types from different packages)"
    (assertText (GoCore.typeAssertPanicMessage ptrMethodState
      (ptrBox 2) (ptrQ 3) none none))
    "interface conversion: interface {} is *inner.Q, not *inner.Q (types from different packages)")
  -- (iii) NO methods, FULL records → the sets are genuinely empty → scopes
  -- (gc: no uncommon section, pointer kind ⇒ pkgpath "").
  let noMethodState : GoCore.ProgramCtx := GoCore.ProgramCtx.ofTables
      (types := valueMethodState.types)
      (functions := valueMethodState.functions)
      (methods := #[])
      (methodSets := valueMethodState.methodSets)
      (typeDisplays := valueMethodState.typeDisplays)
  passed := passed && (← expectStrEq "R1: method-less *P with full records — gc's (types from different scopes)"
    (assertText (GoCore.typeAssertPanicMessage noMethodState
      (ptrBox 2) (ptrQ 3) none none))
    "interface conversion: interface {} is *inner.Q, not *inner.Q (types from different scopes)")
  -- (iv) NO methods and NO record → the emptiness is unknown → REFUSE by
  -- name (never a guessed suffix); (v) exported-only record, nothing
  -- exported on the wire → the same refusal.
  passed := passed && (← expectTrue "R1: method-less *T with NO method-set record refuses by name"
    (assertRefuses (GoCore.typeAssertPanicMessage (GoCore.ProgramCtx.ofTables (types := noMethodState.types) (functions := noMethodState.functions) (methods := noMethodState.methods) (methodSets := #[]) (typeDisplays := noMethodState.typeDisplays))
      (ptrBox 2) (ptrQ 3) none none) "NO method-set record"))
  passed := passed && (← expectTrue "R1: method-less *T with an exported-only record refuses by name"
    (assertRefuses (GoCore.typeAssertPanicMessage
      (GoCore.ProgramCtx.ofTables (types := noMethodState.types) (functions := noMethodState.functions) (methods := noMethodState.methods) (methodSets := #[{ key := "red/inner.Q", coverage := .exported },
                                            { key := "blue/inner.Q", coverage := .exported }]) (typeDisplays := noMethodState.typeDisplays))
      (ptrBox 2) (ptrQ 3) none none) "UNDECIDABLE"))
  -- (vi) `[]Q` — an unnamed slice has no method set whatever Q carries →
  -- scopes (probed: `[]inner.Q, not []inner.Q (types from different scopes)`).
  passed := passed && (← expectStrEq "R1: []Q of a method-carrying Q — gc's (types from different scopes)"
    (assertText (GoCore.typeAssertPanicMessage valueMethodState
      (.interface (.slice (.defined 2)) (.slice { base := none, offset := 0, len := 0, cap := 0 }))
      (.slice (.defined 3)) none none))
    "interface conversion: interface {} is []inner.Q, not []inner.Q (types from different scopes)")
  -- R3: the machine-minted runtime-error payload has one synthetic dynamic
  -- type where gc has several concrete ones — a concrete-target assert
  -- text naming it REFUSES (never prints a marker as an observation), and
  -- `displayNameOf` renders the cause-naming marker rather than
  -- `<TypeId $runtime.Error has no display record>` (the old docstring
  -- called this unreachable; `recover(); r.(error)` reaches it inside the
  -- BUG-009/BUG-053 refusal text).
  passed := passed && (← expectTrue "R3: asserting a recovered runtime error to a concrete type refuses by name"
    (assertRefuses (GoCore.typeAssertPanicMessage sameNameState
      (GoCore.Machine.runtimeErrorValue "runtime error: index out of range [3] with length 3") (.int .int) none none)
      "recovered runtime error"))
  passed := passed && (← expectStrEq "R3: displayNameOf renders the runtime-error marker, naming its cause"
    (GoCore.displayNameOf sameNameState GoCore.runtimeErrorTypeIdx) GoCore.runtimeErrorDisplayMarker)
  passed := passed && (← expectStrEq "R3 × C2: the reserved runtime-error entry's own display record IS the marker (the index check and the record agree)"
    (GoCore.displayNameOfId (GoCore.ProgramCtx.ofTables (types := sameNameState.types) (functions := sameNameState.functions) (methods := sameNameState.methods) (methodSets := sameNameState.methodSets) (typeDisplays := GoCore.TypeEnv.reservedDisplays)) GoCore.runtimeErrorTypeId)
    GoCore.runtimeErrorDisplayMarker)
  passed := passed && (← expectStrEq "C2 × display: the reserved struct{} entry displays as gc spells it (struct {}) through its index"
    (GoCore.displayNameOf (GoCore.ProgramCtx.ofTables (types := sameNameState.types) (functions := sameNameState.functions) (methods := sameNameState.methods) (methodSets := sameNameState.methodSets) (typeDisplays := GoCore.TypeEnv.reservedDisplays)) GoCore.emptyStructTypeIdx)
    "struct {}")
  passed := passed && (← expectTrue "R3: the marker names the synthetic id and the BUG class (not the bare no-record text)"
    ((GoCore.runtimeErrorDisplayMarker.splitOn "$runtime.Error").length > 1
      && (GoCore.runtimeErrorDisplayMarker.splitOn "BUG-009/BUG-053").length > 1
      && (GoCore.runtimeErrorDisplayMarker.splitOn "has no display record").length == 1))
  -- THE DEDUP CERTIFIER'S REFUSALS (POR slice, audit fix 2026-08-21,
  -- finding B-LOW): the slice landed `checkCert` with its fail-closed
  -- behavior demonstrated ONCE, by hand, in a session probe — no
  -- standing test. A certificate the checker wrongly ACCEPTS is the
  -- whole trust surface of every `engine=dedup` row (the accepted
  -- certificate's member set is what `checkCertM_slowObs` then says is
  -- EQUAL to `SlowObs`), so the mutation refusals get a regression test
  -- of their own here. Fixture: the smallest real pool that closes — a
  -- 2-thread pool of default-taking selects, whose state graph is 13
  -- nodes with a single member. The engine is the UNTRUSTED side and is
  -- used only to MANUFACTURE the certificate; every assertion below is
  -- about the checker.
  let selCfg : GoCore.Machine.Config :=
    .exec (.selectStmt #[] (some (.seqn #[]))) [] .stop
  let dedupM0 : GoCore.Machine.MultiConfig :=
    ⟨#[.running selCfg none, .running selCfg none], {}, 0⟩
  let dedupR0 : GoCore.Machine.RaceState := {}
  match GoLean.EnumDedup.buildCert emptyCtx [] dedupM0 dedupR0 100000 with
  | .error e =>
      passed := passed && (← expectTrue s!"DEDUP: engine builds the fixture certificate (got error: {e})" false)
  | .ok (cert, _) =>
    let accepts (c : GoCore.Machine.DedupCert) : Bool :=
      GoCore.Machine.checkCert emptyCtx GoCore.Machine.dedupNodeEqb [] dedupM0 dedupR0 c
    -- The positive control. Without it the four refusals below could all
    -- be a checker that refuses everything.
    passed := passed && (← expectTrue "DEDUP: the UNMUTATED certificate is ACCEPTED (13 nodes, 1 member — the positive control the refusals are measured against)"
      (cert.nodes.size == 13 && cert.members.size == 1 && accepts cert))
    -- M1: drop a member. Completeness direction — the graph still
    -- reaches an observation the member list no longer claims.
    passed := passed && (← expectTrue "DEDUP: M1 dropped member REFUSED (a reachable observation missing from the claimed set)"
      (!accepts { cert with members := cert.members.pop }))
    -- M2: redirect every successor hint to node 0. The checker re-runs
    -- the REAL stepMulti per edge and compares against the hint, so a
    -- lying hint cannot smuggle in a smaller graph.
    passed := passed && (← expectTrue "DEDUP: M2 successor hints all redirected to node 0 REFUSED (hints are re-derived, never trusted)"
      (!accepts { cert with succ := cert.succ.map (fun a => a.map (fun _ => 0)) }))
    -- M3: drop the last node. The graph is no longer closed under the
    -- real step relation.
    passed := passed && (← expectTrue "DEDUP: M3 dropped node REFUSED (the state graph is no longer closed under stepMulti)"
      (!accepts { cert with nodes := cert.nodes.pop }))
    -- M5: fabricate a member with a bogus witness. Soundness direction —
    -- the witness replay through the unmodified execProgLoop is what
    -- makes a claimed member earn its place.
    passed := passed && (← expectTrue "DEDUP: M5 fabricated member REFUSED (its witness does not replay to that observation)"
      (!accepts { cert with members := cert.members.push (.terminal (.panic "fabricated"), [], 10) }))
    -- F5 (wave-(iii) audit fix): the emit-site vocabulary guard refuses a
    -- FAKED fatal / deadlock member by name and passes the lanes' three.
    passed := passed && (← expectTrue "F5: a fatal member is refused by name at the emit site"
      (CLI.memberVocabularyRefusal? (.terminal (.fatal "sync: unlock of unlocked mutex"))).isSome)
    passed := passed && (← expectTrue "F5: a deadlock member is refused by name at the emit site"
      (CLI.memberVocabularyRefusal? (.terminal .deadlock)).isSome)
    passed := passed && (← expectTrue "F5: ok / panic / race members pass the vocabulary guard"
      ((CLI.memberVocabularyRefusal? (.ok [])).isNone
        && (CLI.memberVocabularyRefusal? (.terminal (.panic "x"))).isNone
        && (CLI.memberVocabularyRefusal? (.terminal .raceDetected)).isNone))
  -- C1 S2c audit F4: the label-shape assertions live in `labelShapeFacts` (their own
  -- do-block: `main`'s is at the elaborator's recursion-depth limit already).
  passed := passed && (← labelShapeFacts)
  -- The stray-panic refusal controls (2026-09-27): their own do-block, same reason.
  passed := passed && (← strayPanicRefusalFacts)
  -- The step-label controls (2026-09-28): their own do-block.
  -- The step-label controls and (2026-10-12) the seeded-heap slice B pins: one call, so
  -- `main`'s do-block does not grow (it is at the elaborator's recursion-depth limit).
  passed := passed && (← stepLabelAndSeedControls)
  -- DC11 (2026-10-26): the malformed-parked-state refusal and its valid deadlock controls.
  passed := passed && (← malformedParkedStateFacts)
  -- S26 sweep (2026-10-26) / fix lane (2026-10-27): the two absorbing defaults' named refusals (BUG-206, BUG-207).
  passed := passed && (← absorbingDefaultResidualFacts)
  if passed then
    return 0
  else
    return 1

end Tests.GoCoreEval

def main : IO UInt32 :=
  Tests.GoCoreEval.main
