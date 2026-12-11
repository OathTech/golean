package main

// BUG-446: len and cap of a nil pointer to a DEFINED array type, the operand
// a call (so not a constant). The answer is type-static: 3 + 3.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type lenA [3]int

func lenNilPtr() *lenA { return nil }

func lenNilDefinedArrayPointer() int { return len(lenNilPtr()) + cap(lenNilPtr()) }

func main() {
	println(lenNilDefinedArrayPointer())
}
