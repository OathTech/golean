package main

// BUG-444, the form that shows the operand kind does not decide it: a struct
// CALL RESULT in a println with two more operands, one a sibling call. gc
// rejects it («illegal types for operand: print»).
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type paT struct{ v int }

var paG = 1

func paBump() int { paG++; return paG }
func paMk() paT   { return paT{1} }

func main() {
	println(paMk(), paG, paBump())
}
