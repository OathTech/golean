package main

// BUG-443: a non-interface operand compared with an interface operand
// (g == a, a of type any) beside a sibling call. gc answers false.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var eqAnyG = 2
var eqAnyK = 2

func eqAnyBump() int { eqAnyG++; return eqAnyG }
func eqAnySink(b bool, n int) bool { return b }

func unseqEqAny() bool {
	var a any = 1
	return eqAnySink(eqAnyK == a, eqAnyBump())
}

func main() {
	println(unseqEqAny())
}
