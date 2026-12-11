package main

// BUG-445: &x boxed into an interface parameter beside a sibling call.
// gc answers 4. The operand beside the call reads a global the call does not
// write, so the answer does not depend on the evaluation order.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var boxAddrG = 1
var boxAddrK = 1

func boxAddrBump() int { boxAddrG++; return boxAddrG }
func boxAddrSink(a any, n int) int { return n + 1 }

func unseqBoxAddr() int {
	x := 5
	return boxAddrSink(&x, boxAddrK+boxAddrBump())
}

func main() {
	println(unseqBoxAddr())
}
