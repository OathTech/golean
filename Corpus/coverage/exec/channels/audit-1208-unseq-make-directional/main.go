package main

// BUG-453: make of a DIRECTIONAL channel type whose size operand holds a
// sibling call. gc answers 3.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var mkDirG = 1

func mkDirF() int { return 2 }

func unseqMakeDirectional() int {
	ch := make(<-chan int, mkDirG+mkDirF())
	return cap(ch)
}

func main() {
	println(unseqMakeDirectional())
}
