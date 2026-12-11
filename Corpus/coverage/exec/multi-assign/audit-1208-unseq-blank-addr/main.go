package main

// BUG-462: a blank target paired with &x in a multi-assignment whose other
// operand holds a sibling call. gc answers 2.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var blankAddrC int

func blankAddrSide() int { blankAddrC++; return blankAddrC }

func unseqBlankAddr() int {
	x := 0
	a := []int{1}
	var y int
	_, y = &x, a[0]+blankAddrSide()
	return y
}

func main() {
	println(unseqBlankAddr())
}
