package main

// A bool or string CONSTANT paired with a blank target in a multi-assignment
// whose other operand holds a sibling call. BUG-462's sibling (that entry
// names the address-of operands); an int constant is the working spelling,
// in its own package because the failure here refuses the whole wire.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var bcG = 1

func bcBump() int { bcG++; return bcG }

func bcBool() int   { y := 0; a := []int{5}; _, y = true, a[0]+bcBump(); return y }
func bcString() int { y := 0; a := []int{5}; _, y = "s", a[0]+bcBump(); return y }
func bcDefine() int { a := []int{5}; y, _ := a[0]+bcBump(), "s"; return y }

func main() {}
