package main

// The working spelling beside siblings-1211-unseq-blank-const: an int
// constant paired with the blank target.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var bicG = 1

func bicBump() int { bicG++; return bicG }

func bicInt() int { y := 0; a := []int{5}; _, y = 7, a[0]+bicBump(); return y }

func main() {}
