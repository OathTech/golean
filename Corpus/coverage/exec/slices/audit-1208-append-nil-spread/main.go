package main

// BUG-449: append(s, nil...) — legal Go, the spread operand an untyped nil.
// gc answers 2.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

func appendNilSpread() int {
	s := []int{1, 2}
	s = append(s, nil...)
	return len(s)
}

func main() {
	println(appendNilSpread())
}
