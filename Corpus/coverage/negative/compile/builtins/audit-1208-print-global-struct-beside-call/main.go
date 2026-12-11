package main

// BUG-444: println of a struct read from a PACKAGE-LEVEL variable beside a
// sibling call. gc rejects it («illegal types for operand: print»); the
// statement is admitted as an unseq graph before the print operand rule
// judges it, so the frontend exports the program.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type printS struct{ X int }

var printG int
var printGS printS

func printBump() int { printG++; return printG }

func main() {
	println(printGS, printBump())
}
