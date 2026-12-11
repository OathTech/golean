package main

import "fmt"

// BUG-442: %v over a struct with two blank fields of different types.
// gc prints «{0  1}».
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type blankTwo struct {
	_ int
	_ string
	A int
}

func blankFieldsComposite() string { return fmt.Sprintf("%v", blankTwo{0, "", 1}) }

func main() {
	println(blankFieldsComposite())
}
