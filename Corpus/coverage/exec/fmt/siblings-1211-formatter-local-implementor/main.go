package main

import "fmt"

// A FUNCTION-LOCAL type that implements fmt.Formatter (by embedding the
// interface, here nil) in a package with NO package-level implementor: the
// frontend's boxing walk is armed by package-scope implementors only. gc
// calls Format, which panics on the nil embedded value, and fmt renders the
// panic. (With a package-level implementor present the walk is armed and
// refuses these by name.)
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type fliE struct{}

func (fliE) Error() string { return "x" }

func fliAny() string {
	type L struct {
		fmt.Formatter
		error
	}
	var a any = L{nil, fliE{}}
	return fmt.Sprint(a)
}
func fliError() string {
	type L struct {
		fmt.Formatter
		error
	}
	var e error = L{nil, fliE{}}
	return fmt.Sprintf("%v", e)
}

func main() {}
