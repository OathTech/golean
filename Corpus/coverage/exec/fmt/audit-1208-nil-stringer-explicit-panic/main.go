package main

import "fmt"

// BUG-437: a nil pointer receiver whose String method panics with a plain
// value. fmt's catchPanic prints «<nil>» for a nil receiver whatever the
// panic's value is.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type nilStr struct{ s string }

func (t *nilStr) String() string { panic("boom") }

func nilStringerExplicitPanic() string {
	var p *nilStr
	return fmt.Sprint(p)
}

func main() {
	println(nilStringerExplicitPanic())
}
