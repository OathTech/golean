package main

import "fmt"

// A nil pointer whose Error or String method panics with a plain value,
// held in an INTERFACE and formatted on the static route. fmt's catchPanic
// prints «<nil>» for a nil receiver whatever the panic's value. BUG-437's
// site reached without the dynamic shim.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type nrPE struct{ n int }

func (p *nrPE) Error() string { panic("boom") }

type nrPS struct{ n int }

func (p *nrPS) String() string { panic("boom") }

func nrErrorV() string     { var p *nrPE; var e error = p; return fmt.Sprintf("%v", e) }
func nrErrorVerbs() string { var p *nrPE; var e error = p; return fmt.Sprintf("%s|%q|%x", e, e, e) }
func nrErrorf() string     { var p *nrPE; var e error = p; return fmt.Errorf("w: %v", e).Error() }
func nrStringerSprint() string {
	var p *nrPS
	var s fmt.Stringer = p
	return fmt.Sprint(s)
}

func main() {}
