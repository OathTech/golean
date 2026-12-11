package main

import "fmt"

// BUG-438: a fmt.Formatter boxed into any by forwarding a multi-value call
// (sink(pair())). gc calls Format and answers FMT.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type fmtBoth struct{}

func (fmtBoth) String() string { return "STR" }
func (fmtBoth) Format(s fmt.State, c rune) { s.Write([]byte("FMT")) }

func fmtPair() (fmtBoth, int) { return fmtBoth{}, 1 }
func fmtSink(a any, _ int) string { return fmt.Sprint(a) }

func formatterTupleBoxing() string { return fmtSink(fmtPair()) }

func main() {
	println(formatterTupleBoxing())
}
