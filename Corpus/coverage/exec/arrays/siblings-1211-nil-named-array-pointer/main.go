package main

// len, cap and default-high slicing of a nil pointer to a NAMED array type,
// with the name at each level. BUG-446's site, wider than its entry. The
// unnamed rows are the controls.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type npA [3]int
type npPA *npA
type npPAL = *npA
type npAA npA
type npG[T any] [3]T
type npT struct{ p *npA }

func npDefinedPtr() npPA   { return nil }
func npAliasPtr() npPAL    { return nil }
func npDefOfDef() *npAA    { return nil }
func npGeneric() *npG[int] { return nil }
func npUnnamed() *[3]int   { return nil }
func npStruct() npT        { return npT{} }

func npLenDefinedPointer() int   { return len(npDefinedPtr()) }
func npLenAliasPointer() int     { return len(npAliasPtr()) }
func npLenDefinedOfDefined() int { return len(npDefOfDef()) }
func npLenGenericArray() int     { return cap(npGeneric()) }
func npLenFieldOfCall() int      { return len(npStruct().p) }
func npLenRecvOperand() int {
	ch := make(chan *npA, 1)
	ch <- nil
	return len(<-ch)
}
func npLenUnnamedControl() int { return len(npUnnamed()) }
func npSliceDefaultHigh() int  { var t npT; s := t.p[:]; return len(s) }
func npSliceLowOnly() int      { var t npT; s := t.p[1:]; return len(s) }
func npSliceExplicitHigh() int { var t npT; s := t.p[:2]; return len(s) }

func main() {}
