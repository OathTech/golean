package main

// An out-of-range index into a ZERO-LENGTH array. gc reports index 0
// whatever the index is («index out of range [0] with length 0») on a read
// or a store through the array itself; through a pointer store it reports
// the real index. The nested row is gc's own deviation: its default build
// skips the bounds check on [0][2]int and answers 0 where the spec panics.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var zlThree = 3
var zlNeg = -2

type zlT struct{ z [0]int }

func zlReadLocal() int    { var x [0]int; return x[zlThree] }
func zlReadNegative() int { var x [0]int; return x[zlNeg] }
func zlStoreLocal() int   { var x [0]int; x[zlThree] = 1; return 1 }
func zlIncDecField() int  { var t zlT; t.z[zlThree]++; return 1 }
func zlReadViaPointer() int {
	p := new([0]int)
	return p[zlThree]
}
func zlStoreViaPointer() int {
	p := new([0]int)
	p[zlThree] = 5
	return 1
}
func zlNestedElem() int { var x [0][2]int; return x[zlThree][1] }

func main() {}
