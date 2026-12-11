package main

// An interface method call whose receiver is a LOCAL interface variable and
// whose argument is a call that reassigns it. gc reads the receiver before
// the argument call when every assignment to the local has one non-pointer
// concrete type; for a package-level variable it reads it after (the control).
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type irI interface{ M(int) int }
type irW struct{ n int }

func (w irW) M(int) int { return w.n }

var irG irI = irW{1}

func irSetG() int { irG = irW{2}; return 0 }

func irLocalReassign() int {
	var i irI = irW{1}
	h := func() int { i = irW{2}; return 0 }
	return i.M(h())
}
func irLocalSetNil() int {
	var i irI = irW{1}
	h := func() int { i = nil; return 0 }
	return i.M(h())
}
func irLocalFromNil() int {
	var i irI
	h := func() int { i = irW{2}; return 0 }
	return i.M(h())
}
func irLocalDefine() int {
	var i irI = irW{1}
	h := func() int { i = irW{2}; return 0 }
	x := i.M(h())
	return x
}
func irGlobalControl() int { return irG.M(irSetG()) }

func main() {}
