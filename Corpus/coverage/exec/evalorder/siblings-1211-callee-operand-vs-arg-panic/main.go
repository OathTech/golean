package main

// An ordinary call whose CALLEE (or receiver) operand panics and whose
// non-call argument panics too. gc raises the argument's panic; under defer
// it evaluates the callee first (the controls). BUG-463's ordinary-call
// sibling.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type cpS struct {
	f func(int)
	i cpI
}
type cpI interface{ M(int) }

func cpFuncSliceIndex() int { z := 0; fs := []func(int){}; fs[0](1 / z); return 1 }
func cpFuncFieldNilPtr() int { z := 0; var p *cpS; p.f(1 / z); return 1 }
func cpNilFuncPointer() int { z := 0; var pf *func(int); (*pf)(1 / z); return 1 }
func cpAssertedCallee() int {
	z := 0
	var a any = 3
	a.(func(int))(1 / z)
	return 1
}
func cpIfaceFieldNilPtr() int { z := 0; var p *cpS; p.i.M(1 / z); return 1 }
func cpIfaceSliceIndex() int  { z := 0; is := []cpI{}; is[10].M(1 / z); return 1 }
func cpDeferFuncSliceIndex() int {
	z := 0
	fs := []func(int){}
	defer fs[0](1 / z)
	return 1
}
func cpDeferFuncFieldNilPtr() int {
	z := 0
	var p *cpS
	defer p.f(1 / z)
	return 1
}

func main() {}
