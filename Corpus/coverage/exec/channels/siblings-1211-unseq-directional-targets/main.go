package main

// A private bidirectional channel local stored to a DIRECTIONAL target in a
// statement with a planned target, by the target kinds BUG-454's entry does
// not row (a pointer, a field, a map element, a parameter source). Every row
// is expected red: the failure refuses the whole wire.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var dtG = 0
var dtK = 1

func dtBump() int { dtG++; return dtG }

type dtS struct{ r chan<- int }

func dtDerefTarget() int {
	ch := make(chan int, 1)
	var r chan<- int
	p := &r
	n := 0
	*p, n = ch, dtK+dtBump()
	return n + cap(r)
}
func dtFieldTarget() int {
	ch := make(chan int, 1)
	var s dtS
	n := 0
	s.r, n = ch, dtK+dtBump()
	return n + cap(s.r)
}
func dtMapKeyCall() int {
	ch := make(chan int, 1)
	m := map[int]chan<- int{}
	m[dtK+dtBump()] = ch
	return len(m)
}
func dtParam(c chan int) int {
	a := make([]chan<- int, 2)
	a[dtBump()-dtBump()+1] = c
	return len(a)
}
func dtParamSource() int { return dtParam(make(chan int, 1)) }

func main() {}
