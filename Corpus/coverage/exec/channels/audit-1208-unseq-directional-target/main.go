package main

// BUG-454: a bidirectional channel local assigned to an element of a
// []chan<- int whose index holds a sibling call. gc answers 2.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var dirTgtG = 0

func dirTgtF() int { return 1 }

func unseqDirectionalTarget() int {
	ch := make(chan int, 1)
	a := make([]chan<- int, 2)
	a[dirTgtG+dirTgtF()] = ch
	return len(a)
}

func main() {
	println(unseqDirectionalTarget())
}
