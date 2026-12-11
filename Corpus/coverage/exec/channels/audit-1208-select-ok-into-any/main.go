package main

// BUG-441: a select receive clause assigning its ok result to an
// interface-typed variable. gc boxes the bool and answers 6.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

func selectOkIntoAny() int {
	ch := make(chan int, 1)
	ch <- 5
	var v int
	var ok any
	select {
	case v, ok = <-ch:
	}
	if ok == true {
		return v + 1
	}
	return v
}

func main() {
	println(selectOkIntoAny())
}
