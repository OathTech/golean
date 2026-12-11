package main

// BUG-436: in a function containing goto, a declaration made by a channel
// receive (v := <-ch) or by a statement lowered as an unseq graph
// (x := g + f()) must reach the function's hoisted cell. gc answers 42 and 30.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

var gotoG = 10

func gotoF() int { return 20 }

func gotoDeclareChanRecv() int {
	ch := make(chan int, 1)
	ch <- 42
	v := <-ch
	goto L
L:
	return v
}

func gotoDeclareUnseq() int {
	x := gotoG + gotoF()
	goto L
L:
	return x
}

func main() {
	println(gotoDeclareChanRecv(), gotoDeclareUnseq())
}
