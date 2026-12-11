package main

// BUG-433 entered through package initialization: init() sends once on a
// package-level channel of capacity 2, and the program is race-free.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var piCh = make(chan int, 2)
var piX int

func init() {
	piCh <- 1
}

func piInitSend() int {
	done := make(chan struct{})
	go func() { <-piCh; <-piCh; _ = piX; close(done) }()
	piX = 1
	piCh <- 2
	<-done
	return piX
}

func main() {}
