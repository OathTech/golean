package main

// BUG-433's wider forms: traffic on a buffered channel of capacity >= 2
// BEFORE the first go statement leaves the detector's per-channel counters
// behind the buffer, in both directions.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

// Race-FREE, and the machine's whole set is {race}: a capacity-2 channel
// pre-filled with one element is a mutex (go_mem: the k-th receive is
// synchronized before the (k+C)-th send completes, C - held = 1 slot).
// gc answers 2; go run -race is green.
func psSemaphorePrefilled() int {
	sem := make(chan int, 2)
	sem <- 0
	x := 0
	d := make(chan bool)
	go func() { sem <- 1; x++; <-sem; d <- true }()
	sem <- 1
	x++
	<-sem
	<-d
	return x
}

// Race-free: the pre-spawn send made through a select.
func psSelectSend() int {
	ch := make(chan int, 2)
	select {
	case ch <- 1:
	default:
	}
	x := 0
	done := make(chan struct{})
	go func() { <-ch; <-ch; _ = x; close(done) }()
	x = 1
	ch <- 2
	<-done
	return x
}

// Race-free: capacity 3, two sends and one receive before the spawn.
func psCap3() int {
	ch := make(chan int, 3)
	ch <- 1
	ch <- 2
	<-ch
	x := 0
	d := make(chan struct{})
	go func() { <-ch; <-ch; _ = x; close(d) }()
	x = 1
	ch <- 3
	<-d
	return x
}

// Control, race-free: a pre-spawn send and receive leave both counters
// congruent to the buffer, so the pairing is right.
func psEmptiedControl() int {
	ch := make(chan int, 2)
	ch <- 1
	<-ch
	x := 0
	d := make(chan struct{})
	go func() { <-ch; <-ch; _ = x; close(d) }()
	ch <- 2
	x = 1
	ch <- 3
	<-d
	return x
}

func main() {}
