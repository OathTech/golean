package main

// BUG-433: sends on a buffered channel of capacity >= 2 made BEFORE the first
// go statement. The detector is inert while the pool holds one goroutine, so
// its per-channel send count stays 0 while the buffer holds an element, and
// the slot clocks are paired with the wrong sends and receives from then on.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

// Race-FREE: the child's read of x follows its second receive, which takes
// main's second send, which follows main's write of x. `go run -race` is
// green; the answer is 1 on every schedule.
func prespawnBufferedFree() int {
	ch := make(chan int, 2)
	ch <- 1
	x := 0
	done := make(chan struct{})
	go func() {
		<-ch
		<-ch
		_ = x
		close(done)
	}()
	x = 1
	ch <- 2
	<-done
	return x
}

func main() {
	println(prespawnBufferedFree())
}
