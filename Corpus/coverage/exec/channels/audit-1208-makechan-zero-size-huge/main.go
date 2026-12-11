package main

// BUG-434: make(chan T, n) with a zero-size T and an unsigned n >= 2^63. gc
// raises the recoverable panic «makechan: size out of range»; the subject
// recovers it and answers 7. The machine's size check multiplies by the
// element size (0), never sees the wrapped count, and answers cap(ch).
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

func makechanZeroSizeHuge() (r int) {
	defer func() {
		if recover() != nil {
			r = 7
		}
	}()
	var n uint64 = 1 << 63
	ch := make(chan struct{}, n)
	return cap(ch)
}

func main() {
	println(makechanZeroSizeHuge())
}
