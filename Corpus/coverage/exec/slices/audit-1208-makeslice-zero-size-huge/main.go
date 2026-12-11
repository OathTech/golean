package main

// BUG-435: make([]T, n) with a zero-size T and an unsigned n >= 2^63. gc
// raises the recoverable panic «makeslice: len out of range»; the subject
// recovers it and answers 7.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

func makesliceZeroSizeHuge() (r int) {
	defer func() {
		if recover() != nil {
			r = 7
		}
	}()
	var n uint64 = 1 << 63
	_ = make([]struct{}, n)
	return 1
}

func main() {
	println(makesliceZeroSizeHuge())
}
