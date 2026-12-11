package main

// BUG-447: a slice converted to a pointer to a DEFINED array type longer
// than the slice. gc raises the recoverable panic «cannot convert slice with
// length 2 to array or pointer to array with length 4»; the subject recovers
// it and answers 7. BUG-161 fixed the undefined-array spelling.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type convA [4]int

func sliceToDefinedArrayPointerShort() (r int) {
	defer func() {
		if recover() != nil {
			r = 7
		}
	}()
	s := []int{1, 2}
	_ = (*convA)(s)
	return 1
}

func main() {
	println(sliceToDefinedArrayPointerShort())
}
