package main

// make([]T, len, cap) with a zero-size T and one operand >= 2^63: which
// operand gc's panic names. BUG-435's site.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

func mzLenBigCapSmall() int { var n uint64 = 1 << 63; _ = make([]struct{}, n, 5); return 1 }
func mzLenSmallCapBig() int { var n uint64 = 1 << 63; _ = make([]struct{}, 5, n); return 1 }
func mzZeroLenArrayElem() int { var n uint64 = 1 << 63; _ = make([][0]int, n); return 1 }

func main() {}
