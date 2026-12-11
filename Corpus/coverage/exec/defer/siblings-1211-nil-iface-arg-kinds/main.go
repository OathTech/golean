package main

// defer i.M(arg) on a nil interface where the argument panics by a kind
// other than division, and through an embedded nil interface. gc evaluates
// the argument first. BUG-463 rows the division only.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type dkI interface{ M(int) }
type dkEI struct{ dkI }

func dkIndexArg() int {
	var i dkI
	s := []int{}
	big := 9
	defer i.M(s[big])
	return 1
}
func dkAssertArg() int {
	var i dkI
	var a any = "s"
	defer i.M(a.(int))
	return 1
}
func dkEmbedded() int {
	var e dkEI
	z := 0
	defer e.M(1 / z)
	return 1
}

func main() {}
