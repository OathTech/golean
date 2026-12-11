package main

// BUG-483: a slice literal whose element TYPE is a pointer type (`[]*S{…}`),
// nested in a literal that holds calls: the frontend's panicking-payload
// scan reports the `*` of the type as a dereference and quarantines the
// function. The same program with the type spelled through an alias lowers
// (the control). Found by the raft upstream-tests lane, 2026-12-11
// (docs/2026-12-11_raft-upstream-tests.md, R2); minimised there.

type plS struct{ a int }
type plPS = *plS
type plC struct {
	name string
	ss   []*plS
}
type plCA struct {
	name string
	ss   []plPS
}

func plMk(n int) int { return n }

func plPointerElem() int {
	cases := []plC{{name: "a", ss: []*plS{{a: plMk(4)}}}, {name: "b", ss: []*plS{{a: plMk(5)}}}}
	return cases[0].ss[0].a + cases[1].ss[0].a
}
func plAliasControl() int {
	cases := []plCA{{name: "a", ss: []plPS{{a: plMk(4)}}}, {name: "b", ss: []plPS{{a: plMk(5)}}}}
	return cases[0].ss[0].a + cases[1].ss[0].a
}

func main() {}
