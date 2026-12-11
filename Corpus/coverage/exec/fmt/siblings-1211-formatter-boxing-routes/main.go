package main

import "fmt"

// A fmt.Formatter implementor boxed into an interface by a route the
// frontend's boxing walk does not see: an ELIDED &T{...} element literal and
// an operand whose type is a TYPE PARAMETER with a core type. gc calls
// Format on each. BUG-438's siblings.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type fbF struct{}

func (fbF) String() string             { return "STR" }
func (fbF) Format(s fmt.State, c rune) { s.Write([]byte("FMT")) }

type fbS struct{ A any }
type fbAS [1]any
func fbElidedSlice() string { xs := []*fbS{{A: fbF{}}}; return fmt.Sprint(xs[0].A) }
func fbElidedMap() string {
	m := map[string]*fbS{"a": {fbF{}}}
	return fmt.Sprint(m["a"].A)
}
func fbElidedArray() string { xs := []*fbAS{{fbF{}}}; return fmt.Sprint(xs[0][0]) }

func fbLast[L ~[]fbF](s L) any {
	var a any
	for _, a = range s {
	}
	return a
}
func fbTypeParamRange() string { return fmt.Sprint(fbLast([]fbF{{}})) }

func fbPut[M ~map[any]int](m M) { m[fbF{}]++ }
func fbTypeParamMapIndex() string {
	m := map[any]int{}
	fbPut(m)
	for k := range m {
		return fmt.Sprint(k)
	}
	return ""
}

func main() {}
