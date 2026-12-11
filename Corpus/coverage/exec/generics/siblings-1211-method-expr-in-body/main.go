package main

// The method expression T.M inside a generic body at a pointer-receiver
// instantiation, by the spellings BUG-455's entry does not row. The value
// receiver row is the control.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type mbGetter interface{ Get() int }
type mbSetter interface{ Set(int) }
type mbS struct{ v int }
type mbV struct{ v int }

func (s *mbS) Get() int  { return s.v }
func (s *mbS) Set(n int) { s.v = n }
func (v mbV) Get() int   { return v.v }

func mbDirect[T mbGetter](x T) int { return T.Get(x) }
func mbDefer[T mbSetter](x T)      { defer T.Set(x, 7) }
func mbBound[T mbGetter](x T) int  { fn := T.Get; return fn(x) }

func mbDirectCall() int { return mbDirect(&mbS{42}) }
func mbDeferred() int {
	s := &mbS{1}
	mbDefer(s)
	return s.v
}
func mbValueControl() int { return mbBound(mbV{42}) }

func main() {}
