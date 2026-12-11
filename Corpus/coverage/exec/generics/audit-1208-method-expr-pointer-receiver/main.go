package main

// BUG-455: the method expression T.Get in a generic body, T instantiated at
// *meS whose Get has a pointer receiver. gc answers 42.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type meGetter interface{ Get() int }
type meS struct{ v int }

func (s *meS) Get() int { return s.v }

func meCall[T meGetter](x T) int { fn := T.Get; return fn(x) }

func methodExprPointerReceiver() int { return meCall(&meS{42}) }

func main() {
	println(methodExprPointerReceiver())
}
