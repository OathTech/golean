package main

// A FIELD of a package-level struct variable as the target of a statement
// with a sibling call. The pointer row is the control.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var gfG = 1
var gfK = 1

func gfBump() int { gfG++; return gfG }

type gfT struct{ v, w int }

var gfA, gfB, gfC, gfD gfT

func gfAssign() int   { gfA.v = gfK + gfBump(); return gfA.v }
func gfCompound() int { gfB.v += gfK + gfBump(); return gfB.v }
func gfTuple() int    { gfC.v, gfC.w = gfK, gfBump(); return gfC.v*100 + gfC.w }
func gfViaPointer() int {
	p := &gfD
	p.v = gfK + gfBump()
	return p.v
}

func main() {}
