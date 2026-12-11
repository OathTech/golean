package main

// In a function containing goto, a declaration made by each DECLARING
// statement form must reach the function's hoisted cell and be readable in a
// later segment. BUG-436 rows two forms; these are the others. The constant
// row is the control (the form the older goto rows use).
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

var gdG = 10
var gdM = map[int]int{20: 5}

type gdT struct{ a, b int }

func gdF() int { return 20 }

func gdCommaOkRecv() int {
	c := make(chan int, 1)
	c <- 42
	v, ok := <-c
	goto L
L:
	if ok {
		return v
	}
	return -1
}
func gdVarRecv() int {
	c := make(chan int, 1)
	c <- 42
	var v, ok = <-c
	goto L
L:
	if ok {
		return v
	}
	return -1
}
func gdFuncLiteral() int {
	h := func() int {
		c := make(chan int, 1)
		c <- 42
		v := <-c
		goto L
	L:
		return v
	}
	return h()
}
func gdTupleDefine() int {
	x, y := gdG+gdF(), 3
	goto L
L:
	return x + y
}
func gdCommaOkMap() int {
	v, ok := gdM[gdF()]
	goto L
L:
	if ok {
		return v
	}
	return -1
}
func gdMin() int {
	x := min(gdF(), gdG)
	goto L
L:
	return x
}
func gdShortCircuit() int {
	a := gdG > 50 || gdF() > 0
	goto L
L:
	if a {
		return 1
	}
	return 0
}
func gdSliceLiteral() int {
	s := []int{gdF(), gdG, gdF()}
	goto L
L:
	return s[1]
}
func gdAppend() int {
	s := []int{1}
	x := append(s, gdF(), gdG)
	goto L
L:
	return x[2]
}
func gdAddrLiteral() int {
	p := &gdT{gdF(), gdG}
	goto L
L:
	return p.a + p.b
}
func gdConstControl() int {
	x := 7
	goto L
L:
	return x
}

func main() {}
