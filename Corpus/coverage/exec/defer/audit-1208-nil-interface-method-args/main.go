package main

// BUG-463: defer i.M(1 / z) on a nil interface. gc evaluates the argument
// before it checks the receiver, so the panic is the division's.
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type deferI interface{ M(int) }

func deferNilInterfaceMethodArgs() int {
	var i deferI
	z := 0
	defer i.M(1 / z)
	return 1
}

func main() {
	println(deferNilInterfaceMethodArgs())
}
