package main

import (
	"fmt"
	"strings"
)

// BUG-439: fmt.Fprint of a defined string type carrying a String method.
// gc calls the method and writes «custom:hi».
// Entered from the external audit of 2026-12-08 (PR #4), replayed 2026-12-11.

type fpS string

func (s fpS) String() string { return "custom:" + string(s) }

func fprintNamedStringStringer() string {
	var b strings.Builder
	fmt.Fprint(&b, fpS("hi"))
	return b.String()
}

func main() {
	println(fprintNamedStringStringer())
}
