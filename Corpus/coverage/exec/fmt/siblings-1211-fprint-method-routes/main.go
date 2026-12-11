package main

import (
	"bytes"
	"fmt"
	"strings"
)

// fmt.Fprint of a defined string type that carries a method, by the routes
// BUG-439's entry does not row: an Error method, a *bytes.Buffer writer, a
// generic body.
// Found by the sibling hunt of 2026-12-11 over the external audit's entries (PR #4).

type fpE string

func (e fpE) Error() string { return "err:" + string(e) }

type fpS string

func (s fpS) String() string { return "custom:" + string(s) }

func fpErrorKind() string {
	var b strings.Builder
	fmt.Fprint(&b, fpE("hi"))
	return b.String()
}
func fpBytesBuffer() string {
	var b bytes.Buffer
	fmt.Fprint(&b, fpS("hi"))
	return b.String()
}
func fpShow[T any](x T) string {
	var b strings.Builder
	fmt.Fprint(&b, x)
	return b.String()
}
func fpGenericBody() string { return fpShow(fpS("hi")) }

func main() {}
