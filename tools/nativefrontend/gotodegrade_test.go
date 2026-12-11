package main

// Unit pins for BUG-436 (lane fix/bug-436-goto-declares, 2026-12-11): the
// goto restructuring's declaration degrade (gotodegrade.go).
//
//   - the KIND TABLE is held against the decoder (GoLean/NativeToIR.lean:
//     the arms of `decodeStmt`, `nestedStmtKeys`, the occurrence-body arms
//     of `decodeUnseq`) and against the emitter's own `"stmt"` literals, so
//     a wire statement kind cannot be added on either side without a
//     decision in wireStmtNestedKeys;
//   - every declaring statement form of a goto function reaches its hoisted
//     cell: no source-level declaration is left in a segment's own scope,
//     and the inner scopes keep theirs;
//   - the refusals: an unknown statement kind (at the top level and inside
//     another statement's material), a declaration the hoist did not
//     collect, and the shapes the walk cannot see into — each by name.

import (
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"testing"
)

const decoderPath = "../../GoLean/NativeToIR.lean"

// leanSection returns the lines of the decoder from the first line with
// prefix `from` up to (excluding) the first later line with prefix `to`.
func leanSection(t *testing.T, lines []string, from, to string) []string {
	t.Helper()
	start := -1
	for i, l := range lines {
		if start < 0 {
			if strings.HasPrefix(l, from) {
				start = i
			}
			continue
		}
		if strings.HasPrefix(l, to) {
			return lines[start:i]
		}
	}
	t.Fatalf("%s: no section from %q to %q — the decoder's shape changed; re-anchor this test and re-decide wireStmtNestedKeys", decoderPath, from, to)
	return nil
}

var leanQuoted = regexp.MustCompile(`"([^"]*)"`)

func gotoSortedKeys[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func TestGotoDegradeKindTableMatchesDecoder(t *testing.T) {
	raw, err := os.ReadFile(decoderPath)
	if err != nil {
		t.Fatalf("the decoder is the authority on the wire's statement kinds and cannot be read: %v", err)
	}
	lines := strings.Split(string(raw), "\n")

	// 1. The statement kinds: the arms of decodeStmt's dispatch.
	stmtArms := map[string]bool{}
	for _, l := range leanSection(t, lines, "partial def decodeStmt ", `  | other => fail s!"unsupported statement`) {
		if !strings.HasPrefix(l, `  | "`) {
			continue
		}
		head, _, ok := strings.Cut(l, "=>")
		if !ok {
			t.Fatalf("decodeStmt arm without `=>`: %q", l)
		}
		for _, m := range leanQuoted.FindAllStringSubmatch(head, -1) {
			stmtArms[m[1]] = true
		}
	}
	if len(stmtArms) < 30 {
		t.Fatalf("parsed only %d decodeStmt arms (%v) — the parse is broken", len(stmtArms), gotoSortedKeys(stmtArms))
	}
	if got, want := gotoSortedKeys(wireStmtNestedKeys), gotoSortedKeys(stmtArms); !reflect.DeepEqual(got, want) {
		t.Errorf("wireStmtNestedKeys's kinds differ from the decoder's statement arms — decide the new kind's nested-scope keys in gotodegrade.go\n table:   %v\n decoder: %v", got, want)
	}

	// 2. The nested-scope keys: nestedStmtKeys, arm by arm.
	nested := map[string][]string{}
	sec := leanSection(t, lines, "private def nestedStmtKeys ", "  | _ => []")
	for _, l := range sec[1:] {
		head, body, ok := strings.Cut(l, "=>")
		if !ok || !strings.HasPrefix(l, `  | "`) {
			t.Fatalf("nestedStmtKeys line that is not an arm: %q", l)
		}
		keys := []string{}
		for _, m := range leanQuoted.FindAllStringSubmatch(body, -1) {
			keys = append(keys, m[1])
		}
		for _, m := range leanQuoted.FindAllStringSubmatch(head, -1) {
			nested[m[1]] = keys
		}
	}
	ours := map[string][]string{}
	for k, v := range wireStmtNestedKeys {
		if v != nil {
			ours[k] = v
		}
	}
	if len(nested) == 0 || !reflect.DeepEqual(ours, nested) {
		t.Errorf("wireStmtNestedKeys's nested-scope keys differ from the decoder's nestedStmtKeys\n table:   %v\n decoder: %v", ours, nested)
	}

	// 3. The occurrence bodies of an unseq graph (`allocate`, `wide`): the
	// `stmt` tags that are admitted there and are not statements.
	bodyArm := regexp.MustCompile(`^\s+\| "([a-z-]+)" => do$`)
	bodyKinds := map[string]bool{}
	blocks := 0
	in := false
	for _, l := range leanSection(t, lines, "partial def decodeUnseq ", "partial def decodeVar ") {
		switch {
		case strings.Contains(l, "let spec ← match tag with"):
			in = true
			blocks++
		case in && strings.HasPrefix(strings.TrimSpace(l), "| other =>"):
			in = false
		case in:
			if m := bodyArm.FindStringSubmatch(l); m != nil {
				bodyKinds[m[1]] = true
			}
		}
	}
	if blocks != 2 || in {
		t.Fatalf("decodeUnseq: found %d occurrence-body dispatches (want 2: allocate, wide; open=%v) — the decoder's shape changed; re-anchor this test", blocks, in)
	}
	for _, k := range []string{"new", "slice-lit", "append", "map-lookup"} {
		if !bodyKinds[k] {
			t.Fatalf("decodeUnseq: occurrence-body kind %q not parsed (got %v) — the parse is broken", k, gotoSortedKeys(bodyKinds))
		}
	}
	bodyOnly := map[string]bool{}
	for k := range bodyKinds {
		if !stmtArms[k] {
			bodyOnly[k] = true
		}
	}
	if !reflect.DeepEqual(gotoSortedKeys(bodyOnly), gotoSortedKeys(wireUnseqBodyOnlyKinds)) {
		t.Errorf("wireUnseqBodyOnlyKinds differs from the decoder's occurrence-body kinds that are not statements\n table:   %v\n decoder: %v", gotoSortedKeys(wireUnseqBodyOnlyKinds), gotoSortedKeys(bodyOnly))
	}
}

// Every `"stmt": "<kind>"` the emitter spells is a kind the degrade has a
// rule for (a kind built from a non-literal would escape this scan; the
// pass's own refusal is what catches that one, at export).
func TestGotoDegradeCoversEmitterStmtLiterals(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	lit := regexp.MustCompile(`"stmt":\s*"([^"]*)"`)
	seen := map[string]bool{}
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") {
			continue
		}
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range lit.FindAllStringSubmatch(string(src), -1) {
			seen[m[1]] = true
			if _, ok := wireStmtNestedKeys[m[1]]; !ok && !wireUnseqBodyOnlyKinds[m[1]] {
				t.Errorf("%s emits statement kind %q, which has no rule in wireStmtNestedKeys (gotodegrade.go)", f, m[1])
			}
		}
	}
	if len(seen) < 30 {
		t.Fatalf("scanned only %d statement kinds (%v) — the scan is broken", len(seen), gotoSortedKeys(seen))
	}
}

const gotoDeclSrc = `package main

var g = 10
var gm = map[int]int{20: 5}

type T struct{ a, b int }

func f() int { return 20 }
func two() (int, int) { return 3, 4 }
func box() any { return 7 }

func recvOne() int { c := make(chan int, 1); c <- 42; v := <-c; goto L; L: return v }
func recvOk() int { c := make(chan int, 1); c <- 42; v, ok := <-c; goto L; L: if ok { return v }; return -1 }
func recvVar() int { c := make(chan int, 1); c <- 42; var v, ok = <-c; goto L; L: if ok { return v }; return -1 }
func recvBlank() bool { c := make(chan int, 1); c <- 42; _, ok := <-c; goto L; L: return ok }
func recvLit() int {
	h := func() int { c := make(chan int, 1); c <- 42; v := <-c; goto L; L: return v }
	return h()
}
func unseqOne() int { x := g + f(); goto L; L: return x }
func unseqTuple() int { x, y := g+f(), 3; goto L; L: return x + y }
func unseqMapOk() int { v, ok := gm[f()]; goto L; L: if ok { return v }; return -1 }
func unseqMin() int { x := min(f(), g); goto L; L: return x }
func unseqShort() bool { a := g > 50 || f() > 0; goto L; L: return a }
func unseqSliceLit() int { s := []int{f(), g, f()}; goto L; L: return s[1] }
func unseqAppend() int { s := []int{1}; x := append(s, f(), g); goto L; L: return x[2] }
func unseqAddrLit() int { p := &T{f(), g}; goto L; L: return p.a + p.b }
func unseqMapLit() int { m := map[int]int{f(): g}; goto L; L: return m[20] }
func assertOk() int { v, ok := box().(int); goto L; L: if ok { return v }; return -1 }
func callTuple() int { a, b := two(); goto L; L: return a + b }
func varGroup() int {
	var (
		x = f()
		y = x + g
	)
	goto L
L:
	return x + y
}
func varBlank() int { var _ = f(); x := 1; goto L; L: return x }
func constant() int { x := 7; goto L; L: return x }
func inner() int {
	x := g
	if y := f(); y > 0 {
		x := y + 1
		_ = x
	}
	for i := 0; i < 2; i++ {
		z := i
		_ = z
	}
	c := make(chan int, 1)
	c <- 1
	select {
	case w := <-c:
		_ = w
	}
	goto L
L:
	return x
}

func main() {}
`

// gotoSegments returns the statement lists of a function's dispatch
// segments (`if $pc <= i { … }`), found through the `$goto` label.
func gotoSegments(t *testing.T, fn map[string]any) [][]any {
	t.Helper()
	var loop map[string]any
	var find func(n any)
	find = func(n any) {
		switch v := n.(type) {
		case map[string]any:
			if l, _ := v["label"].(string); v["stmt"] == "labeled" && strings.HasPrefix(l, "$goto") {
				loop = v
				return
			}
			for _, c := range v {
				find(c)
			}
		case []any:
			for _, c := range v {
				find(c)
			}
		}
	}
	find(fn["body"])
	if loop == nil {
		t.Fatalf("%v: no $goto dispatch loop", fn["name"])
	}
	dispatch := loop["body"].(map[string]any)["body"].(map[string]any)["body"].([]any)
	segs := [][]any{}
	for _, d := range dispatch {
		dm := d.(map[string]any)
		if dm["stmt"] != "if" {
			continue
		}
		segs = append(segs, dm["then"].(map[string]any)["body"].([]any))
	}
	return segs
}

// The test's own reading of "a declaration in the segment's scope",
// written independently of the pass: every declare target and var
// statement outside the scoping statements' nested keys.
var testNestedKeys = map[string][]string{
	"block": {"body"}, "breakable": {"body"}, "labeled": {"body"},
	"if":     {"init", "then", "else"},
	"for":    {"init", "post", "condPre", "body"},
	"range":  {"body"},
	"select": {"clauses", "default"},
}

func segmentScopeDeclares(n any, inner bool, own, nested *[]string) {
	add := func(id string) {
		if inner {
			*nested = append(*nested, id)
		} else {
			*own = append(*own, id)
		}
	}
	switch v := n.(type) {
	case map[string]any:
		if v["target"] == "declare" {
			add(v["id"].(string))
		}
		if v["stmt"] == "var" {
			for _, d := range v["decls"].([]any) {
				add(d.(map[string]any)["id"].(string))
			}
		}
		kind, _ := v["stmt"].(string)
		for k, c := range v {
			in := inner
			for _, nk := range testNestedKeys[kind] {
				if k == nk {
					in = true
				}
			}
			segmentScopeDeclares(c, in, own, nested)
		}
	case []any:
		for _, c := range v {
			segmentScopeDeclares(c, inner, own, nested)
		}
	}
}

func TestGotoDeclaresReachHoistedCells(t *testing.T) {
	program, err := emitSource(t, gotoDeclSrc)
	if err != nil {
		t.Fatalf("export refused: %v", err)
	}
	// name → the source names that must stay declared in INNER scopes.
	want := map[string][]string{
		"recvOne": nil, "recvOk": nil, "recvVar": nil, "recvBlank": nil, "recvLit$lit0": nil,
		"unseqOne": nil, "unseqTuple": nil, "unseqMapOk": nil, "unseqMin": nil, "unseqShort": nil,
		"unseqSliceLit": nil, "unseqAppend": nil, "unseqAddrLit": nil, "unseqMapLit": nil,
		"assertOk": nil, "callTuple": nil, "varGroup": nil, "constant": nil,
		"varBlank": {"_"}, // the blank declaration, kept in its conversion block
		"inner":    {"i", "w", "x", "y", "z"},
	}
	seen := map[string]bool{}
	for _, f := range program["funcs"].([]any) {
		fn := f.(map[string]any)
		name, _ := fn["name"].(string)
		inner, tracked := want[name]
		if !tracked {
			continue
		}
		seen[name] = true
		var own, nested []string
		for _, seg := range gotoSegments(t, fn) {
			segmentScopeDeclares(seg, false, &own, &nested)
		}
		for _, id := range own {
			// `$` temporaries live and die inside one sweep; the blank
			// declaration keeps its declaration (it has no cell).
			if !strings.HasPrefix(id, "$") && id != "_" {
				t.Errorf("%s: source variable %s is still DECLARED in a segment's own scope — it shadows the hoisted cell (BUG-436)", name, id)
			}
		}
		src := []string{}
		for _, id := range nested {
			if !strings.HasPrefix(id, "$") {
				src = append(src, id)
			}
		}
		sort.Strings(src)
		if !reflect.DeepEqual(src, append([]string{}, inner...)) {
			t.Errorf("%s: inner-scope declarations = %v, want %v (an inner scope re-declares with its block)", name, src, inner)
		}
	}
	for name := range want {
		if !seen[name] {
			t.Errorf("function %s not found in the wire", name)
		}
	}
}

func declT(id string) map[string]any {
	return map[string]any{"target": "declare", "id": id, "type": map[string]any{"kind": "int", "int": "int"}, "local": 0}
}

func TestGotoDegradeShapes(t *testing.T) {
	hoisted := map[string]bool{"x": true, "ok": true}
	intLit := map[string]any{"expr": "int", "value": "1"}
	isVar := func(n any, id string) bool {
		m, ok := n.(map[string]any)
		return ok && m["target"] == "var" && m["id"] == id
	}
	// chan-recv: the `targets` list.
	out, err := degradeGotoDeclares([]any{map[string]any{"stmt": "chan-recv",
		"targets": []any{declT("x"), declT("ok")}, "ch": intLit}}, hoisted)
	if err != nil {
		t.Fatal(err)
	}
	tg := out[0].(map[string]any)["targets"].([]any)
	if !isVar(tg[0], "x") || !isVar(tg[1], "ok") {
		t.Errorf("chan-recv targets not degraded: %v", tg)
	}
	// unseq: the `then` completion; an occurrence body is walked, its `$`
	// binder and the `$` temp keep their spelling.
	out, err = degradeGotoDeclares([]any{map[string]any{"stmt": "unseq",
		"cells": []any{map[string]any{"id": "$u1"}},
		"occs": []any{map[string]any{"kind": "wide", "name": "w0", "binds": []string{"$u1", "$u2"},
			"wide": map[string]any{"stmt": "map-lookup", "base": intLit, "index": intLit}}},
		"stores": []any{},
		"then": map[string]any{"stmt": "assign", "define": true,
			"lhs": []any{declT("x"), declT("$c9")}, "rhs": []any{intLit, intLit}}}}, hoisted)
	if err != nil {
		t.Fatal(err)
	}
	lhs := out[0].(map[string]any)["then"].(map[string]any)["lhs"].([]any)
	if !isVar(lhs[0], "x") {
		t.Errorf("unseq.then declare not degraded: %v", lhs[0])
	}
	if m := lhs[1].(map[string]any); m["target"] != "declare" || m["id"] != "$c9" {
		t.Errorf("a `$` temporary lost its declaration: %v", m)
	}
	// The single-key forms the pass always handled.
	out, err = degradeGotoDeclares([]any{
		map[string]any{"stmt": "type-assert", "target": declT("x"), "okTarget": declT("ok"), "expr": intLit},
		map[string]any{"stmt": "make-slice", "target": declT("x"), "len": intLit},
		map[string]any{"stmt": "var", "decls": []any{
			map[string]any{"id": "x", "type": "T", "local": 3},
			map[string]any{"id": "_", "type": "T", "init": intLit}}},
	}, hoisted)
	if err != nil {
		t.Fatal(err)
	}
	if ta := out[0].(map[string]any); !isVar(ta["target"], "x") || !isVar(ta["okTarget"], "ok") {
		t.Errorf("type-assert targets not degraded: %v", ta)
	}
	if !isVar(out[1].(map[string]any)["target"], "x") {
		t.Errorf("make-slice target not degraded: %v", out[1])
	}
	conv := out[2].(map[string]any)
	body, _ := conv["body"].([]any)
	if conv["stmt"] != "block" || len(body) != 2 {
		t.Fatalf("var statement conversion: %v", conv)
	}
	if a := body[0].(map[string]any); a["stmt"] != "assign" || !isVar(a["lhs"].([]any)[0], "x") ||
		a["rhs"].([]any)[0].(map[string]any)["expr"] != "default" {
		t.Errorf("`var x T` is not a zero assignment to the hoisted cell: %v", a)
	}
	if b := body[1].(map[string]any); b["stmt"] != "var" {
		t.Errorf("the blank declaration lost its declaration: %v", b)
	}
	// An inner scope keeps its declarations, whatever it declares.
	out, err = degradeGotoDeclares([]any{map[string]any{"stmt": "if", "cond": intLit,
		"init": map[string]any{"stmt": "assign", "lhs": []any{declT("y")}, "rhs": []any{intLit}},
		"then": map[string]any{"stmt": "block", "body": []any{
			map[string]any{"stmt": "chan-recv", "targets": []any{declT("x")}, "ch": intLit}}}}}, hoisted)
	if err != nil {
		t.Fatal(err)
	}
	ifn := out[0].(map[string]any)
	if ifn["init"].(map[string]any)["lhs"].([]any)[0].(map[string]any)["target"] != "declare" ||
		ifn["then"].(map[string]any)["body"].([]any)[0].(map[string]any)["targets"].([]any)[0].(map[string]any)["target"] != "declare" {
		t.Errorf("an inner scope's declaration was degraded: %v", ifn)
	}
}

func TestGotoDegradeRefusesByName(t *testing.T) {
	hoisted := map[string]bool{"x": true}
	intLit := map[string]any{"expr": "int", "value": "1"}
	cases := []struct {
		name string
		stmt any
		want string
	}{
		{"unknown statement kind at the top level",
			map[string]any{"stmt": "frobnicate", "targets": []any{declT("x")}},
			`statement kind "frobnicate" has no declaration-degrade rule`},
		{"unknown statement kind inside another statement",
			map[string]any{"stmt": "unseq", "cells": []any{}, "occs": []any{}, "stores": []any{},
				"then": map[string]any{"stmt": "frobnicate", "lhs": []any{declT("x")}}},
			`statement kind "frobnicate" has no declaration-degrade rule`},
		{"unknown kind in an occurrence body",
			map[string]any{"stmt": "unseq", "cells": []any{}, "stores": []any{}, "then": emptyBlock(),
				"occs": []any{map[string]any{"kind": "wide", "wide": map[string]any{"stmt": "zap"}}}},
			`statement kind "zap" has no declaration-degrade rule`},
		{"an occurrence-body kind as a top-level statement",
			map[string]any{"stmt": "map-lookup", "base": intLit},
			`statement kind "map-lookup" has no declaration-degrade rule`},
		{"a declaration the hoist did not collect",
			map[string]any{"stmt": "assign", "lhs": []any{declT("stray")}, "rhs": []any{intLit}},
			"declares stray, which the hoist did not collect"},
		{"a var declaration the hoist did not collect",
			map[string]any{"stmt": "var", "decls": []any{map[string]any{"id": "stray", "type": "T"}}},
			"declares stray, which the hoist did not collect"},
		{"a var statement inside another statement",
			map[string]any{"stmt": "unseq", "cells": []any{}, "occs": []any{}, "stores": []any{},
				"then": map[string]any{"stmt": "var", "decls": []any{map[string]any{"id": "x", "type": "T"}}}},
			"a var statement inside another statement's own material"},
		{"a statement that is not an object", "break", "a segment statement of wire shape string"},
		{"a non-string stmt tag", map[string]any{"stmt": 7}, "stmt tag is int, not a string"},
		{"a var statement without decls", map[string]any{"stmt": "var"}, "a var statement without a decls list"},
		{"a declare target without an id",
			map[string]any{"stmt": "assign", "lhs": []any{map[string]any{"target": "declare"}}, "rhs": []any{intLit}},
			"a declare target without a string id"},
		{"a Go value the walk cannot see into",
			map[string]any{"stmt": "assign", "lhs": []any{declT("x")}, "rhs": struct{ hidden any }{declT("x")}},
			"the declaration degrade cannot walk"},
	}
	for _, c := range cases {
		_, err := degradeGotoDeclares([]any{c.stmt}, hoisted)
		if err == nil {
			t.Errorf("%s: accepted; want a refusal naming %q", c.name, c.want)
			continue
		}
		if _, isUnsup := err.(unsupported); !isUnsup {
			t.Errorf("%s: refusal is %T, not the frontend's `unsupported`", c.name, err)
		}
		if !strings.Contains(err.Error(), c.want) || !strings.Contains(err.Error(), "refused by name") {
			t.Errorf("%s: refusal %q does not name %q", c.name, err, c.want)
		}
	}
}
