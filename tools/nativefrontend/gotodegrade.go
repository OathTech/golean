package main

import (
	"sort"
	"strings"
)

// The goto restructuring's declaration degrade (BUG-436).
//
// emitGotoBody lowers a function containing `goto` to a dispatch loop
//
//	{ var <hoisted>; $pc := 0
//	  $gotoN: for { if $pc <= 0 { seg0 }; if $pc <= 1 { seg1 }; ...; break } }
//
// in which every segment is its own block. A variable a segment declares
// at the function body's top level must outlive that block (a later
// segment reads it; a backward jump re-executes its declaration), so
// emitGotoBody declares it ONCE, ahead of the loop (the hoist), and this
// pass turns each top-level declaration of it into an ASSIGNMENT to the
// hoisted cell. A declaration it misses stays a declaration: it opens a
// fresh variable in the segment's block, shadowing the hoisted cell, the
// store lands in the shadow, and every other segment reads the hoisted
// cell's zero value — a wrong answer with status ok.
//
// Before BUG-436 the pass rewrote declarations per node SHAPE (the keys
// `target`, `okTarget`, `lhs`, and the `var` statement), and whatever
// shape it had no line for passed through untouched: the `targets` list
// of `chan-recv`, and the `then` completion of an `unseq` graph, i.e.
// every declaration made by a channel receive or by a statement lowered
// as an unseq graph.
//
// The pass now MIRRORS THE DECODER'S OWN DEFINITION of "the locals a
// statement declares for the statements after it in its block"
// (`jsonDeclaredLocals`, GoLean/NativeToIR.lean): every
// `{"target":"declare"}` node anywhere in the statement, and every
// `var` statement, EXCEPT under a block-scoping statement's nested
// statement keys (`nestedStmtKeys` there, wireStmtNestedKeys here),
// whose declarations belong to the inner scope and re-execute with it.
// It is a walk over the JSON structure, not over a list of known shapes,
// so a declaration cannot hide under a key the pass has not heard of.
// What the walk does depend on is, per STATEMENT KIND, which keys open
// an inner scope; so a statement kind missing from wireStmtNestedKeys is
// REFUSED BY NAME here, never walked on a guess, and
// TestGotoDegradeKindTableMatchesDecoder holds the table equal to the
// decoder's statement arms and to its `nestedStmtKeys`, and above the
// emitter's own `"stmt"` literals: a new wire statement kind cannot
// land without a decision in this table.

// wireStmtNestedKeys is the wire's statement kinds, each with the keys
// under which it carries statements of an INNER scope (nil: none — the
// statement is one declaration site in its enclosing block, walked
// whole). The decoder is the authority on both columns: the keys are its
// `nestedStmtKeys`, the kinds the arms of its `decodeStmt`
// (GoLean/NativeToIR.lean); the unit test compares.
var wireStmtNestedKeys = map[string][]string{
	"block":     {"body"},
	"breakable": {"body"},
	"labeled":   {"body"},
	"if":        {"init", "then", "else"},
	"for":       {"init", "post", "condPre", "body"},
	"range":     {"body"},
	"select":    {"clauses", "default"},

	"append":              nil,
	"assign":              nil,
	"break":               nil,
	"break-to":            nil,
	"chan-close":          nil,
	"chan-recv":           nil,
	"chan-send":           nil,
	"clear-map":           nil,
	"clear-slice":         nil,
	"compound-assign":     nil,
	"continue":            nil,
	"continue-to":         nil,
	"copy":                nil,
	"defer":               nil,
	"expr":                nil,
	"go":                  nil,
	"incdec":              nil,
	"make-chan":           nil,
	"make-map":            nil,
	"make-slice":          nil,
	"map-assign":          nil,
	"map-compound-assign": nil,
	"map-delete":          nil,
	"map-lit":             nil,
	"new":                 nil,
	"panic":               nil,
	"print":               nil,
	"return":              nil,
	"slice-lit":           nil,
	"sort-slice":          nil,
	"sync-op":             nil,
	"type-assert":         nil,
	"unseq":               nil,
	"unseq-probe":         nil,
	"var":                 nil,
}

// wireUnseqBodyOnlyKinds is the `stmt` tags that are NOT statements: the
// bodies of an unseq graph's `allocate` and `wide` occurrences reuse the
// statement spelling (`{"stmt":"slice-lit",...}` without a target), and
// one of them, the comma-ok map read, has no statement of its name. Such
// a body opens no scope and is walked whole, like the decoder's walk; at
// a segment's top level it is not a statement and is refused. The unit
// test holds this set equal to the decoder's occurrence-body arms minus
// its statement arms.
var wireUnseqBodyOnlyKinds = map[string]bool{
	"map-lookup": true,
}

// degradeGotoTarget rewrites a "declare" wire target of a SOURCE-level
// name to a plain "var" target: under the goto restructuring the cell is
// pre-declared by the hoist, and re-executing the statement (a backward
// jump) re-assigns it. Lowering temps ($-prefixed) keep their declares —
// they are declared and consumed within one statement's lowering, inside
// one sweep. A source-level name the hoist did not declare is refused:
// degraded, its store would have no cell; kept, it would be the shadow
// this pass exists to remove.
func degradeGotoTarget(m map[string]any, hoisted map[string]bool) (any, error) {
	id, ok := m["id"].(string)
	if !ok {
		return nil, unsup("goto restructuring: a declare target without a string id; refused by name")
	}
	if strings.HasPrefix(id, "$") {
		return m, nil
	}
	if !hoisted[id] {
		return nil, unsup("goto restructuring: a segment statement declares %s, which the hoist did not collect; refused by name", id)
	}
	return map[string]any{"target": "var", "id": id, "local": m["local"]}, nil
}

// degradeGotoVar turns a top-level `var` statement into a block of
// default/init assignments to the hoisted cells.
func degradeGotoVar(m map[string]any, hoisted map[string]bool) (any, error) {
	decls, ok := m["decls"].([]any)
	if !ok {
		return nil, unsup("goto restructuring: a var statement without a decls list; refused by name")
	}
	conv := []any{}
	for _, d := range decls {
		dm, ok := d.(map[string]any)
		if !ok {
			return nil, unsup("goto restructuring: a var declaration of wire shape %T; refused by name", d)
		}
		id, ok := dm["id"].(string)
		if !ok {
			return nil, unsup("goto restructuring: a var declaration without a string id; refused by name")
		}
		if id == "_" {
			// Blank decl: no cell exists (the hoist collector
			// skips blanks — there is no variable), but the
			// initializer must still run each sweep. Keep the
			// DECLARATION, scoped to this conversion block,
			// which re-executes wholesale per sweep — the
			// non-goto blank path's observable semantics.
			// (Audit-response 2026-08-04, F4: degrading to an
			// assignment produced an UNBOUND `_` — machine
			// stuck instead of a boundary refusal.)
			conv = append(conv, map[string]any{"stmt": "var",
				"decls": []any{d}})
			continue
		}
		if !hoisted[id] {
			return nil, unsup("goto restructuring: a segment var statement declares %s, which the hoist did not collect; refused by name", id)
		}
		rhs := dm["init"]
		if rhs == nil {
			// `var x T` re-executed resets to the zero value (Go:
			// a fresh variable).
			rhs = map[string]any{"expr": "default", "type": dm["type"]}
		}
		lhsVar := map[string]any{"target": "var", "id": id}
		if l, ok := dm["local"]; ok {
			lhsVar["local"] = l
		}
		conv = append(conv, map[string]any{"stmt": "assign",
			"lhs": []any{lhsVar},
			"rhs": []any{rhs}})
	}
	return map[string]any{"stmt": "block", "body": conv}, nil
}

// degradeGotoStmt degrades the declarations ONE statement node makes in
// its enclosing block. top: the node is a segment's own top-level
// statement (the only place a `var` statement is converted).
func degradeGotoStmt(m map[string]any, hoisted map[string]bool, top bool) (any, error) {
	kind, ok := m["stmt"].(string)
	if !ok {
		return nil, unsup("goto restructuring: a statement node whose stmt tag is %T, not a string; refused by name", m["stmt"])
	}
	nested, known := wireStmtNestedKeys[kind]
	if !known && !top && wireUnseqBodyOnlyKinds[kind] {
		known = true // an occurrence body: no inner scope, walked whole
	}
	if !known {
		return nil, unsup("goto restructuring: statement kind %q has no declaration-degrade rule (wireStmtNestedKeys, gotodegrade.go); refused by name", kind)
	}
	if kind == "var" {
		if !top {
			return nil, unsup("goto restructuring: a var statement inside another statement's own material; refused by name")
		}
		return degradeGotoVar(m, hoisted)
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys) // deterministic refusal
keys:
	for _, k := range keys {
		for _, n := range nested {
			if k == n {
				continue keys // the inner scope's: re-declared with it
			}
		}
		w, err := degradeGotoWalk(m[k], hoisted)
		if err != nil {
			return nil, err
		}
		m[k] = w
	}
	return m, nil
}

// degradeGotoWalk walks everything a statement carries outside its
// nested-scope keys: a statement node found there (an unseq graph's
// `then` completion, its allocation and wide-operator bodies) is the
// same declaration site and is degraded as one; a declare target is
// degraded; every other object and list is descended into. A Go value
// the walk cannot see into is refused rather than assumed empty.
func degradeGotoWalk(v any, hoisted map[string]bool) (any, error) {
	switch n := v.(type) {
	case map[string]any:
		if _, isStmt := n["stmt"]; isStmt {
			return degradeGotoStmt(n, hoisted, false)
		}
		if n["target"] == "declare" {
			return degradeGotoTarget(n, hoisted)
		}
		keys := make([]string, 0, len(n))
		for k := range n {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			w, err := degradeGotoWalk(n[k], hoisted)
			if err != nil {
				return nil, err
			}
			n[k] = w
		}
		return n, nil
	case []any:
		for i := range n {
			w, err := degradeGotoWalk(n[i], hoisted)
			if err != nil {
				return nil, err
			}
			n[i] = w
		}
		return n, nil
	case nil, string, bool, int, int64, uint64, float64, []string:
		return v, nil
	default:
		return nil, unsup("goto restructuring: a wire value of Go type %T the declaration degrade cannot walk; refused by name", v)
	}
}

// degradeGotoDeclares post-processes a segment's top-level wire nodes:
// source declarations become assignments to the hoisted cells (`var`
// statements turn into default/init assignments; declare targets,
// wherever the statement carries them, become var targets). Only the
// segment's OWN scope is touched — deeper blocks re-execute wholesale
// with their own scopes, which is Go's re-declaration semantics.
// hoisted: the names emitGotoBody declared ahead of the loop.
func degradeGotoDeclares(stmts []any, hoisted map[string]bool) ([]any, error) {
	out := make([]any, 0, len(stmts))
	for _, s := range stmts {
		m, ok := s.(map[string]any)
		if !ok {
			return nil, unsup("goto restructuring: a segment statement of wire shape %T; refused by name", s)
		}
		w, err := degradeGotoStmt(m, hoisted, true)
		if err != nil {
			return nil, err
		}
		out = append(out, w)
	}
	return out, nil
}
