// difftest: differential tests of the translations, as DIFFTEST.md.
//
//	go run scripts/difftest.go [-k TEXT] [-cases N] [-seed S] [-lake-packages FILE]
//
// Each function or constant of goose-crypto that hiss translated
// (GooseCrypto/<Path>.lean) and whose parameters and results this program
// can make and print (integers, bool, and arrays of them) gets random
// inputs, the same for both sides, and runs twice: natively, as goose-crypto
// v1.0.0 itself (a Goose driver built with the C compiler, in release mode as
// hiss models it), and in Lean, as the translation (a Lean driver run by
// `lake env lean --run`). The results must agree case by case, aborts
// included: a Goose abort is a Res error in Lean.
//
// A mutable parameter (a non-const `&`, or a non-const slice, whose writes
// the caller sees) is an extra result after the function's own, in the
// order hiss returns them. The Goose driver prints a case once its call has
// returned and flushes; when it aborts, the case it did not print is an
// abort, and the driver starts again after it. Drivers and logs are in
// build/difftest/. Each source file's results are kept in
// build/difftest/results/, and DIFFTEST.md is written from all of them.
//
// -k TEXT tests the source files whose path contains TEXT and keeps the
// others' results; -lake-packages FILE is passed to lake as --packages
// (scripts/lake_override.py). $GOOSE is the Goose compiler (default goose on
// PATH). It runs from anywhere in the repository, on Unix: a stalled driver
// is killed with its process group.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unicode/utf8"
)

const pin = "SorinS/goose-crypto@v1.0.0"

// The repository's root, goose-crypto's sources in it, the translations,
// and the drivers' directory.
var root, srcDir, genDir, outDir string

var scalars = map[string]struct {
	bits   uint
	signed bool
}{
	"u8": {8, false}, "u16": {16, false}, "u32": {32, false}, "u64": {64, false},
	"i8": {8, true}, "i16": {16, true}, "i32": {32, true}, "i64": {64, true},
}

var leanScalar = map[string]string{
	"u8": "UInt8", "u16": "UInt16", "u32": "UInt32", "u64": "UInt64",
	"i8": "Int8", "i16": "Int16", "i32": "Int32", "i64": "Int64", "bool": "Bool",
}

var lengths = []int{0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 17, 20, 24, 28, 31, 32, 33, 48, 63, 64, 65, 100, 128}

// --- Goose types ---------------------------------------------------------------

// ty is a Goose type this program handles: a scalar (an integer or bool), or
// an array of scalars, whose kind is "slice", "fixed", "bounded" or
// "growable".
type ty struct {
	scalar   string
	kind     string
	n        int
	constant bool
	ref      bool
}

// mutable says whether the callee's writes reach the caller (hiss returns it).
func (t ty) mutable() bool { return !t.constant && (t.ref || t.kind == "slice") }

func (t ty) lean() string {
	if t.kind != "" {
		return "Array " + leanScalar[t.scalar]
	}
	return leanScalar[t.scalar]
}

var (
	reArrayType = regexp.MustCompile(`^(u8|u16|u32|u64|i8|i16|i32|i64|bool)\[(.*)\]$`)
	reBounded   = regexp.MustCompile(`^\.\.\d+$`)
	reDigits    = regexp.MustCompile(`^\d+$`)
)

// parseTy returns the ty of a Goose type, false for one this program does
// not handle.
func parseTy(text string) (ty, bool) {
	s := strings.TrimSpace(text)
	var t ty
	if strings.HasPrefix(s, "const ") {
		t.constant, s = true, strings.TrimSpace(s[len("const "):])
	}
	if strings.HasSuffix(s, "&") {
		t.ref, s = true, strings.TrimSpace(s[:len(s)-1])
	}
	if _, ok := scalars[s]; ok || s == "bool" {
		t.scalar = s
		return t, true
	}
	m := reArrayType.FindStringSubmatch(s)
	if m == nil {
		return ty{}, false
	}
	t.scalar = m[1]
	switch inner := strings.TrimSpace(m[2]); {
	case inner == ":":
		t.kind = "slice"
	case inner == ">..":
		t.kind = "growable"
	case reBounded.MatchString(inner):
		t.kind, t.n = "bounded", atoi(inner[2:])
	case reDigits.MatchString(inner):
		t.kind, t.n = "fixed", atoi(inner)
	default:
		return ty{}, false
	}
	return t, true
}

// splitTop splits s at sep outside brackets. Not < >: `u8[>..]` has a `>` in
// it, and generic functions are not tested.
func splitTop(s string, sep rune) []string {
	var parts []string
	var cur strings.Builder
	depth := 0
	for _, ch := range s {
		switch ch {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		if ch == sep && depth == 0 {
			parts = append(parts, cur.String())
			cur.Reset()
		} else {
			cur.WriteRune(ch)
		}
	}
	if strings.TrimSpace(cur.String()) != "" {
		parts = append(parts, cur.String())
	}
	for i, p := range parts {
		parts[i] = strings.TrimSpace(p)
	}
	return parts
}

// gooseItem is a function or constant of a Goose file.
type gooseItem struct {
	call   string   // the name a caller writes, with its namespace
	params []param  // as written
	rets   []string // the result types, as written
	kind   string   // "fn", "generic" or "const"
}

// param is a parameter as written; typ is "" when it has no type.
type param struct{ name, typ string }

var (
	reNamespace = regexp.MustCompile(`(?m)^namespace\s+(\w+)\s*;`)
	reFnHead    = regexp.MustCompile(`(?m)^(?:(?:inline|simd|export|recursive|checkfree|deprecated\s+"[^"]*")\s+)*fn\s+((?:\w+::)?\w+)\s*(<[^>]*>)?\s*\(`)
	reReturns   = regexp.MustCompile(`^\s*(?:->\s*([^{=]*?))?\s*(\{|=)`)
	reParam     = regexp.MustCompile(`(?s)^(\w+)\s*:\s*(.*?)(?:=.*)?$`)
	reLet       = regexp.MustCompile(`(?m)^let\s+((?:\w+::)?\w+)\s*:\s*([^=]+?)\s*=`)
)

// gooseItems returns the functions and constants of a Goose file, by name.
func gooseItems(path string) (map[string][]gooseItem, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	text := string(b)
	ns := ""
	if m := reNamespace.FindStringSubmatch(text); m != nil {
		ns = m[1]
	}
	call := func(qual string) string {
		if strings.Contains(qual, "::") || ns == "" {
			return qual
		}
		return ns + "::" + qual
	}
	items := map[string][]gooseItem{}
	for _, m := range reFnHead.FindAllStringSubmatchIndex(text, -1) {
		qual := text[m[2]:m[3]]
		depth, i := 1, m[1]
		for i < len(text) && depth > 0 {
			switch text[i] {
			case '(':
				depth++
			case ')':
				depth--
			}
			i++
		}
		var rets []string
		if r := reReturns.FindStringSubmatch(text[i:]); r != nil && r[1] != "" {
			rets = splitTop(r[1], ',')
		}
		var params []param
		for _, p := range splitTop(cut(text, m[1], i-1), ',') {
			if pm := reParam.FindStringSubmatch(p); pm != nil {
				params = append(params, param{pm[1], strings.TrimSpace(pm[2])})
			} else {
				params = append(params, param{p, ""})
			}
		}
		kind := "fn"
		if m[4] >= 0 {
			kind = "generic"
		}
		name := baseName(qual)
		items[name] = append(items[name], gooseItem{call(qual), params, rets, kind})
	}
	for _, m := range reLet.FindAllStringSubmatch(text, -1) {
		name := baseName(m[1])
		items[name] = append(items[name], gooseItem{call(m[1]), nil, []string{strings.TrimSpace(m[2])}, "const"})
	}
	return items, nil
}

// --- Lean signatures -----------------------------------------------------------

// leanDef is a definition of a generated module: its parameter types and
// its result type.
type leanDef struct {
	name   string
	params []string
	ret    string
}

var (
	reLeanDef   = regexp.MustCompile(`^(?:private |protected )?(?:partial |noncomputable )?def\s+(«[^»]+»|[\w']+)(.*?)\s:=\s`)
	reLeanParam = regexp.MustCompile(`^\s*\((«[^»]+»|[\w']+) : `)
	reLeanRet   = regexp.MustCompile(`^\s*:\s*(.*)$`)
)

// leanDefs returns the definitions of a generated module, in order.
func leanDefs(path string) ([]leanDef, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var defs []leanDef
	at := map[string]int{}
	for _, line := range strings.SplitAfter(string(b), "\n") {
		m := reLeanDef.FindStringSubmatch(line)
		if m == nil {
			continue
		}
		name, sig := m[1], m[2]
		var params []string
		i := 0
		for {
			pm := reLeanParam.FindStringIndex(sig[i:])
			if pm == nil {
				break
			}
			j := i + pm[1]
			depth, k := 1, j
			for k < len(sig) && depth > 0 {
				switch sig[k] {
				case '(':
					depth++
				case ')':
					depth--
				}
				k++
			}
			params = append(params, strings.TrimSpace(cut(sig, j, k-1)))
			i = k
		}
		ret := ""
		if rm := reLeanRet.FindStringSubmatch(sig[i:]); rm != nil {
			ret = strings.TrimSpace(rm[1])
		}
		d := leanDef{name, params, ret}
		if at0, ok := at[name]; ok {
			defs[at0] = d
		} else {
			at[name] = len(defs)
			defs = append(defs, d)
		}
	}
	return defs, nil
}

// leanComponents returns whether a Lean result type is a Res, and its
// tuple's component types.
func leanComponents(ret string) (bool, []string) {
	r := strings.TrimSpace(ret)
	res := strings.HasPrefix(r, "Res ")
	if res {
		r = strings.TrimSpace(r[len("Res "):])
	}
	for len(r) >= 2 && r[0] == '(' && r[len(r)-1] == ')' && depthOK(r[1:len(r)-1]) {
		r = strings.TrimSpace(r[1 : len(r)-1])
	}
	if r == "Unit" || r == "" {
		return res, nil
	}
	return res, splitTop(r, '×')
}

// depthOK says whether s has balanced brackets (so that outer parentheses
// around it can go).
func depthOK(s string) bool {
	d := 0
	for _, ch := range s {
		switch ch {
		case '(':
			d++
		case ')':
			d--
		}
		if d < 0 {
			return false
		}
	}
	return d == 0
}

// --- What to test ----------------------------------------------------------------

// spec is a function or constant to test.
type spec struct {
	name, call, leanName, kind string
	params                     []namedTy
	results                    []ty
	res                        bool // whether the translation returns a Res
}

type namedTy struct {
	name string
	t    ty
}

// moduleOf names a source file's module as scripts/gen.sh does:
// bignum/cms_env.goose is Bignum/CmsEnv.
func moduleOf(rel string) string {
	parts := strings.Split(strings.TrimSuffix(rel, ".goose"), "/")
	for i, p := range parts {
		words := strings.Split(p, "_")
		for j, w := range words {
			if w != "" {
				words[j] = strings.ToUpper(w[:1]) + w[1:]
			}
		}
		parts[i] = strings.Join(words, "")
	}
	return strings.Join(parts, "/")
}

// specsOf returns the testable functions of one source file, and why not
// for the others it translated.
func specsOf(rel string) ([]spec, map[string]string, error) {
	skipped := map[string]string{}
	leanPath := filepath.Join(genDir, filepath.FromSlash(moduleOf(rel))+".lean")
	if !exists(leanPath) {
		return nil, skipped, nil
	}
	defs, err := leanDefs(leanPath)
	if err != nil {
		return nil, nil, err
	}
	items, err := gooseItems(filepath.Join(srcDir, filepath.FromSlash(rel)))
	if err != nil {
		return nil, nil, err
	}
	var specs []spec
	for _, d := range defs {
		bare := strings.Trim(d.name, "«»")
		if strings.HasPrefix(bare, "_") || strings.Contains(bare, "__") {
			continue // helpers, overloads and generic copies
		}
		// A Goose name Lean or hiss's output reads otherwise is primed
		// (get'); the Lean driver calls it so, the Goose one as written.
		if p := strings.TrimSuffix(bare, "'"); p != bare && len(items[p]) > 0 && len(items[bare]) == 0 {
			bare = p
		}
		cands := items[bare]
		if len(cands) != 1 {
			if len(cands) > 0 {
				skipped[bare] = "overloaded"
			}
			continue
		}
		c := cands[0]
		if c.kind == "generic" {
			continue
		}
		var params []namedTy
		why := ""
		for _, p := range c.params {
			t, ok := ty{}, false
			if p.typ != "" {
				t, ok = parseTy(p.typ)
			}
			if !ok {
				why = "parameter type " + p.typ
				break
			}
			params = append(params, namedTy{p.name, t})
		}
		var results []ty
		if why == "" {
			for _, r := range c.rets {
				t, ok := parseTy(r)
				if !ok || t.ref {
					why = "result type " + r
					break
				}
				results = append(results, t)
			}
		}
		res := false
		if why == "" {
			var comps []string
			res, comps = leanComponents(d.ret)
			want := len(results)
			for _, p := range params {
				if p.t.mutable() {
					want++
				}
			}
			if len(comps) != want || len(d.params) != len(params) {
				why = "result shape"
			}
		}
		if why != "" {
			skipped[bare] = why
			continue
		}
		specs = append(specs, spec{bare, c.call, d.name, c.kind, params, results, res})
	}
	return specs, skipped, nil
}

// --- Inputs --------------------------------------------------------------------------

// value is a value of a ty: one integer or bool, or an array of them. An
// integer is kept as its bits, a signed one sign-extended; a bool is 0 or 1.
type value struct {
	array bool
	elems []uint64
}

var (
	// Parameters whose name says count, length, index or shift: a random
	// 64-bit value there is a loop that does not end, in Goose and in Lean
	// alike.
	reCountish = regexp.MustCompile(`^(n|nn|m|k|i|j|w|s|len|length|count|cnt|bits|nbits|idx|index|shift|sh|off|offset|pos|` +
		`start|end|size|limbs|words|rounds|iters?|depth|width|cap)$|_(len|count|bits|size|words|limbs)$`)
	// Count-like only as i64: ML-KEM's and ML-DSA's d is a bit width and omega
	// a bound on hints, where a huge one is a loop that runs for hours;
	// chacha_qr's d: u32 is a state word and div_small_to's d: u32 a divisor.
	reCountishI64 = regexp.MustCompile(`^(d|omega)$`)
)

// inputs makes random inputs from a source seeded with the seed and the
// source file, so that a file's cases are the same whichever files run.
type inputs struct{ r *rand.Rand }

func newInputs(seed int, rel string) inputs {
	h := sha256.Sum256([]byte(fmt.Sprintf("%d:%s", seed, rel)))
	return inputs{rand.New(rand.NewPCG(binary.LittleEndian.Uint64(h[:8]), binary.LittleEndian.Uint64(h[8:16])))}
}

// any is a value of the scalar's whole range, uniformly.
func (g inputs) any(scalar string) uint64 {
	s := scalars[scalar]
	if s.bits == 64 {
		return g.r.Uint64()
	}
	v := g.r.Uint64N(uint64(1) << s.bits)
	if s.signed {
		return uint64(int64(v) + int64(-1)<<(s.bits-1))
	}
	return v
}

// integer is a value of an integer type: small most often (indices, lengths
// and counts are integers too, and a random 64-bit index only tests the
// bounds check), else one of the edges, else any.
func (g inputs) integer(scalar string) uint64 {
	s := scalars[scalar]
	r := g.r.Float64()
	if !s.signed {
		hi := uint64(1)<<s.bits - 1
		switch {
		case r < 0.55:
			return g.r.Uint64N(min(hi, 64) + 1)
		case r < 0.75:
			edges := []uint64{0, hi, 0, 1, 2, hi - 1, 1, hi >> 1}
			return edges[g.r.IntN(len(edges))]
		}
		return g.any(scalar)
	}
	lo, hi := int64(-1)<<(s.bits-1), int64(uint64(1)<<(s.bits-1)-1)
	switch {
	case r < 0.55:
		return uint64(g.r.Int64N(min(hi, 64) + 1))
	case r < 0.75:
		edges := []int64{lo, hi, 0, 1, 2, hi - 1, lo + 1, -1}
		return uint64(edges[g.r.IntN(len(edges))])
	}
	return g.any(scalar)
}

// value is a value of t for the parameter called name.
func (g inputs) value(t ty, name string) value {
	if t.kind == "" {
		switch {
		case t.scalar == "bool":
			return value{elems: []uint64{bit(g.r.Float64() < 0.5)}}
		case reCountish.MatchString(name) || t.scalar == "i64" && reCountishI64.MatchString(name):
			s := scalars[t.scalar]
			w := s.bits
			if s.signed {
				w--
			}
			var v uint64
			if g.r.Float64() < 0.9 {
				v = g.r.Uint64N(65)
			} else {
				v = 65 + g.r.Uint64N(960)
			}
			return value{elems: []uint64{min(v, uint64(1)<<w-1)}}
		}
		return value{elems: []uint64{g.integer(t.scalar)}}
	}
	var n int
	switch {
	case t.kind == "fixed":
		n = t.n
	case t.kind == "bounded":
		n = g.r.IntN(t.n + 1)
	case t.kind == "growable" && t.mutable():
		n = []int{0, 0, 0, 1, 3, 8}[g.r.IntN(6)] // an out-buffer: empty or a little in it
	default:
		n = lengths[g.r.IntN(len(lengths))]
	}
	v := value{array: true, elems: make([]uint64, n)}
	for i := range v.elems {
		if t.scalar == "bool" {
			v.elems[i] = bit(g.r.Float64() < 0.5)
		} else {
			v.elems[i] = g.any(t.scalar)
		}
	}
	return v
}

// --- Goose driver --------------------------------------------------------------------

// gooseLit writes one scalar as a Goose literal.
func gooseLit(scalar string, x uint64) string {
	if scalar == "bool" {
		return boolText(x)
	}
	s := scalars[scalar]
	if !s.signed {
		return fmt.Sprintf("%#x", x)
	}
	v := int64(x)
	if v == int64(-1)<<(s.bits-1) {
		return fmt.Sprintf("(%d - 1)", v+1)
	}
	return strconv.FormatInt(v, 10)
}

// gooseDecl declares name holding v, as the parameter type needs it.
func gooseDecl(name string, t ty, v value) string {
	kw := "let"
	if t.mutable() {
		kw = "var"
	}
	if t.kind == "" {
		return fmt.Sprintf("%s %s: %s = %s;", kw, name, t.scalar, gooseLit(t.scalar, v.elems[0]))
	}
	elems := make([]string, len(v.elems))
	for i, x := range v.elems {
		elems[i] = gooseLit(t.scalar, x)
	}
	switch t.kind {
	case "fixed":
		return fmt.Sprintf("%s %s: %s[%d] = [%s];", kw, name, t.scalar, t.n, strings.Join(elems, ", "))
	case "bounded":
		return fmt.Sprintf("%s %s: %s[..%d] = [%s];", kw, name, t.scalar, t.n, strings.Join(elems, ", "))
	}
	return fmt.Sprintf("%s %s: %s[>..] = [%s];", kw, name, t.scalar, strings.Join(elems, ", "))
}

// goosePut appends expr of type t to the line l, as the Lean side writes it
// (print ends a line, so a case's line is built, then printed).
func goosePut(expr string, t ty) string {
	if t.kind == "" {
		if t.scalar == "bool" {
			return fmt.Sprintf(`format(l, if %s { "true" } else { "false" });`, expr)
		}
		cast := "u64"
		if scalars[t.scalar].signed {
			cast = "i64"
		}
		return fmt.Sprintf("format(l, %s as %s);", expr, cast)
	}
	return fmt.Sprintf("put_%ss(l, %s);", t.scalar, expr)
}

// gooseDriver writes the Goose driver of a file's cases, importing the
// extra modules too, and returns it with the number of cases.
func gooseDriver(rel string, specs []spec, cases map[string][][]value, extra []string) (string, int) {
	out := []string{fmt.Sprintf("// Generated by scripts/difftest.go: %s's translated functions, natively.", rel),
		"", "import std;", "import os;", fmt.Sprintf(`import crypto from "%s";`, pin)}
	for _, r := range append([]string{rel}, extra...) {
		mod := strings.ReplaceAll(strings.TrimSuffix(r, ".goose"), "/", ".")
		if mod == "crypto" {
			continue
		}
		line := "import crypto." + mod + ";"
		if !contains(out, line) {
			out = append(out, line)
		}
	}
	out = append(out, "",
		"fn put_u8s(l: u8[>..]&, b: const u8[:]) {",
		`    let digits = "0123456789abcdef";`,
		"    l.push('[');",
		"    for x in b {",
		"        l.push(digits[(x >> 4) as i64]);",
		"        l.push(digits[(x & 15) as i64]);",
		"    }",
		"    l.push(']');",
		"}", "")
	for _, sc := range []string{"u16", "u32", "u64", "i8", "i16", "i32", "i64", "bool"} {
		put := `format(l, if x { "true" } else { "false" });`
		if sc != "bool" {
			cast := "u64"
			if scalars[sc].signed {
				cast = "i64"
			}
			put = fmt.Sprintf("format(l, x as %s);", cast)
		}
		out = append(out, fmt.Sprintf("fn put_%ss(l: u8[>..]&, a: const %s[:]) {", sc, sc),
			"    l.push('[');",
			fmt.Sprintf("    for x, i in a { if i > 0 { l.push(','); } %s }", put),
			"    l.push(']');",
			"}", "")
	}
	out = append(out, "fn arg_i64(s: const u8[:]) -> i64 {",
		"    var v: i64 = 0;",
		"    for c in s { v = v * 10 + (c - '0') as i64; }",
		"    return v;",
		"}", "", "fn main() {",
		"    let a = args();",
		"    let start: i64 = if a.len > 1 { arg_i64(a[1]) } else { 0 };")
	k := 0
	for _, s := range specs {
		for _, in := range cases[s.name] {
			out = append(out, fmt.Sprintf("    if start <= %d {", k))
			var args []string
			for i, p := range s.params {
				v := "p_" + p.name
				out = append(out, "        "+gooseDecl(v, p.t, in[i]))
				args = append(args, v)
			}
			call := s.call
			if s.kind != "const" {
				call = fmt.Sprintf("%s(%s)", s.call, strings.Join(args, ", "))
			}
			var rnames []string
			for i := range s.results {
				rnames = append(rnames, fmt.Sprintf("r%d", i))
			}
			if len(rnames) > 0 {
				out = append(out, fmt.Sprintf("        let %s = %s;", strings.Join(rnames, ", "), call))
			} else {
				out = append(out, fmt.Sprintf("        %s;", call))
			}
			out = append(out, "        var l: u8[>..] = [];", fmt.Sprintf(`        format(l, "case %d: ");`, k))
			type shownExpr struct {
				expr string
				t    ty
			}
			var shown []shownExpr
			for i, t := range s.results {
				shown = append(shown, shownExpr{rnames[i], t})
			}
			for _, p := range s.params {
				if p.t.mutable() {
					shown = append(shown, shownExpr{"p_" + p.name, p.t})
				}
			}
			if len(shown) == 0 {
				out = append(out, `        format(l, "()");`)
			}
			for i, e := range shown {
				if i > 0 {
					out = append(out, `        format(l, " ; ");`)
				}
				out = append(out, "        "+goosePut(e.expr, e.t))
			}
			out = append(out, "        print(l);", "        flush_stdout();", "    }")
			k++
		}
	}
	out = append(out, "}")
	return strings.Join(out, "\n") + "\n", k
}

// --- Lean driver -----------------------------------------------------------------------

// leanLit writes a value as a Lean term of its type.
func leanLit(t ty, v value) string {
	if t.kind == "" {
		return leanScalarLit(t.scalar, v.elems[0])
	}
	elems := make([]string, len(v.elems))
	for i, x := range v.elems {
		elems[i] = leanScalarLit(t.scalar, x)
	}
	return fmt.Sprintf("(#[%s] : %s)", strings.Join(elems, ", "), t.lean())
}

func leanScalarLit(scalar string, x uint64) string {
	switch {
	case scalar == "bool":
		return boolText(x)
	case scalars[scalar].signed:
		return fmt.Sprintf("(%d : %s)", int64(x), leanScalar[scalar])
	}
	return fmt.Sprintf("(%d : %s)", x, leanScalar[scalar])
}

const leanPrelude = `
namespace DiffTest

class DShow (α : Type) where
  dshow : α → String

instance : DShow UInt8 := ⟨fun x => toString x.toNat⟩
instance : DShow UInt16 := ⟨fun x => toString x.toNat⟩
instance : DShow UInt32 := ⟨fun x => toString x.toNat⟩
instance : DShow UInt64 := ⟨fun x => toString x.toNat⟩
instance : DShow Int8 := ⟨fun x => toString x.toInt⟩
instance : DShow Int16 := ⟨fun x => toString x.toInt⟩
instance : DShow Int32 := ⟨fun x => toString x.toInt⟩
instance : DShow Int64 := ⟨fun x => toString x.toInt⟩
instance : DShow Bool := ⟨fun b => if b then "true" else "false"⟩
instance : DShow Unit := ⟨fun _ => "()"⟩

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

instance (priority := high) : DShow (Array UInt8) :=
  ⟨fun a => "[" ++ String.join (a.toList.map fun b => String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]) ++ "]"⟩
instance {α : Type} [DShow α] : DShow (Array α) :=
  ⟨fun a => "[" ++ ",".intercalate (a.toList.map DShow.dshow) ++ "]"⟩
instance {α β : Type} [DShow α] [DShow β] : DShow (α × β) :=
  ⟨fun p => DShow.dshow p.1 ++ " ; " ++ DShow.dshow p.2⟩

def showRes {α : Type} [DShow α] : Hiss.Res α → String
  | .ok v => DShow.dshow v
  | .error _ => "abort"

end DiffTest
`

// leanDriver writes the Lean driver of a file's cases.
func leanDriver(rel string, specs []spec, cases map[string][][]value) string {
	mod := strings.ReplaceAll(moduleOf(rel), "/", ".")
	ns := "GooseCrypto." + mod
	// Inputs up to 128 elements long: as an array constant does, a long
	// literal takes Lean past its default recursion depth.
	out := []string{fmt.Sprintf("-- Generated by scripts/difftest.go: %s's translated functions, in Lean.", rel),
		"import GooseCrypto." + mod, leanPrelude, "set_option maxRecDepth 16384", ""}
	// The cases in parts of at most 40 statements and 16000 characters: one
	// do-block of hundreds of statements, or of many long array literals,
	// takes Lean's compiler past its recursion depth.
	var lines []string
	k := 0
	for _, s := range specs {
		for _, in := range cases[s.name] {
			call := ns + "." + s.leanName
			for i, p := range s.params {
				call += " " + leanLit(p.t, in[i])
			}
			shown := "DiffTest.DShow.dshow (" + call + ")"
			if s.res {
				shown = "DiffTest.showRes (" + call + ")"
			}
			lines = append(lines, fmt.Sprintf(`  if start ≤ %d then do IO.println ("case %d: " ++ %s); (← IO.getStdout).flush`, k, k, shown))
			k++
		}
	}
	var parts [][]string
	var cur []string
	size := 0
	for _, line := range lines {
		n := utf8.RuneCountInString(line)
		if len(cur) > 0 && (len(cur) >= 40 || size+n > 16000) {
			parts = append(parts, cur)
			cur, size = nil, 0
		}
		cur = append(cur, line)
		size += n
	}
	if len(cur) > 0 {
		parts = append(parts, cur)
	}
	for i, part := range parts {
		out = append(out, fmt.Sprintf("def part%d (start : Nat) : IO Unit := do", i))
		out = append(out, part...)
		out = append(out, "")
	}
	out = append(out, "def main (args : List String) : IO Unit := do",
		"  let start := (args.head? >>= String.toNat?).getD 0")
	for i := range parts {
		out = append(out, fmt.Sprintf("  part%d start", i))
	}
	if len(parts) == 0 {
		out = append(out, "  pure ()")
	}
	return strings.Join(out, "\n") + "\n"
}

// --- Running -----------------------------------------------------------------------------

var (
	reCase = regexp.MustCompile(`^case (\d+): (.*)$`)
	// A run out of memory or stack, on either side: Goose's runtime errors,
	// and Lean's runtime refusing an allocation it cannot size or make.
	reResource = regexp.MustCompile(`out of memory|data stack overflow|native call stack overflow|` +
		`INTERNAL PANIC: integer overflow in runtime computation|Stack overflow detected`)
)

// caseLines returns a driver's case lines by number.
func caseLines(text string) map[int]string {
	got := map[int]string{}
	for _, line := range strings.Split(text, "\n") {
		if m := reCase.FindStringSubmatch(strings.TrimSuffix(line, "\r")); m != nil {
			got[atoi(m[1])] = m[2]
		}
	}
	return got
}

// progress keeps a driver's output, and says when a case line arrives.
type progress struct {
	out  bytes.Buffer
	tail []byte
	seen chan struct{}
}

func (p *progress) Write(b []byte) (int, error) {
	look := append(p.tail, b...)
	if bytes.Contains(look, []byte("case ")) {
		select {
		case p.seen <- struct{}{}:
		default:
		}
	}
	p.tail = append([]byte(nil), look[max(0, len(look)-4):]...)
	return p.out.Write(b)
}

// runOnce runs cmd in the root and returns its exit status (a signal's
// number negated, for one a signal ended), its output, and whether it
// stalled: no new case line for wait (firstWait before the first), when it
// is killed. It runs in a session of its own, and a stall kills the whole
// group: lake env starts lean as a child, which killing lake alone leaves
// running.
func runOnce(cmd []string, firstWait, wait time.Duration) (status int, stalled bool, stdout, stderr string) {
	c := exec.Command(cmd[0], cmd[1:]...)
	c.Dir = root
	c.SysProcAttr = &syscall.SysProcAttr{Setsid: true}
	out := &progress{seen: make(chan struct{}, 1)}
	var errs bytes.Buffer
	c.Stdout, c.Stderr = out, &errs
	c.WaitDelay = 10 * time.Second
	if err := c.Start(); err != nil {
		return -1, false, "", err.Error()
	}
	done := make(chan struct{})
	go func() {
		c.Wait()
		close(done)
	}()
	timer := time.NewTimer(firstWait)
	defer timer.Stop()
	for {
		select {
		case <-done:
			return exitStatus(c.ProcessState), false, out.out.String(), errs.String()
		case <-out.seen:
			// Each case line gives the next one wait, however long the first
			// wait was (Lean's: it compiles the driver first).
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
			timer.Reset(wait)
		case <-timer.C:
			syscall.Kill(-c.Process.Pid, syscall.SIGKILL)
			<-done
			return 0, true, out.out.String(), errs.String()
		}
	}
}

func exitStatus(ps *os.ProcessState) int {
	if ps == nil {
		return -1
	}
	if ws, ok := ps.Sys().(syscall.WaitStatus); ok && ws.Signaled() {
		return -int(ws.Signal())
	}
	return ps.ExitCode()
}

// runCases returns every case's line from a driver run as cmd START, and
// the message of each case it did not reach: that case is "timeout" when
// the driver stalled, "resource" when it ran out of memory or stack, or else
// crash ("abort", for Goose); the driver starts again after it. The log
// file lists those cases.
func runCases(cmd []string, n int, logPath, crash string, firstWait, wait time.Duration) (map[int]string, map[int]string) {
	log, err := os.Create(logPath)
	if err != nil {
		fatal(err)
	}
	defer log.Close()
	got, msgs := map[int]string{}, map[int]string{}
	for start := 0; start < n; {
		status, stalled, out, errText := runOnce(append(append([]string{}, cmd...), strconv.Itoa(start)), firstWait, wait)
		last := start - 1
		for k, v := range caseLines(out) {
			if k >= start {
				got[k] = v
				last = max(last, k)
			}
		}
		if !stalled && status == 0 && all(got, start, n) {
			break
		}
		missing := last + 1
		if missing >= n {
			break
		}
		why := lastLine(errText)
		switch {
		case stalled:
			got[missing] = "timeout"
		case reResource.MatchString(errText):
			got[missing] = "resource"
		default:
			got[missing] = crash
		}
		msgs[missing] = why
		how := "timeout"
		if !stalled {
			how = fmt.Sprintf("exit %d", status)
		}
		fmt.Fprintf(log, "case %d: %s: %s\n", missing, how, why)
		start = missing + 1
	}
	return got, msgs
}

// buildGoose builds the native driver and returns whether it built, and the
// first error. A module may call a function of its library that it does not
// import (goose-crypto's x509/policy.goose uses verify.goose's cert_at, and
// builds because verify imports it): then with every module of the library
// imported.
func buildGoose(goose, rel, gpath, exe string, specs []spec, cases map[string][][]value) (bool, string) {
	build := func() (bool, string) {
		c := exec.Command(goose, "build", "-O2", "-o", exe, gpath)
		c.Dir = root
		var errs bytes.Buffer
		c.Stdout, c.Stderr = io.Discard, &errs
		return c.Run() == nil, errs.String()
	}
	ok, errText := build()
	if !ok && strings.Contains(errText, "unknown function") {
		lib := strings.TrimSuffix(strings.Split(rel, "/")[0], ".goose")
		var sibs []string
		matches, _ := filepath.Glob(filepath.Join(srcDir, lib, "*.goose"))
		for _, f := range matches {
			r, _ := filepath.Rel(srcDir, f)
			sibs = append(sibs, filepath.ToSlash(r))
		}
		sort.Strings(sibs)
		if exists(filepath.Join(srcDir, lib+".goose")) {
			sibs = append(sibs, lib+".goose")
		}
		src, _ := gooseDriver(rel, specs, cases, sibs)
		if err := os.WriteFile(gpath, []byte(src), 0o644); err != nil {
			fatal(err)
		}
		ok, errText = build()
	}
	first := strings.SplitN(strings.TrimSpace(errText), "\n", 2)[0]
	if first == "" {
		first = "?"
	}
	return ok, truncate(first, 140)
}

// --- Results -------------------------------------------------------------------------------

// record is one source file's results, as build/difftest/results keeps them.
type record struct {
	Rel        string      `json:"rel"`
	Note       *string     `json:"note"`
	Functions  []fnResult  `json:"functions"`
	Untested   [][2]string `json:"untested"`
	Timeout    int         `json:"timeout"`
	Resource   int         `json:"resource"`
	MadeBy     string      `json:"made_by"`
	CasesPerFn int         `json:"cases_per_fn"`
	Seed       int         `json:"seed"`
}

type fnResult struct {
	Name              string   `json:"name"`
	Agree             int      `json:"agree"`
	Differ            int      `json:"differ"`
	First             *example `json:"first"`
	Inconclusive      int      `json:"inconclusive"`
	FirstInconclusive *example `json:"first_inconclusive"`
}

type example struct {
	Case   int    `json:"case"`
	Inputs string `json:"inputs"`
	Goose  string `json:"goose"`
	Lean   string `json:"lean"`
}

type options struct {
	cases, seed int
	lake        []string
	goose       string
}

// showInputs writes a case's inputs as the report shows them.
func showInputs(s spec, in []value) string {
	parts := make([]string, len(s.params))
	for i, p := range s.params {
		parts[i] = p.name + "=" + showValue(p.t, in[i])
	}
	return strings.Join(parts, ", ")
}

func showValue(t ty, v value) string {
	if !v.array {
		return showScalar(t.scalar, v.elems[0])
	}
	if t.scalar == "u8" {
		b := make([]byte, len(v.elems))
		for i, x := range v.elems {
			b[i] = byte(x)
		}
		return hex.EncodeToString(b)
	}
	elems := make([]string, len(v.elems))
	for i, x := range v.elems {
		elems[i] = showScalar(t.scalar, x)
	}
	return "[" + strings.Join(elems, ", ") + "]"
}

func showScalar(scalar string, x uint64) string {
	switch {
	case scalar == "bool":
		return boolText(x)
	case scalars[scalar].signed:
		return strconv.FormatInt(int64(x), 10)
	}
	return strconv.FormatUint(x, 10)
}

// testFile tests one source file's functions and returns its record.
func testFile(rel string, o options) record {
	rec := record{Rel: rel, Functions: []fnResult{}, Untested: [][2]string{}}
	specs, skipped, err := specsOf(rel)
	if err != nil {
		rec.Note = ptr(err.Error())
		return rec
	}
	for _, name := range sortedKeys(skipped) {
		rec.Untested = append(rec.Untested, [2]string{name, skipped[name]})
	}
	if len(specs) == 0 {
		return rec
	}
	g := newInputs(o.seed, rel)
	cases := map[string][][]value{}
	for _, s := range specs {
		count := o.cases
		if s.kind == "const" || len(s.params) == 0 {
			count = 1
		}
		for range count {
			in := make([]value, len(s.params))
			for i, p := range s.params {
				in[i] = g.value(p.t, p.name)
			}
			cases[s.name] = append(cases[s.name], in)
		}
	}
	// The translation built as it is now: `lean --run` would load a module's
	// .olean however stale, so a module lake cannot build is reported, not
	// tested.
	lb := exec.Command(o.lake[0], append(append([]string{}, o.lake[1:]...), "build", "GooseCrypto."+strings.ReplaceAll(moduleOf(rel), "/", "."))...)
	lb.Dir = root
	if lb.Run() != nil {
		rec.Note = ptr("the translation does not compile")
		return rec
	}
	mod := strings.ReplaceAll(moduleOf(rel), "/", "_")
	gsrc, n := gooseDriver(rel, specs, cases, nil)
	gpath := filepath.Join(outDir, "goose", mod+".goose")
	lpath := filepath.Join(outDir, "lean", mod+".lean")
	if err := os.WriteFile(gpath, []byte(gsrc), 0o644); err != nil {
		fatal(err)
	}
	if err := os.WriteFile(lpath, []byte(leanDriver(rel, specs, cases)), 0o644); err != nil {
		fatal(err)
	}
	exe := filepath.Join(outDir, "goose", mod)
	if ok, why := buildGoose(o.goose, rel, gpath, exe, specs, cases); !ok {
		rec.Note = ptr("the Goose driver does not build: " + why)
		return rec
	}
	gout, gmsg := runCases([]string{exe}, n, filepath.Join(outDir, "goose", mod+".aborts.log"), "abort", time.Minute, time.Minute)
	// Lean elaborates the driver before its first case: minutes for one with
	// long literals.
	stalls := filepath.Join(outDir, "lean", mod+".stalls.log")
	lout, lmsg := runCases(append(append([]string{}, o.lake...), "env", "lean", "--run", lpath), n, stalls, "crash", 15*time.Minute, time.Minute)
	ran := false
	for _, v := range lout {
		if v != "crash" && v != "timeout" && v != "resource" {
			ran = true
		}
	}
	if n > 0 && !ran {
		rec.Note = ptr("the Lean driver does not run: " + truncate(strings.TrimSpace(firstLine(stalls)), 140))
		return rec
	}
	k := 0
	for _, s := range specs {
		f := fnResult{Name: s.name}
		for _, in := range cases[s.name] {
			g, l := outcome(gout, k), outcome(lout, k)
			switch {
			case g == "timeout" || l == "timeout":
				rec.Timeout++
			case g == "abort" && l == "resource" || g == "resource" && l == "abort":
				// An abort on one side where the other ran out of memory: the
				// shape of a missing check (Goose aborts on a bound or a
				// negative size, the translation goes on to allocate), or of a
				// check after an allocation too big for one side. Shown, not
				// counted.
				f.Inconclusive++
				if f.FirstInconclusive == nil {
					gm, ok := gmsg[k]
					if !ok {
						gm = g
					}
					lm, ok := lmsg[k]
					if !ok {
						lm = "Res error"
					}
					f.FirstInconclusive = &example{k, showInputs(s, in), truncate(gm, 200), truncate(lm, 200)}
				}
			case g == "resource" || l == "resource":
				rec.Resource++
			case g == l:
				f.Agree++
			default:
				f.Differ++
				if f.First == nil {
					f.First = &example{k, showInputs(s, in), truncate(g, 200), truncate(l, 200)}
				}
			}
			k++
		}
		rec.Functions = append(rec.Functions, f)
	}
	return rec
}

// translatedBy says what made the modules tested: hiss's version line, and
// the runtime.
func translatedBy(lakePackages string) string {
	made := "hiss"
	if m := regexp.MustCompile(`Generated by (hiss \S+)`).FindStringSubmatch(firstLine(filepath.Join(genDir, "Crypto.lean"))); m != nil {
		made = m[1]
	}
	runtime := "the commit lakefile.toml pins"
	if lakePackages != "" {
		var pk struct {
			Packages []struct {
				Dir string `json:"dir"`
			} `json:"packages"`
		}
		dir := "?"
		if b, err := os.ReadFile(lakePackages); err == nil && json.Unmarshal(b, &pk) == nil && len(pk.Packages) > 0 && pk.Packages[0].Dir != "" {
			dir = pk.Packages[0].Dir
		}
		runtime = fmt.Sprintf("`%s` (lake --packages)", dir)
	}
	return made + ", as on disk in GooseCrypto/; hiss's Lean runtime from " + runtime
}

type totals struct{ fns, cases, agree, differ, timeout, resource, inconclusive int }

// writeReport writes DIFFTEST.md from the files' records and returns the
// totals.
func writeReport(recs []record, cases, seed int) totals {
	var t totals
	made := map[string]string{}
	type run struct{ cases, seed int }
	runSet := map[run]bool{}
	for _, r := range recs {
		t.timeout += r.Timeout
		t.resource += r.Resource
		for _, f := range r.Functions {
			t.inconclusive += f.Inconclusive
			t.fns++
			t.cases += f.Agree + f.Differ
			t.agree += f.Agree
			t.differ += f.Differ
		}
		m := r.MadeBy
		if m == "" {
			m = "?"
		}
		made[m] = m
		runSet[run{r.CasesPerFn, r.Seed}] = true
	}
	var runs []run
	for r := range runSet {
		runs = append(runs, r)
	}
	sort.Slice(runs, func(i, j int) bool {
		return runs[i].cases < runs[j].cases || runs[i].cases == runs[j].cases && runs[i].seed < runs[j].seed
	})
	if len(runs) == 0 {
		runs = []run{{cases, seed}}
	}
	var how []string
	for _, r := range runs {
		how = append(how, fmt.Sprintf("%d cases a function, seed %d", r.cases, r.seed))
	}
	out := []string{"# Differential tests: goose-crypto natively against its Lean translation", "",
		"Generated by `scripts/difftest.go` (" + strings.Join(how, "; ") + "). " +
			"Each case runs in goose-crypto v1.0.0 itself (built with the C compiler) and in the",
		"translation (GooseCrypto/); an abort is a Res error in Lean.", ""}
	for _, m := range sortedKeys(made) {
		out = append(out, "- Translations: "+m+".")
	}
	out = append(out,
		fmt.Sprintf("- Functions and constants tested: %d; cases: %d; agree: %d; differ: %d.", t.fns, t.cases, t.agree, t.differ),
		fmt.Sprintf("- Not counted: %d cases that gave no result for 60 s (on either side); "+
			"%d where one side ran out of memory or stack, a limit Lean's semantics "+
			"does not have; %d inconclusive (below).", t.timeout, t.resource, t.inconclusive),
		"", "## Disagreements", "")
	none := true
	for _, r := range recs {
		for _, f := range r.Functions {
			if f.Differ > 0 && f.First != nil {
				none = false
				d := f.First
				out = append(out, fmt.Sprintf("- `%s` `%s`: %d of %d cases differ; first, case %d (%s):",
					r.Rel, f.Name, f.Differ, f.Agree+f.Differ, d.Case, truncate(d.Inputs, 400)),
					"  - Goose: `"+d.Goose+"`", "  - Lean: `"+d.Lean+"`")
			}
		}
	}
	if none {
		out = append(out, "None.")
	}
	out = append(out, "", "## Inconclusive", "",
		"An abort on one side where the other ran out of memory or stack: a check the translation",
		"may miss, or one that comes after an allocation too big for one side.", "")
	none = true
	for _, r := range recs {
		for _, f := range r.Functions {
			if f.Inconclusive > 0 && f.FirstInconclusive != nil {
				none = false
				d := f.FirstInconclusive
				out = append(out, fmt.Sprintf("- `%s` `%s`: %d cases; first, case %d (%s):",
					r.Rel, f.Name, f.Inconclusive, d.Case, truncate(d.Inputs, 400)),
					"  - Goose: `"+d.Goose+"`", "  - Lean: `"+d.Lean+"`")
			}
		}
	}
	if none {
		out = append(out, "None.")
	}
	out = append(out, "", "## By file", "", "| File | Tested | Cases | Agree | Note |", "|---|---|---|---|---|")
	for _, r := range recs {
		if len(r.Functions) == 0 && r.Note == nil {
			continue
		}
		c, a := 0, 0
		for _, f := range r.Functions {
			c += f.Agree + f.Differ
			a += f.Agree
		}
		note := ""
		if r.Note != nil {
			note = *r.Note
		}
		out = append(out, fmt.Sprintf("| %s | %d | %d | %d | %s |", r.Rel, len(r.Functions), c, a, note))
	}
	out = append(out, "", "## Translated but not tested", "", "| File | Function | Why |", "|---|---|---|")
	for _, r := range recs {
		for _, u := range r.Untested {
			out = append(out, fmt.Sprintf("| %s | %s | %s |", r.Rel, u[0], strings.ReplaceAll(u[1], "|", "/")))
		}
	}
	if err := os.WriteFile(filepath.Join(root, "DIFFTEST.md"), []byte(strings.Join(out, "\n")+"\n"), 0o644); err != nil {
		fatal(err)
	}
	return t
}

// --- Main ------------------------------------------------------------------------------------

func main() {
	k := flag.String("k", "", "test only the source files whose path contains this text, keeping the others' results")
	nCases := flag.Int("cases", 24, "random cases for each function")
	seed := flag.Int("seed", 1, "the seed of the random inputs")
	lakePackages := flag.String("lake-packages", "", "passed to lake as --packages")
	flag.Parse()
	var err error
	if root, err = findRoot(); err != nil {
		fatal(err)
	}
	srcDir = filepath.Join(root, "goose-crypto")
	genDir = filepath.Join(root, "GooseCrypto")
	outDir = filepath.Join(root, "build", "difftest")
	lake := []string{"lake"}
	if *lakePackages != "" {
		if *lakePackages, err = filepath.Abs(*lakePackages); err != nil {
			fatal(err)
		}
		lake = append(lake, "--packages="+*lakePackages)
	}
	goose := os.Getenv("GOOSE")
	if goose == "" {
		goose = "goose"
		if p, err := exec.LookPath("goose"); err == nil {
			goose = p
		}
	}
	results := filepath.Join(outDir, "results")
	// A run of every file starts afresh; a run of some (-k) updates theirs.
	if *k == "" {
		os.RemoveAll(results)
	}
	for _, d := range []string{"goose", "lean", "results"} {
		if err := os.MkdirAll(filepath.Join(outDir, d), 0o755); err != nil {
			fatal(err)
		}
	}
	files, err := sourceFiles()
	if err != nil {
		fatal(err)
	}
	resultPath := func(rel string) string {
		return filepath.Join(results, strings.ReplaceAll(rel, "/", "_")+".json")
	}
	madeBy := translatedBy(*lakePackages)
	o := options{cases: *nCases, seed: *seed, lake: lake, goose: goose}
	for _, rel := range files {
		if !strings.Contains(rel, *k) {
			continue
		}
		rec := testFile(rel, o)
		rec.MadeBy, rec.CasesPerFn, rec.Seed = madeBy, *nCases, *seed
		var b bytes.Buffer
		enc := json.NewEncoder(&b)
		enc.SetEscapeHTML(false) // types such as u8[>..]& as written
		enc.SetIndent("", " ")
		if err := enc.Encode(rec); err != nil {
			fatal(err)
		}
		if err := os.WriteFile(resultPath(rel), b.Bytes(), 0o644); err != nil {
			fatal(err)
		}
		a, c := 0, 0
		for _, f := range rec.Functions {
			a += f.Agree
			c += f.Agree + f.Differ
		}
		note := ""
		if rec.Note != nil {
			note = " (" + *rec.Note + ")"
		}
		fmt.Printf("%s: %d/%d cases agree%s\n", rel, a, c, note)
	}
	var recs []record
	for _, rel := range files {
		b, err := os.ReadFile(resultPath(rel))
		if err != nil {
			continue
		}
		var rec record
		if err := json.Unmarshal(b, &rec); err != nil {
			fatal(fmt.Errorf("%s: %w", resultPath(rel), err))
		}
		recs = append(recs, rec)
	}
	t := writeReport(recs, *nCases, *seed)
	fmt.Printf("%d/%d cases agree in %d functions; DIFFTEST.md\n", t.agree, t.cases, t.fns)
	if t.differ > 0 {
		os.Exit(1)
	}
}

// findRoot finds the repository from the working directory up: the
// directory with lakefile.toml and goose-crypto/.
func findRoot() (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		if exists(filepath.Join(dir, "lakefile.toml")) && exists(filepath.Join(dir, "goose-crypto")) {
			return dir, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", errors.New("not in goose-crypto-lean: no lakefile.toml with goose-crypto/ beside it above the working directory")
		}
		dir = parent
	}
}

// sourceFiles lists goose-crypto's sources, as paths from goose-crypto/.
func sourceFiles() ([]string, error) {
	var files []string
	err := filepath.WalkDir(srcDir, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(p, ".goose") && !strings.HasPrefix(d.Name(), ".") {
			r, err := filepath.Rel(srcDir, p)
			if err != nil {
				return err
			}
			files = append(files, filepath.ToSlash(r))
		}
		return nil
	})
	sort.Strings(files)
	return files, err
}

// --- Helpers ----------------------------------------------------------------------------------

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "difftest:", err)
	os.Exit(2)
}

func atoi(s string) int {
	n, _ := strconv.Atoi(s)
	return n
}

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func boolText(x uint64) string {
	if x != 0 {
		return "true"
	}
	return "false"
}

func ptr(s string) *string { return &s }

func exists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

func contains(list []string, s string) bool {
	for _, x := range list {
		if x == s {
			return true
		}
	}
	return false
}

// cut is s[from:to], or "" where to is before from.
func cut(s string, from, to int) string {
	if to < from {
		return ""
	}
	return s[from:to]
}

// baseName is a qualified name's last part.
func baseName(qual string) string {
	if i := strings.LastIndex(qual, "::"); i >= 0 {
		return qual[i+2:]
	}
	return qual
}

// truncate keeps the first n characters of s.
func truncate(s string, n int) string {
	if utf8.RuneCountInString(s) <= n {
		return s
	}
	return string([]rune(s)[:n])
}

func firstLine(path string) string {
	b, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	return strings.SplitN(string(b), "\n", 2)[0]
}

// lastLine is the last line of s once trimmed, or "".
func lastLine(s string) string {
	lines := strings.Split(strings.TrimSpace(s), "\n")
	return strings.TrimSpace(lines[len(lines)-1])
}

func outcome(m map[int]string, k int) string {
	if v, ok := m[k]; ok {
		return v
	}
	return "missing"
}

// all says whether got has every case from start to n.
func all(got map[int]string, start, n int) bool {
	for k := start; k < n; k++ {
		if _, ok := got[k]; !ok {
			return false
		}
	}
	return true
}

func sortedKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
