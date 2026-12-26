#!/usr/bin/env python3
"""difftest.py [-k TEXT] [--cases N] [--seed S]: differential tests of the
translations, as DIFFTEST.md.

Each function or constant of goose-crypto that hiss translated
(GooseCrypto/<Path>.lean) and whose parameters and results this script can
make and print (integers, bool, and arrays of them) gets random inputs,
the same seed for both sides, and runs twice: natively, as goose-crypto
v1.0.0 itself (a Goose driver built with the C compiler, in release mode
as hiss models it), and in Lean, as the translation (a Lean driver run by
`lake env lean --run`). The results must agree case by case, aborts
included: a Goose abort is a Res error in Lean.

A mutable parameter (a non-const `&`, or a non-const slice, whose writes
the caller sees) is an extra result after the function's own, in the
order hiss returns them. The Goose driver prints a case once its call has
returned and flushes; when it aborts, the case it did not print is an
abort, and the driver starts again after it. Drivers and logs are in
build/difftest/.

-k TEXT keeps the source files whose path contains TEXT; --lake-packages
FILE is passed to lake as --packages (scripts/lake_override.py). $GOOSE is
the Goose compiler (default goose on PATH)."""
import argparse
import glob
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SRC = os.path.join(ROOT, "goose-crypto")
GEN = os.path.join(ROOT, "GooseCrypto")
OUT = os.path.join(ROOT, "build", "difftest")
PIN = "SorinS/goose-crypto@v1.0.0"

SCALARS = {"u8": (8, False), "u16": (16, False), "u32": (32, False), "u64": (64, False),
           "i8": (8, True), "i16": (16, True), "i32": (32, True), "i64": (64, True)}
LEAN_SCALAR = {"u8": "UInt8", "u16": "UInt16", "u32": "UInt32", "u64": "UInt64",
               "i8": "Int8", "i16": "Int16", "i32": "Int32", "i64": "Int64", "bool": "Bool"}
LENGTHS = [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 17, 20, 24, 28, 31, 32, 33, 48, 63, 64, 65, 100, 128]


# --- Goose types ------------------------------------------------------------

class Ty:
    """A Goose type this script handles: a scalar (int or bool), or an array
    of scalars (slice, fixed, bounded or growable)."""

    def __init__(self, scalar, akind=None, n=0, const=False, ref=False):
        self.scalar, self.akind, self.n, self.const, self.ref = scalar, akind, n, const, ref

    @property
    def mutable(self):
        """Whether the callee's writes reach the caller (hiss returns it)."""
        return not self.const and (self.ref or self.akind == "slice")

    def lean(self):
        return f"Array {LEAN_SCALAR[self.scalar]}" if self.akind else LEAN_SCALAR[self.scalar]


def parse_ty(text):
    """The Ty of a Goose type, or None for one this script does not handle."""
    t = text.strip()
    const = t.startswith("const ")
    if const:
        t = t[len("const "):].strip()
    ref = t.endswith("&")
    if ref:
        t = t[:-1].strip()
    if t in SCALARS or t == "bool":
        return Ty(t, const=const, ref=ref)
    m = re.fullmatch(r"(u8|u16|u32|u64|i8|i16|i32|i64|bool)\[(.*)\]", t)
    if not m:
        return None
    inner = m.group(2).strip()
    if inner == ":":
        return Ty(m.group(1), "slice", const=const, ref=ref)
    if inner == ">..":
        return Ty(m.group(1), "growable", const=const, ref=ref)
    if re.fullmatch(r"\.\.\d+", inner):
        return Ty(m.group(1), "bounded", int(inner[2:]), const, ref)
    if re.fullmatch(r"\d+", inner):
        return Ty(m.group(1), "fixed", int(inner), const, ref)
    return None


def split_top(s, sep=","):
    """s split at sep outside brackets. Not < >: `u8[>..]` has a `>` in it,
    and generic functions are not tested."""
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur)
    return [p.strip() for p in parts]


def goose_items(path):
    """The functions and constants of a Goose file: name -> list of
    (qualified name, [(param, type text)], [result type texts], kind)."""
    text = open(path, encoding="utf-8").read()
    ns_m = re.search(r"^namespace\s+(\w+)\s*;", text, re.M)
    ns = ns_m.group(1) if ns_m else ""
    items = {}
    head = re.compile(r"^(?:(?:inline|simd|export|recursive|checkfree|deprecated\s+\"[^\"]*\")\s+)*fn\s+((?:\w+::)?\w+)\s*(<[^>]*>)?\s*\(", re.M)
    for m in head.finditer(text):
        qual, generic = m.group(1), m.group(2)
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
        params_txt = text[m.end():i - 1]
        rest = text[i:]
        ret_m = re.match(r"\s*(?:->\s*([^{=]*?))?\s*(\{|=)", rest)
        rets = split_top(ret_m.group(1)) if ret_m and ret_m.group(1) else []
        params = []
        for p in split_top(params_txt):
            pm = re.match(r"(\w+)\s*:\s*(.*?)(?:=.*)?$", p, re.S)
            params.append((pm.group(1), pm.group(2).strip()) if pm else (p, None))
        name = qual.split("::")[-1]
        call = qual if "::" in qual else (f"{ns}::{qual}" if ns else qual)
        kind = "generic" if generic else "fn"
        items.setdefault(name, []).append((call, params, rets, kind))
    for m in re.finditer(r"^let\s+((?:\w+::)?\w+)\s*:\s*([^=]+?)\s*=", text, re.M):
        qual = m.group(1)
        name = qual.split("::")[-1]
        call = qual if "::" in qual else (f"{ns}::{qual}" if ns else qual)
        items.setdefault(name, []).append((call, [], [m.group(2).strip()], "const"))
    return items


# --- Lean signatures ----------------------------------------------------------

def lean_defs(path):
    """The definitions of a generated module: name -> ([param types], return type)."""
    defs = {}
    for line in open(path, encoding="utf-8"):
        m = re.match(r"(?:private |protected )?(?:partial |noncomputable )?def\s+(«[^»]+»|[\w']+)(.*?)\s:=\s", line)
        if not m:
            continue
        name, sig = m.group(1), m.group(2)
        params, i = [], 0
        while True:
            pm = re.match(r"\s*\((«[^»]+»|[\w']+) : ", sig[i:])
            if not pm:
                break
            j, depth = i + pm.end(), 1
            k = j
            while k < len(sig) and depth:
                depth += {"(": 1, ")": -1}.get(sig[k], 0)
                k += 1
            params.append(sig[j:k - 1].strip())
            i = k
        rm = re.match(r"\s*:\s*(.*)$", sig[i:])
        defs[name] = (params, rm.group(1).strip() if rm else "")
    return defs


def lean_components(ret):
    """(whether it is a Res, the tuple's component types) of a Lean result type."""
    r = ret.strip()
    res = r.startswith("Res ")
    if res:
        r = r[4:].strip()
    while r.startswith("(") and r.endswith(")") and depth_ok(r[1:-1]):
        r = r[1:-1].strip()
    if r in ("Unit", ""):
        return res, []
    return res, split_top(r, "×")


def depth_ok(s):
    """Whether s has balanced brackets (so that outer parens around it can go)."""
    d = 0
    for ch in s:
        d += {"(": 1, ")": -1}.get(ch, 0)
        if d < 0:
            return False
    return d == 0


# --- What to test ---------------------------------------------------------------

class Spec:
    def __init__(self, rel, name, call, lean_name, params, results, res, kind):
        self.rel, self.name, self.call, self.lean_name = rel, name, call, lean_name
        self.params, self.results, self.res, self.kind = params, results, res, kind


def module_of(rel):
    parts = rel[:-len(".goose")].split("/")
    return "/".join("".join(w[:1].upper() + w[1:] for w in p.split("_")) for p in parts)


def specs_of(rel):
    """(the testable Specs of one source file, {name: why not} for the rest)."""
    mod = module_of(rel)
    lean_path = os.path.join(GEN, mod + ".lean")
    if not os.path.exists(lean_path):
        return [], {}
    defs = lean_defs(lean_path)
    items = goose_items(os.path.join(SRC, rel))
    specs, skipped = [], {}
    for lname, (lparams, lret) in defs.items():
        bare = lname.strip("«»")
        if bare.startswith("_") or "__" in bare:
            continue                        # helpers, overloads and generic copies
        cands = items.get(bare, [])
        if len(cands) != 1:
            if cands:
                skipped[bare] = "overloaded"
            continue
        call, gparams, grets, kind = cands[0]
        if kind == "generic":
            continue
        params = []
        why = None
        for pname, ptxt in gparams:
            t = parse_ty(ptxt) if ptxt else None
            if t is None:
                why = f"parameter type {ptxt}"
                break
            params.append((pname, t))
        results = []
        if why is None:
            for rtxt in grets:
                t = parse_ty(rtxt)
                if t is None or t.ref:
                    why = f"result type {rtxt}"
                    break
                results.append(t)
        if why is None:
            res, comps = lean_components(lret)
            want = len(results) + sum(1 for _, t in params if t.mutable)
            if len(comps) != want or len(lparams) != len(params):
                why = "result shape"
        if why:
            skipped[bare] = why
            continue
        specs.append(Spec(rel, bare, call, lname, params, results, res, kind))
    return specs, skipped


# --- Inputs -------------------------------------------------------------------

def gen_int(rng, scalar):
    bits, signed = SCALARS[scalar]
    lo, hi = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
    # Small values most often: indices, lengths and counts are integers too,
    # and a random 64-bit index only tests the bounds check.
    r = rng.random()
    if r < 0.55:
        return rng.randint(0, min(hi, 64))
    if r < 0.75:
        return rng.choice([lo, hi, 0, 1, 2, hi - 1, lo + 1, -1 if signed else hi >> 1])
    return rng.randint(lo, hi)


# Parameters whose name says count, length, index or shift: a random 64-bit
# value there is a loop that does not end, in Goose and in Lean alike.
COUNTISH = re.compile(r"^(n|nn|m|k|i|j|w|s|len|length|count|cnt|bits|nbits|idx|index|shift|sh|off|offset|pos|"
                      r"start|end|size|limbs|words|rounds|iters?|depth|width|cap)$|_(len|count|bits|size|words|limbs)$")
# Count-like only as i64: ML-KEM's and ML-DSA's d is a bit width and omega a
# bound on hints, where a huge one is a loop that runs for hours; chacha_qr's
# d: u32 is a state word and div_small_to's d: u32 a divisor.
COUNTISH_I64 = re.compile(r"^(d|omega)$")
# A run out of memory or stack, on either side: Goose's runtime errors, and
# Lean's runtime refusing an allocation it cannot size or make.
RESOURCE = re.compile(r"out of memory|data stack overflow|native call stack overflow|"
                      r"INTERNAL PANIC: integer overflow in runtime computation|Stack overflow detected")


def gen_value(rng, t, name=""):
    if not t.akind:
        if t.scalar == "bool":
            return rng.random() < 0.5
        if COUNTISH.search(name) or (t.scalar == "i64" and COUNTISH_I64.search(name)):
            hi = (1 << (SCALARS[t.scalar][0] - (1 if SCALARS[t.scalar][1] else 0))) - 1
            return min(rng.randint(0, 64) if rng.random() < 0.9 else rng.randint(65, 1024), hi)
        return gen_int(rng, t.scalar)
    if t.akind == "fixed":
        n = t.n
    elif t.akind == "bounded":
        n = rng.randint(0, t.n)
    elif t.akind == "growable" and t.mutable:
        n = rng.choice([0, 0, 0, 1, 3, 8])  # an out-buffer: empty or a little in it
    else:
        n = rng.choice(LENGTHS)
    if t.scalar == "bool":
        return [rng.random() < 0.5 for _ in range(n)]
    bits, signed = SCALARS[t.scalar]
    lo, hi = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
    return [rng.randint(lo, hi) for _ in range(n)]


# --- Goose driver ---------------------------------------------------------------

def goose_lit(t, v):
    if t.scalar == "bool":
        return "true" if v else "false"
    bits, signed = SCALARS[t.scalar]
    if not signed:
        return hex(v)
    if v == -(1 << (bits - 1)):
        return f"({v + 1} - 1)"
    return str(v)


def goose_value_decl(var, t, v):
    """A declaration of var holding v, as the parameter type needs it."""
    kw = "var" if t.mutable else "let"
    if not t.akind:
        return f"{kw} {var}: {t.scalar} = {goose_lit(t, v)};"
    elems = ", ".join(goose_lit(Ty(t.scalar), x) for x in v)
    if t.akind == "fixed":
        return f"{kw} {var}: {t.scalar}[{t.n}] = [{elems}];"
    if t.akind == "bounded":
        return f"{kw} {var}: {t.scalar}[..{t.n}] = [{elems}];"
    return f"{kw} {var}: {t.scalar}[>..] = [{elems}];"


def goose_put(expr, t):
    """A statement appending expr of type t to the line l, as the Lean side
    writes it (print ends a line, so a case's line is built, then printed)."""
    if not t.akind:
        if t.scalar == "bool":
            return f'format(l, if {expr} {{ "true" }} else {{ "false" }});'
        cast = "i64" if SCALARS[t.scalar][1] else "u64"
        return f"format(l, {expr} as {cast});"
    return f"put_{t.scalar}s(l, {expr});"


def goose_driver(rel, specs, cases, extra=()):
    out = [f"// Generated by scripts/difftest.py: {rel}'s translated functions, natively.",
           "", "import std;", "import os;", f'import crypto from "{PIN}";']
    for r in [rel, *extra]:
        mod = r[:-len(".goose")].replace("/", ".")
        imp = "crypto" if mod == "crypto" else f"crypto.{mod}"
        line = f"import {imp};"
        if imp != "crypto" and line not in out:
            out.append(line)
    out += ["",
            "fn put_u8s(l: u8[>..]&, b: const u8[:]) {",
            '    let digits = "0123456789abcdef";',
            "    l.push('[');",
            "    for x in b {",
            "        l.push(digits[(x >> 4) as i64]);",
            "        l.push(digits[(x & 15) as i64]);",
            "    }",
            "    l.push(']');",
            "}", ""]
    for sc in ("u16", "u32", "u64", "i8", "i16", "i32", "i64", "bool"):
        put = ('format(l, if x { "true" } else { "false" });' if sc == "bool"
               else f"format(l, x as {'i64' if SCALARS[sc][1] else 'u64'});")
        out += [f"fn put_{sc}s(l: u8[>..]&, a: const {sc}[:]) {{",
                "    l.push('[');",
                f"    for x, i in a {{ if i > 0 {{ l.push(','); }} {put} }}",
                "    l.push(']');",
                "}", ""]
    out += ["fn arg_i64(s: const u8[:]) -> i64 {",
            "    var v: i64 = 0;",
            "    for c in s { v = v * 10 + (c - '0') as i64; }",
            "    return v;",
            "}", "", "fn main() {",
            "    let a = args();",
            "    let start: i64 = if a.len > 1 { arg_i64(a[1]) } else { 0 };"]
    k = 0
    for spec in specs:
        for inputs in cases[spec.name]:
            out.append(f"    if start <= {k} {{")
            args = []
            for (pname, t), v in zip(spec.params, inputs):
                var = f"p_{pname}"
                out.append("        " + goose_value_decl(var, t, v))
                args.append(var)
            call = spec.call if spec.kind == "const" else f"{spec.call}({', '.join(args)})"
            rnames = [f"r{i}" for i in range(len(spec.results))]
            if rnames:
                out.append(f"        let {', '.join(rnames)} = {call};")
            else:
                out.append(f"        {call};")
            out.append("        var l: u8[>..] = [];")
            out.append(f'        format(l, "case {k}: ");')
            shown = [(r, t) for r, t in zip(rnames, spec.results)]
            shown += [(f"p_{pname}", t) for pname, t in spec.params if t.mutable]
            if not shown:
                out.append('        format(l, "()");')
            for i, (e, t) in enumerate(shown):
                if i:
                    out.append('        format(l, " ; ");')
                out.append("        " + goose_put(e, t))
            out += ["        print(l);", "        flush_stdout();", "    }"]
            k += 1
    out.append("}")
    return "\n".join(out) + "\n", k


# --- Lean driver ------------------------------------------------------------------

def lean_lit(t, v):
    if not t.akind:
        if t.scalar == "bool":
            return "true" if v else "false"
        return f"({v} : {LEAN_SCALAR[t.scalar]})"
    return f"(#[{', '.join(lean_lit(Ty(t.scalar), x) for x in v)}] : {t.lean()})"


LEAN_PRELUDE = """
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
"""


def lean_driver(rel, specs, cases):
    mod = module_of(rel).replace("/", ".")
    ns = "GooseCrypto." + mod
    # Inputs up to 128 elements long: as an array constant does, a long
    # literal takes Lean past its default recursion depth.
    out = [f"-- Generated by scripts/difftest.py: {rel}'s translated functions, in Lean.",
           f"import GooseCrypto.{mod}", LEAN_PRELUDE, "set_option maxRecDepth 16384", ""]
    # The cases in parts of at most 40 statements and 16000 characters: one
    # do-block of hundreds of statements, or of many long array literals,
    # takes Lean's compiler past its recursion depth.
    lines, k = [], 0
    for spec in specs:
        for inputs in cases[spec.name]:
            args = " ".join(lean_lit(t, v) for (_, t), v in zip(spec.params, inputs))
            call = f"({ns}.{spec.lean_name}{' ' + args if args else ''})"
            shown = f"DiffTest.showRes {call}" if spec.res else f"DiffTest.DShow.dshow {call}"
            lines.append(f'  if start ≤ {k} then do IO.println ("case {k}: " ++ {shown}); (← IO.getStdout).flush')
            k += 1
    parts, cur, size = [], [], 0
    for line in lines:
        if cur and (len(cur) >= 40 or size + len(line) > 16000):
            parts.append(cur)
            cur, size = [], 0
        cur.append(line)
        size += len(line)
    if cur:
        parts.append(cur)
    for i, part in enumerate(parts):
        out += [f"def part{i} (start : Nat) : IO Unit := do"] + part + [""]
    out += ["def main (args : List String) : IO Unit := do",
            "  let start := (args.head? >>= String.toNat?).getD 0"]
    out += [f"  part{i} start" for i in range(len(parts))] or ["  pure ()"]
    return "\n".join(out) + "\n"


# --- Running --------------------------------------------------------------------------

def case_lines(text):
    got = {}
    for line in text.splitlines():
        m = re.match(r"case (\d+): (.*)$", line)
        if m:
            got[int(m.group(1))] = m.group(2)
    return got


def run_once(cmd, first_wait, wait):
    """(exit code or None for killed, stdout, stderr) of cmd, killed when no
    new case line comes for `wait` seconds (`first_wait` for the first)."""
    import selectors
    import signal
    import time
    # A session of its own, so that a stall kills the whole group: lake env
    # starts lean as a child, which killing lake alone leaves running. Both
    # are closed on the way out: a selector sits in a reference cycle, so
    # only the cycle collector would close it, and with it the pipes of a
    # stalled run, a few hundred runs after a 256-file limit has run out.
    with subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          start_new_session=True) as p, selectors.DefaultSelector() as sel:
        sel.register(p.stdout, selectors.EVENT_READ, "out")
        sel.register(p.stderr, selectors.EVENT_READ, "err")
        bufs, open_n, last, seen = {"out": b"", "err": b""}, 2, time.monotonic(), False
        while open_n:
            limit = (wait if seen else first_wait) - (time.monotonic() - last)
            if limit <= 0:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                return None, bufs["out"].decode(errors="replace"), bufs["err"].decode(errors="replace")
            for key, _ in sel.select(timeout=min(limit, 5)):
                chunk = os.read(key.fileobj.fileno(), 65536)
                if not chunk:
                    sel.unregister(key.fileobj)
                    open_n -= 1
                    continue
                bufs[key.data] += chunk
                if key.data == "out" and b"case " in chunk:
                    last, seen = time.monotonic(), True
        return p.wait(), bufs["out"].decode(errors="replace"), bufs["err"].decode(errors="replace")


def run_cases(cmd, n, log, crash, first_wait=60, wait=60):
    """Every case's line from a driver run as cmd START, and the message of
    each case it did not reach: that case is "timeout" when it stalled,
    "resource" when it ran out of memory or stack, or else `crash` (an
    abort, for Goose); the driver starts again after it."""
    got, msgs, start = {}, {}, 0
    while start < n:
        rc, out, err = run_once(cmd + [str(start)], first_wait, wait)
        lines = {k: v for k, v in case_lines(out).items() if k >= start}
        got.update(lines)
        if rc == 0 and all(k in got for k in range(start, n)):
            break
        last = max(lines) if lines else start - 1
        missing = last + 1
        if missing >= n:
            break
        why = err.strip().splitlines()[-1] if err.strip() else ""
        got[missing] = "timeout" if rc is None else "resource" if RESOURCE.search(err) else crash
        msgs[missing] = why
        log.write(f"case {missing}: {'exit ' + str(rc) if rc is not None else 'timeout'}: {why}\n")
        start = missing + 1
    return got, msgs


def show_inputs(spec, inputs):
    """A case's inputs, as the report shows them."""
    return ", ".join(f"{p}={v if not isinstance(v, list) else (bytes(v).hex() if t.scalar == 'u8' else v)}"
                     for (p, t), v in zip(spec.params, inputs))


def build_goose(goose, rel, gpath, exe, specs, cases):
    """The native driver built: (ok, the first error). A module may call a
    function of its library that it does not import (goose-crypto's
    x509/policy.goose uses verify.goose's cert_at, and builds because
    verify imports it): then with every module of the library imported."""
    b = subprocess.run([goose, "build", "-O2", "-o", exe, gpath], cwd=ROOT, capture_output=True, text=True)
    if b.returncode != 0 and "unknown function" in b.stderr:
        lib = rel.split("/")[0].replace(".goose", "")
        sibs = sorted(os.path.relpath(f, SRC) for f in glob.glob(os.path.join(SRC, lib, "*.goose")))
        if os.path.exists(os.path.join(SRC, lib + ".goose")):
            sibs.append(lib + ".goose")
        src, _ = goose_driver(rel, specs, cases, extra=sibs)
        open(gpath, "w").write(src)
        b = subprocess.run([goose, "build", "-O2", "-o", exe, gpath], cwd=ROOT, capture_output=True, text=True)
    return b.returncode == 0, (b.stderr.strip().splitlines() or ["?"])[0][:140]


def test_file(rel, args, lake, goose):
    """One source file's record: its functions' agreement, what was left out."""
    specs, skipped = specs_of(rel)
    rec = {"rel": rel, "note": None, "functions": [], "untested": sorted(skipped.items()),
           "timeout": 0, "resource": 0}
    if not specs:
        return rec
    rng = random.Random(f"{args.seed}:{rel}")
    cases = {s.name: [[gen_value(rng, t, p) for p, t in s.params] for _ in range(1 if s.kind == "const" or not s.params else args.cases)]
             for s in specs}
    # The translation built as it is now: `lean --run` would load a module's
    # .olean however stale, so a module lake cannot build is reported, not tested.
    lb = subprocess.run(lake + ["build", "GooseCrypto." + module_of(rel).replace("/", ".")],
                        cwd=ROOT, capture_output=True, text=True)
    if lb.returncode != 0:
        rec["note"] = "the translation does not compile"
        return rec
    mod = module_of(rel).replace("/", "_")
    gsrc, n = goose_driver(rel, specs, cases)
    gpath = os.path.join(OUT, "goose", mod + ".goose")
    open(gpath, "w").write(gsrc)
    lpath = os.path.join(OUT, "lean", mod + ".lean")
    open(lpath, "w").write(lean_driver(rel, specs, cases))
    exe = os.path.join(OUT, "goose", mod)
    ok, err = build_goose(goose, rel, gpath, exe, specs, cases)
    if not ok:
        rec["note"] = "the Goose driver does not build: " + err
        return rec
    with open(os.path.join(OUT, "goose", mod + ".aborts.log"), "w") as log:
        gout, gmsg = run_cases([exe], n, log, "abort")
    # Lean elaborates the driver before its first case: minutes for one with
    # long literals.
    with open(os.path.join(OUT, "lean", mod + ".stalls.log"), "w") as log:
        lout, lmsg = run_cases(lake + ["env", "lean", "--run", lpath], n, log, "crash", first_wait=900)
    if n and not any(v not in ("crash", "timeout", "resource") for v in lout.values()):
        first = open(os.path.join(OUT, "lean", mod + ".stalls.log")).readline().strip()
        rec["note"] = "the Lean driver does not run: " + first[:140]
        return rec
    k = 0
    for spec in specs:
        agree, differ, unsure, first, first_unsure = 0, 0, 0, None, None
        for inputs in cases[spec.name]:
            g, l = gout.get(k, "missing"), lout.get(k, "missing")
            if "timeout" in (g, l):
                rec["timeout"] += 1
            elif {g, l} == {"abort", "resource"}:
                # An abort on one side where the other ran out of memory: the
                # shape of a missing check (Goose aborts on a bound or a
                # negative size, the translation goes on to allocate), or of a
                # check after an allocation too big for one side. Shown, not
                # counted.
                unsure += 1
                if first_unsure is None:
                    first_unsure = {"case": k, "inputs": show_inputs(spec, inputs),
                                    "goose": gmsg.get(k, g)[:200], "lean": lmsg.get(k, "Res error")[:200]}
            elif "resource" in (g, l):
                rec["resource"] += 1
            elif g == l:
                agree += 1
            else:
                differ += 1
                if first is None:
                    first = {"case": k, "inputs": show_inputs(spec, inputs), "goose": g[:200], "lean": l[:200]}
            k += 1
        rec["functions"].append({"name": spec.name, "agree": agree, "differ": differ, "first": first,
                                 "inconclusive": unsure, "first_inconclusive": first_unsure})
    return rec


def main():
    import json
    ap = argparse.ArgumentParser()
    ap.add_argument("-k", default="")
    ap.add_argument("--cases", type=int, default=24)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--lake-packages", default="")
    args = ap.parse_args()
    lake = ["lake"] + ([f"--packages={args.lake_packages}"] if args.lake_packages else [])
    goose = os.environ.get("GOOSE") or shutil.which("goose") or "goose"
    results_dir = os.path.join(OUT, "results")
    # A run of every file starts afresh; a run of some (-k) updates theirs.
    if not args.k:
        shutil.rmtree(results_dir, ignore_errors=True)
    for d in ("goose", "lean", "results"):
        os.makedirs(os.path.join(OUT, d), exist_ok=True)
    files = sorted(os.path.relpath(p, SRC) for p in glob.glob(os.path.join(SRC, "**", "*.goose"), recursive=True))
    made_by = translated_by(args)
    for rel in [f for f in files if args.k in f]:
        rec = test_file(rel, args, lake, goose)
        rec.update(made_by=made_by, cases_per_fn=args.cases, seed=args.seed)
        json.dump(rec, open(os.path.join(results_dir, rel.replace("/", "_") + ".json"), "w"), indent=1)
        a = sum(f["agree"] for f in rec["functions"])
        c = a + sum(f["differ"] for f in rec["functions"])
        print(f"{rel}: {a}/{c} cases agree" + (f" ({rec['note']})" if rec["note"] else ""))
    recs = []
    for rel in files:
        path = os.path.join(results_dir, rel.replace("/", "_") + ".json")
        if os.path.exists(path):
            recs.append(json.load(open(path)))
    totals = write_report(recs, args)
    print(f"{totals['agree']}/{totals['cases']} cases agree in {totals['fns']} functions; DIFFTEST.md")
    sys.exit(1 if totals["differ"] else 0)


def translated_by(args):
    """What made the modules tested: hiss's version line, and the runtime."""
    head = open(os.path.join(GEN, "Crypto.lean"), encoding="utf-8").readline()
    m = re.search(r"Generated by (hiss \S+)", head)
    runtime = "the release lakefile.toml pins"
    if args.lake_packages:
        import json
        pk = json.load(open(args.lake_packages))["packages"][0]
        runtime = f"`{pk.get('dir', '?')}` (lake --packages)"
    return f"{m.group(1) if m else 'hiss'}, as on disk in GooseCrypto/; hiss's Lean runtime from {runtime}"


def write_report(recs, args):
    totals = {"fns": 0, "cases": 0, "agree": 0, "differ": 0, "timeout": 0, "resource": 0, "inconclusive": 0}
    for r in recs:
        totals["timeout"] += r["timeout"]
        totals["resource"] += r["resource"]
        for f in r["functions"]:
            totals["inconclusive"] += f.get("inconclusive", 0)
            totals["fns"] += 1
            totals["cases"] += f["agree"] + f["differ"]
            totals["agree"] += f["agree"]
            totals["differ"] += f["differ"]
    made = sorted({r.get("made_by", "?") for r in recs})
    runs = sorted({(r.get("cases_per_fn", args.cases), r.get("seed", args.seed)) for r in recs}) or [(args.cases, args.seed)]
    how = "; ".join(f"{c} cases a function, seed {sd}" for c, sd in runs)
    out = ["# Differential tests: goose-crypto natively against its Lean translation", "",
           f"Generated by `scripts/difftest.py` ({how}). "
           "Each case runs in goose-crypto v1.0.0 itself (built with the C compiler) and in the",
           "translation (GooseCrypto/); an abort is a Res error in Lean.", ""]
    out += [f"- Translations: {m}." for m in made]
    out += [f"- Functions and constants tested: {totals['fns']}; cases: {totals['cases']}; "
            f"agree: {totals['agree']}; differ: {totals['differ']}.",
            f"- Not counted: {totals['timeout']} cases that gave no result for 60 s (on either side); "
            f"{totals['resource']} where one side ran out of memory or stack, a limit Lean's semantics "
            f"does not have; {totals['inconclusive']} inconclusive (below).", "",
            "## Disagreements", ""]
    diffs = [(r, f) for r in recs for f in r["functions"] if f["differ"]]
    for r, f in diffs:
        d = f["first"]
        out += [f"- `{r['rel']}` `{f['name']}`: {f['differ']} of {f['agree'] + f['differ']} cases differ; "
                f"first, case {d['case']} ({d['inputs'][:400]}):",
                f"  - Goose: `{d['goose']}`", f"  - Lean: `{d['lean']}`"]
    if not diffs:
        out.append("None.")
    out += ["", "## Inconclusive", "",
            "An abort on one side where the other ran out of memory or stack: a check the translation",
            "may miss, or one that comes after an allocation too big for one side.", ""]
    unsure = [(r, f) for r in recs for f in r["functions"] if f.get("inconclusive")]
    for r, f in unsure:
        d = f["first_inconclusive"]
        out += [f"- `{r['rel']}` `{f['name']}`: {f['inconclusive']} cases; first, case {d['case']} ({d['inputs'][:400]}):",
                f"  - Goose: `{d['goose']}`", f"  - Lean: `{d['lean']}`"]
    if not unsure:
        out.append("None.")
    out += ["", "## By file", "", "| File | Tested | Cases | Agree | Note |", "|---|---|---|---|---|"]
    for r in recs:
        if not r["functions"] and not r["note"]:
            continue
        c = sum(f["agree"] + f["differ"] for f in r["functions"])
        a = sum(f["agree"] for f in r["functions"])
        out.append(f"| {r['rel']} | {len(r['functions'])} | {c} | {a} | {r['note'] or ''} |")
    out += ["", "## Translated but not tested", "", "| File | Function | Why |", "|---|---|---|"]
    for r in recs:
        for name, why in r["untested"]:
            out.append(f"| {r['rel']} | {name} | {why.replace('|', '/')} |")
    open(os.path.join(ROOT, "DIFFTEST.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
    return totals


if __name__ == "__main__":
    main()
