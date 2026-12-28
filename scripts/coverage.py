#!/usr/bin/env python3
"""coverage.py [LAKE_LOG]: what hiss translated of goose-crypto, as
COVERAGE.md. For each goose-crypto/*.goose: its functions, the ones
GooseCrypto/<Path>.lean defines (scripts/gen.sh), the ones hiss skipped
and why (the "-- hiss: skipped NAME: REASON (FILE:LINE:COL)" lines at the
top of each module). With LAKE_LOG, a `lake build` log, also whether each
module compiles.

A skip's reason is hiss's own, counted by its cause: without the name,
type or field newer hiss puts after it ("parameter type const Conn&:
field Conn.kx: Kex" is a parameter type, of a struct hiss leaves out for
a field's type), as gslib-lean counts. A call to an unknown function is
split into the cpu module's C kernels, a function of another goose-crypto
module (each file is translated alone), the Goose standard library, and
anything else. "Calls a skipped function" is counted apart: it goes away
with the skip it waits on."""
import collections
import glob
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SRC = os.path.join(ROOT, "goose-crypto")

FN = re.compile(r"^(?:(?:inline|simd|export|recursive|checkfree)\s+)*fn\s+(?:\w+::)?(\w+)\s*[<(]", re.M)
DEF = re.compile(r"^(?:(?:private|protected|partial|noncomputable)\s+)*def\s+(«[^»]+»|[\w']+)", re.M)
SKIP = re.compile(r"^-- hiss: skipped («[^»\n]+»|[\w']+): (.*) \(([^()\n]*):(\d+):(\d+)\)$", re.M)
UNKNOWN = re.compile(r"call to unknown or stdlib fn ([\w:]+)")

# The reasons hiss writes with what they are about after them, and the
# cause each is counted under; the specific prefixes before the general.
SUBJECT = [
    ("calls skipped fn", "calls a skipped function"),
    ("parameter type", "parameter type"),
    ("return type", "return type"),
    ("local type", "local type"),
    ("unknown identifier", "unknown identifier"),
    ("unresolved qualified symbol", "unresolved qualified symbol"),
    ("field default", "field default"),
    ("default value of", "default value"),
    ("default argument", "default argument"),
    ("write through reference binding", "write through reference binding"),
    ("write through for &x binder", "write through a for &x binder"),
    ("variant payload binder", "variant payload binder"),
    ("construct hiss does not parse", "a construct hiss does not parse"),
    ("global mutable variable", "global mutable variable"),
]
DROPPED = ": a struct hiss leaves out, for a field's type"


def base_of(d, names):
    """The Goose function a Lean definition translates: itself, an overload
    or generic copy name__..., or a name hiss primes because Lean reads it
    otherwise (get')."""
    d = d.strip("«»").split("__")[0]
    return d[:-1] if d.endswith("'") and d[:-1] in names else d


def type_at(path, line, col, why):
    """The type hiss points at for a "parameter type" or "return type" skip."""
    try:
        text = open(path, encoding="utf-8").read().splitlines()[line - 1][col - 1:]
    except (OSError, IndexError):
        return "?"
    if why == "return type":
        return text.split("{")[0].strip()
    m = re.match(r"\s*\w+\s*:\s*", text)
    rest, depth, out = (text[m.end():] if m else text), 0, ""
    for ch in rest:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            if depth == 0:
                break
            depth -= 1
        elif ch == "," and depth == 0:
            break
        out += ch
    return out.strip()


def family(t):
    """What kind of type t is, for the report."""
    b = t.replace("const ", "").strip()
    if "," in b:
        return "several results, one of them unsupported"
    if re.search(r"\[>\.\.\]", b):
        return "growable array (`T[>..]`)"
    if re.search(r"\[\.\.\d+\]", b):
        return "bounded array (`T[..N]`)"
    if re.search(r"\[\d+\]", b):
        return "fixed array (`T[N]`)"
    if "[:]" in b:
        return "slice (`T[:]`)"
    if "::" in b:
        return "a struct of another module (`ns::T`)"
    if b.endswith("&"):
        return "reference (`T&`)"
    if re.fullmatch(r"[A-Z]\w*", b):
        return "a struct (`T`)"
    return b


def module_of(rel):
    """bignum/cms_env.goose -> Bignum/CmsEnv, as scripts/gen.sh names it."""
    parts = rel[:-len(".goose")].split("/")
    return "/".join("".join(w[:1].upper() + w[1:] for w in p.split("_")) for p in parts)


def main():
    lake_log = sys.argv[1] if len(sys.argv) > 1 else None
    files = sorted(os.path.relpath(p, SRC) for p in glob.glob(os.path.join(SRC, "**", "*.goose"), recursive=True))
    fns = {f: FN.findall(open(os.path.join(SRC, f), encoding="utf-8").read()) for f in files}
    defined_in = collections.defaultdict(set)
    for f, names in fns.items():
        for n in names:
            defined_in[n].add(f)

    # Which modules failed, from the log of a finished `lake build`. Lake
    # prints no line for a module its cache already holds, but builds a
    # failed one again each time: a module compiles unless it failed.
    failed, finished = {}, False
    if lake_log:
        log = open(lake_log, encoding="utf-8", errors="replace").read()
        finished = "Build completed" in log or "logged failures" in log
        for m in re.findall(r"^✖ \[\d+/\d+\] Building (GooseCrypto\.[\w.]+)", log, re.M):
            path = m.replace(".", "/") + ".lean"
            err = re.search(r"^error: " + re.escape(path) + r":\d+:\d+: (.*)$", log, re.M)
            failed[m] = err.group(1)[:90] if err else "failed"

    def reason_of(text, f):
        text = re.sub(r"^(unsupported )+", "", text.strip())
        m = UNKNOWN.search(text)
        if m:
            callee = m.group(1)
            if callee.startswith("cpu::"):
                return "call into the cpu module's C kernels"
            base = callee.split("::")[-1]
            if defined_in.get(base, set()) - {f}:
                return "call into another goose-crypto module"
            if "::" not in callee or callee.startswith("std::"):
                return "call into the Goose standard library"
            return "call to an unknown function"
        for prefix, cause in SUBJECT:
            if text == prefix or text.startswith(prefix + " ") or text.startswith(prefix + ":"):
                if cause in ("parameter type", "return type", "local type") and ": field " in text:
                    return cause + DROPPED
                return cause
        return text

    rows, reasons, totals = [], collections.Counter(), collections.Counter()
    types = {"parameter type": collections.Counter(), "return type": collections.Counter()}
    families = {"parameter type": collections.Counter(), "return type": collections.Counter()}
    for f in files:
        names = list(dict.fromkeys(fns[f]))
        mod = module_of(f)
        lean = os.path.join(ROOT, "GooseCrypto", mod + ".lean")
        text = open(lean, encoding="utf-8").read() if os.path.exists(lean) else ""
        defs = {base_of(d, names) for d in DEF.findall(text)}
        skipped = {}
        for name, why, src, line, col in SKIP.findall(text):
            name = base_of(name, names)
            if name in names and name not in skipped:
                skipped[name] = reason_of(why, f)
                kind = skipped[name].split(":")[0]   # a struct left out: its parameter or return type
                if kind in types:
                    t = type_at(os.path.join(ROOT, src), int(line), int(col), kind)
                    types[kind][t] += 1
                    families[kind][family(t)] += 1
        done = [n for n in names if n in defs and n not in skipped]
        own = collections.Counter(skipped.values())
        for r, c in own.items():
            reasons[r] += c
        dotted = "GooseCrypto." + mod.replace("/", ".")
        status = "no output" if not text else (
            "fails: " + failed[dotted] if dotted in failed else "ok" if finished or not lake_log else "unknown")
        main_reason = next((r for r, _ in own.most_common() if r != "calls a skipped function"), "")
        rows.append((f, len(names), len(done), len(skipped), status, main_reason))
        totals["fns"] += len(names)
        totals["done"] += len(done)
        totals["skipped"] += len(skipped)
        totals["ok"] += status == "ok"

    out = ["# What hiss translates of goose-crypto", "",
           "Generated by `scripts/coverage.py` from `GooseCrypto/` (`scripts/gen.sh`: hiss on each",
           "goose-crypto 1.0.0 source alone)" + (" and a `lake build` log." if lake_log else "."), "",
           f"- Functions: {totals['fns']}; translated {totals['done']} "
           f"({100 * totals['done'] // max(totals['fns'], 1)}%); skipped {totals['skipped']}.",
           f"- Lean: {totals['ok']} of {len(files)} modules compile." if lake_log else "", "",
           "## Why functions are skipped", "", "| Reason | Functions |", "|---|---|"]
    for r, c in reasons.most_common():
        out.append(f"| {r} | {c} |")
    for why in ("parameter type", "return type"):
        out += ["", f"### The types behind \"{why}\"", "", "| Kind | Functions | Most common |", "|---|---|---|"]
        for fam, c in families[why].most_common():
            common = [t for t, _ in types[why].most_common() if family(t) == fam][:3]
            out.append(f"| {fam} | {c} | {', '.join('`' + t.replace('|', '\\|') + '`' for t in common)} |")
    out += ["", "## By file", "", "| File | Functions | Translated | Skipped | Lean | Main reason |",
            "|---|---|---|---|---|---|"]
    for f, n, d, s, st, why in rows:
        out.append(f"| {f} | {n} | {d} | {s} | {st} | {why} |")
    open(os.path.join(ROOT, "COVERAGE.md"), "w", encoding="utf-8").write("\n".join(l for l in out if l is not None) + "\n")
    print(f"{totals['done']}/{totals['fns']} translated, {totals['skipped']} skipped"
          + (f", {totals['ok']}/{len(files)} modules compile" if lake_log else ""))


if __name__ == "__main__":
    main()
