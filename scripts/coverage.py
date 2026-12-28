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
with the skip it waits on. `extern fn` declarations are no functions and are
counted apart, those hiss declares `opaque` (newer hiss) and those it skips;
so are the other declarations a newer hiss leaves out, each reported ("--
hiss: skipped struct NAME: REASON (FILE:LINE:COL)"), by kind and cause."""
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
DECL_KINDS = {"struct": "structs", "enum": "enums", "type": "type aliases", "const": "constants",
              "let": "constants", "var": "global variables"}
DECL_SKIP = re.compile(r"^-- hiss: skipped (struct|enum|type|const|let|var) (\S+): (.*) \(([^()\n]*):(\d+):(\d+)\)$",
                       re.M)
OPAQUE = re.compile(r"^-- hiss: opaque («[^»\n]+»|[\w']+): (.*) \(([^()\n]*):(\d+):(\d+)\)$", re.M)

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
    ("assignment to global mutable variable", "assignment to a global mutable variable"),
    ("calls extern fn", "a call to an extern fn with effects (hiss lean --io)"),
    ("struct literal", "struct literal"),
    ("constant", "a constant hiss does not declare"),
]
DROPPED = ": a struct hiss leaves out, for a field's type"


def base_of(d, names):
    """The Goose function a Lean definition translates: itself, an overload
    or generic copy name__..., a function a namespace qualifies written
    ns__name where its name clashes with another declaration's, or a name
    hiss primes because Lean reads it otherwise (get')."""
    unprime = lambda n: n[:-1] if n.endswith("'") and n[:-1] in names else n
    d = d.strip("«»")
    head, _, tail = d.partition("__")
    if unprime(head) not in names and tail and unprime(tail.split("__")[0]) in names:
        return unprime(tail.split("__")[0])
    return unprime(head)


def is_extern_skip(why):
    """Whether a skip is an extern fn's ("extern fn", or newer hiss's "extern
    fn with effects (use --io)")."""
    return re.sub(r"^(unsupported )+", "", why.strip()).startswith("extern fn")


def type_kind(t):
    """family(t), with the kinds it leaves as written grouped."""
    f = family(t)
    if f != t.replace("const ", "").strip():
        return f
    if "&<" in t:
        return "a reference into a pool (`T&<u32 in a>`)"
    if re.search(r"\s(?:in\??|upto)\s", t):
        return "an index type (`T in a`, `T upto a`)"
    if "?" in t:
        return "optional (`T?`)"
    if "<" in t:
        return "a generic type's instance (`T<...>`)"
    return "another type"


def decl_reason_of(text):
    """A left-out declaration's reason by its cause, as gslib-lean counts it:
    a struct's field, or an enum variant's, by the kind of its type; a type
    alias by what it aliases; a constant's initializer or type by what stops
    it."""
    text = re.sub(r"^(unsupported )+", "", text.strip())
    m = re.match(r"^(field|variant) [\w.']+: (?:field [\w']+: ?)?(.*)$", text)
    if m:
        what = "a field" if m.group(1) == "field" else "a variant's field"
        return what + " of type: " + (type_kind(m.group(2)) if m.group(2).strip() else "padding")
    m = re.match(r"^aliased type (.+)$", text)
    if m:
        return "an alias of: " + type_kind(m.group(1).split(": ")[0])
    m = re.match(r"^initializer: (.+)$", text)
    if m:
        inner = m.group(1)
        if inner.startswith("call to "):
            return "an initializer: a call"
        if inner.endswith(", which may abort"):
            return "an initializer: one that may abort"
        if inner.startswith("unknown identifier"):
            return "an initializer: an unknown name"
        return "an initializer: " + inner.split(": ")[0]
    m = re.match(r"^type (.+?)(?:: (.+))?$", text)
    if m:
        why = m.group(2) or ""
        return "its type: " + ("an unknown type" if why.startswith("unknown type")
                               else "a struct hiss leaves out" if why.startswith("field ")
                               else type_kind(m.group(1)) if not why else why.split(": ")[0])
    return text.split(": ")[0]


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
                if cause in ("parameter type", "return type", "local type", "struct literal") and ": field " in text:
                    return cause + DROPPED
                return cause
        # Another reason: without the subject newer hiss names after a colon.
        return re.sub(r"`[^`]*`", "`…`", text.split(": ")[0]).strip()

    rows, reasons, totals = [], collections.Counter(), collections.Counter()
    types = {"parameter type": collections.Counter(), "return type": collections.Counter()}
    families = {"parameter type": collections.Counter(), "return type": collections.Counter()}
    decls, decl_reasons, extern_reasons = collections.Counter(), collections.Counter(), collections.Counter()
    for f in files:
        names = list(dict.fromkeys(fns[f]))
        mod = module_of(f)
        lean = os.path.join(ROOT, "GooseCrypto", mod + ".lean")
        text = open(lean, encoding="utf-8").read() if os.path.exists(lean) else ""
        defs = {base_of(d, names) for d in DEF.findall(text)}
        # Following imports, a module holds the other files' declarations too.
        own = lambda src, f=f: os.path.normpath(src) in (os.path.join("goose-crypto", f), f)
        for kind, name, why, src, line, col in DECL_SKIP.findall(text):
            if own(src):
                decls[DECL_KINDS[kind]] += 1
                decl_reasons[(DECL_KINDS[kind], decl_reason_of(why))] += 1
        totals["externs_opaque"] += sum(1 for name, why, src, line, col in OPAQUE.findall(text) if own(src))
        skipped = {}
        for name, why, src, line, col in SKIP.findall(text):
            name = base_of(name, names)
            if is_extern_skip(why):
                if own(src):
                    totals["externs"] += 1
                    extern_reasons[re.sub(r"^(unsupported )+", "", why.strip())] += 1
                continue
            if name in names and name not in skipped:
                skipped[name] = reason_of(why, f)
                kind = skipped[name].split(":")[0]   # a struct left out: its parameter or return type
                if kind in types:
                    t = type_at(os.path.join(ROOT, src), int(line), int(col), kind)
                    types[kind][t] += 1
                    families[kind][family(t)] += 1
        done = [n for n in names if n in defs and n not in skipped]
        counts = collections.Counter(skipped.values())
        for r, c in counts.items():
            reasons[r] += c
        dotted = "GooseCrypto." + mod.replace("/", ".")
        status = "no output" if not text else (
            "fails: " + failed[dotted] if dotted in failed else "ok" if finished or not lake_log else "unknown")
        main_reason = next((r for r, _ in counts.most_common() if r != "calls a skipped function"), "")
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
           (f"- `extern fn` declarations, not counted as functions: {totals['externs'] + totals['externs_opaque']}; "
            f"declared `opaque` {totals['externs_opaque']}, skipped {totals['externs']}"
            + (f" ({', '.join(r for r, _ in extern_reasons.most_common(2))})" if totals["externs"] else "") + "."
            if totals["externs"] or totals["externs_opaque"] else None),
           (f"- Other declarations left out, each reported: "
            + ", ".join(f"{c} {k}" for k, c in decls.most_common()) + "." if decls else None),
           f"- Lean: {totals['ok']} of {len(files)} modules compile." if lake_log else "", "",
           "## Why functions are skipped", "", "| Reason | Functions |", "|---|---|"]
    for r, c in reasons.most_common():
        out.append(f"| {r} | {c} |")
    for why in ("parameter type", "return type"):
        out += ["", f"### The types behind \"{why}\"", "", "| Kind | Functions | Most common |", "|---|---|---|"]
        for fam, c in families[why].most_common():
            common = [t for t, _ in types[why].most_common() if family(t) == fam][:3]
            out.append(f"| {fam} | {c} | {', '.join('`' + t.replace('|', '\\|') + '`' for t in common)} |")
    if decl_reasons:
        out += ["", "## Why other declarations are left out", "", "| Kind | Reason | Declarations |", "|---|---|---|"]
        for (k, r), c in decl_reasons.most_common():
            out.append(f"| {k} | {r.replace('|', chr(92) + '|')} | {c} |")
    out += ["", "## By file", "", "| File | Functions | Translated | Skipped | Lean | Main reason |",
            "|---|---|---|---|---|---|"]
    for f, n, d, s, st, why in rows:
        out.append(f"| {f} | {n} | {d} | {s} | {st} | {why} |")
    open(os.path.join(ROOT, "COVERAGE.md"), "w", encoding="utf-8").write("\n".join(l for l in out if l is not None) + "\n")
    print(f"{totals['done']}/{totals['fns']} translated, {totals['skipped']} skipped"
          + (f", {totals['ok']}/{len(files)} modules compile" if lake_log else ""))


if __name__ == "__main__":
    main()
