# goose-crypto-lean

goose-crypto's Goose sources translated to Lean 4 by
[hiss](https://github.com/Lemon4ksan/hiss), Senya's Goose-to-Lean translator,
and the translations checked against test vectors.

- `goose-crypto/`: goose-crypto 1.0.0's library sources (tag v1.0.0,
  03ddabd), unchanged, at their paths in that repository.
- `GooseCrypto/`: one Lean module per source, written by `scripts/gen.sh`;
  `goose-crypto/bignum/chacha20.goose` is `GooseCrypto.Bignum.Chacha20`.
  The functions hiss cannot translate yet are listed at the top of each
  module, with the reason.
- `Tests/`: translations against test vectors, as proofs (`decide`) or as
  checks the compiler runs (`#guard`).
- `COVERAGE.md`: what hiss translates of each file, and why it skips the
  rest (`scripts/coverage.py`).

```
make            # this help
make all        # gen, test and coverage
make gen        # hiss on every goose-crypto/*.goose (FOLLOW=1: following imports)
make build      # lake build: every module and the tests
make test       # the tests alone
make coverage   # COVERAGE.md, from a lake build of everything
make check      # gen, then fail if GooseCrypto/ differs from what is committed
make difftest   # each translated function natively and in Lean on random inputs
make clean      # lake's build output
```

The translator is `../hiss.git/bin/hiss` beside this repository, or
`make gen HISS=path/to/hiss`. Lake fetches hiss's Lean runtime (`Hiss`) at
the release that wrote the modules, v0.6.0, and all 75 modules compile with
it. Should a translation not compile, `make build` fails and `COVERAGE.md`
lists it.

A translator newer than that release can need the runtime that came with
it: `HISS_LEAN` takes it from a hiss checkout's `lean/` instead, through
`lake --packages`, and leaves `lakefile.toml` alone
(`make all HISS=../hiss.git/bin/hiss HISS_LEAN=../hiss.git/lean`).

## Differential tests

A translation that compiles is well typed, not necessarily faithful: hiss is
not verified. `scripts/difftest.go` (`make difftest`, which needs Go; it
uses the standard library only) runs each translated function on random
inputs twice, natively in goose-crypto v1.0.0 itself
and in its Lean translation, and compares the results case by case, aborts
included (a Goose abort is a Res error in Lean). It takes the functions
whose parameters and results are integers, bools and arrays of them; a
mutable parameter is compared after the call, as hiss returns it.
`DIFFTEST.md` has the results, and the functions left out with the reason.

A case that gives no result for 60 seconds is not counted, nor one that runs
out of memory or stack on one side, a limit Lean's semantics does not have;
an abort on one side where the other ran out is listed as inconclusive.
Each file's results are kept in `build/difftest/results/`, so
`make difftest K=bignum/mldsa` tests the files whose path has that text
again and rewrites `DIFFTEST.md` with the others' results kept. The drivers,
a Goose program and a Lean one for each file, and their logs are in
`build/difftest/`.

On hiss 0.6.0's translations, 8,801 of 8,804 cases agree in 572
functions. The 3 that differ are tls/schedule.goose's `set48`, which
appends to a `u8[..48]`: past 48 bytes Goose aborts and the translation
goes on. hiss 0.6.0 emits a bounded buffer's growth unchecked; the fix,
found by this test, is merged upstream (hiss #13) for the next release. Two cases time out on both sides: `chunk_of` with base 0
or 1 loops forever in Goose too, a base its callers never pass.

## ChaCha20

`Tests/Bignum/Chacha20.lean` holds goose-crypto's ChaCha20 core against
RFC 8439 and goose-crypto's own vectors:

- proved by the kernel: the quarter round (§2.1.1), the twenty rounds and
  the four-block kernel's first block (§2.3.2), and the 32-bit counter's limit;
- checked: the four-block kernel's other blocks, HChaCha20 and XChaCha20's
  keys (draft-irtf-cfrg-xchacha), and Poly1305's clamped key (§2.5.2).

`chacha20_block` itself is not translated yet: its store helper writes
through a slice of its argument, which hiss does not take.
