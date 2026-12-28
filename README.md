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

The translator is `../hiss-dev.git/bin/hiss` beside this repository, or
`make gen HISS=path/to/hiss`: hiss on the `dev` branch of the user's fork
(github.com/SorinS/hiss), 0.7.0 with our fixes, which says `hiss
0.7.0+dev`. Lake fetches hiss's Lean runtime (`Hiss`) at the commit that
wrote the modules, dev's ce5a3c7, which lakefile.toml pins by SHA (the
branch only moves forward, so the commit stays fetchable), and all 75
modules compile with it. Should a translation not compile, `make build`
fails and `COVERAGE.md` lists it. A source hiss exits 1 on, reporting
errors in it, still counts with the module hiss wrote.

Another translator can need the runtime that came with it: `HISS_LEAN`
takes it from a hiss checkout's `lean/` instead, through `lake --packages`,
and leaves `lakefile.toml` alone (`make all HISS=/tmp/hiss-x/bin/hiss
HISS_LEAN=/tmp/hiss-x/lean`, a worktree of hiss-dev.git at another commit).

With dev at ce5a3c7, hiss translates 527 of goose-crypto's 2133 functions
(24%), Lean rejects none of them, all 75 modules compile, and the tests pass
as they were. dev at 8d3a7cc translated 525, and 0.6.0 521, also with all
75 modules compiling. 8d3a7cc's four more than 0.6.0 are
bignum/slhdsa.goose's `slhdsa_name` and `slhdsa_set_of_name`, x509.goose's
`slhdsa_oid` and x509/constraints.goose's `strip_dot`, which 0.6.0 skipped
for non-byte indexing or for calling such a function; ce5a3c7's two more
are bignum/bcrypt.goose's `bcrypt_b64_value` and ssh/keys.goose's
`rsa_hash`, which use constants hiss declares now. Nothing an earlier hiss
translated is skipped.

`COVERAGE.md` counts skip reasons by cause, as gslib-lean does: dev names
the type and, for a struct it leaves out, the field that sinks it
("parameter type const Conn&: field Conn.kx: Kex"), which is 346 of the 1606
skips. Since ce5a3c7 hiss also reports each other declaration it leaves
out, and `COVERAGE.md` counts them by kind and cause: 31 structs, 16
constants and 9 global variables. goose-crypto's 41 `extern fn`s (39 of
them the cpu module's C kernels, 2 in x509/pool.goose) have effects, which
hiss declares only with `--io`, so it skips them, and the 34 functions that
call them.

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

On dev's translations at ce5a3c7, all 9,456 cases agree, in 1086 functions
and constants. Two cases time out on both sides: `chunk_of` with base 0 or 1
loops forever in Goose too, a base its callers never pass. dev at 8d3a7cc
tested 576 (8,900 cases, all agreeing); ce5a3c7 declares every constant it
translates, used or not, and 508 more constants are tested (a case each),
with ce5a3c7's two more functions; every function tested before agrees as
it did.

With hiss 0.6.0, 8,801 of 8,804 cases agreed, in 572 functions. The 3 that
differed were tls/schedule.goose's `set48`, which appends to a `u8[..48]`:
past 48 bytes Goose aborts, and the translation went on. hiss 0.6.0 emitted
a bounded buffer's growth unchecked; the fix, found by this test, is hiss
#13, in 0.7.0 and so in dev, where `set48` checks the bound
(`Hiss.appendBounded`) and agrees. dev's four more functions agree in all
their cases, and every other function agrees as it did.

## ChaCha20

`Tests/Bignum/Chacha20.lean` holds goose-crypto's ChaCha20 core against
RFC 8439 and goose-crypto's own vectors:

- proved by the kernel: the quarter round (§2.1.1), the twenty rounds and
  the four-block kernel's first block (§2.3.2), and the 32-bit counter's limit;
- checked: the four-block kernel's other blocks, HChaCha20 and XChaCha20's
  keys (draft-irtf-cfrg-xchacha), and Poly1305's clamped key (§2.5.2).

`chacha20_block` itself is not translated yet: its store helper writes
through a slice of its argument, which hiss does not take.
