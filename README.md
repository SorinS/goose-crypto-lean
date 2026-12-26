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
make clean      # lake's build output
```

The translator is `../hiss.git/bin/hiss` beside this repository, or
`make gen HISS=path/to/hiss`. Lake fetches hiss's Lean runtime (`Hiss`) at
the release that wrote the modules, v0.6.0, and all 75 modules compile with
it. Should a translation not compile, `make build` fails and `COVERAGE.md`
lists it.

## ChaCha20

`Tests/Bignum/Chacha20.lean` holds goose-crypto's ChaCha20 core against
RFC 8439 and goose-crypto's own vectors:

- proved by the kernel: the quarter round (§2.1.1), the twenty rounds and
  the four-block kernel's first block (§2.3.2), and the 32-bit counter's limit;
- checked: the four-block kernel's other blocks, HChaCha20 and XChaCha20's
  keys (draft-irtf-cfrg-xchacha), and Poly1305's clamped key (§2.5.2).

`chacha20_block` itself is not translated yet: its store helper writes
through a slice of its argument, which hiss does not take.
