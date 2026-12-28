# goose-crypto-lean: goose-crypto's sources through hiss to Lean 4.
#
#   make            this help
#   make all        gen, test and coverage
#   make gen        hiss on every goose-crypto/*.goose (FOLLOW=1: following imports)
#   make build      lake build: every module and the tests
#   make test       the tests alone (Tests/)
#   make coverage   COVERAGE.md, from a lake build of everything (build.log)
#   make check      gen, then fail if GooseCrypto/ differs from what is committed
#   make difftest   each translated function natively and in Lean on random inputs (DIFFTEST.md; CASES=24; K=text: again for the files whose path has it, the rest kept)
#   make clean      lake's build output and build.log
#
# HISS is the translator: ../hiss-dev.git/bin/hiss beside this repository,
# the fork's dev branch, or say which (make gen HISS=/tmp/hiss-x/bin/hiss).
# HISS_LEAN takes hiss's Lean runtime from a checkout's lean/ instead of the
# commit lakefile.toml pins, for a translator other than that commit's (make
# all HISS=/tmp/hiss-x/bin/hiss HISS_LEAN=/tmp/hiss-x/lean, a worktree of
# hiss-dev.git). LAKE, GO and PYTHON are the other tools.

HISS   ?= ../hiss-dev.git/bin/hiss
LAKE   ?= lake
PYTHON ?= python3
GO     ?= go
CASES  ?= 24
HISS_LEAN ?=

# With HISS_LEAN, every lake call takes the runtime from there.
LAKEX    = $(LAKE) $(if $(HISS_LEAN),--packages=build/hiss-packages.json)
OVERRIDE = $(if $(HISS_LEAN),override)

.PHONY: help all gen build test coverage check difftest override clean

# The lines above that start "#   make", and the translator in use.
help:
	@sed -n 's/^#   //p' Makefile
	@echo
	@echo "HISS=$(HISS) (another: make gen HISS=path/to/hiss)"

all: gen test coverage

gen:
	HISS=$(HISS) FOLLOW=$(FOLLOW) ./scripts/gen.sh

build: $(OVERRIDE)
	$(LAKEX) build

test: $(OVERRIDE)
	$(LAKEX) build Tests

# lake build fails while some translations do not compile: the log says
# which, and coverage.py reads it.
coverage: $(OVERRIDE)
	$(LAKEX) build > build.log 2>&1 || true
	$(PYTHON) scripts/coverage.py build.log

check: gen
	git diff --exit-code --stat -- GooseCrypto GooseCrypto.lean

difftest: $(OVERRIDE)
	$(GO) run scripts/difftest.go -cases $(CASES) $(if $(K),-k $(K)) $(if $(HISS_LEAN),-lake-packages build/hiss-packages.json)

override:
	@mkdir -p build
	@$(PYTHON) scripts/lake_override.py $(HISS_LEAN) > build/hiss-packages.json

clean:
	$(LAKE) clean
	rm -rf build.log build
