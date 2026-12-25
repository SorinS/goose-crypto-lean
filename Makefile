# goose-crypto-lean: goose-crypto's sources through hiss to Lean 4.
#
#   make            this help
#   make all        gen, test and coverage
#   make gen        hiss on every goose-crypto/*.goose (FOLLOW=1: following imports)
#   make build      lake build: every module and the tests
#   make test       the tests alone (Tests/)
#   make coverage   COVERAGE.md, from a lake build of everything (build.log)
#   make check      gen, then fail if GooseCrypto/ differs from what is committed
#   make clean      lake's build output and build.log
#
# HISS is the translator: ../hiss.git/bin/hiss beside this repository, or
# say which (make gen HISS=../hiss-dev.git/bin/hiss). LAKE and PYTHON are
# the other tools.

HISS   ?= ../hiss.git/bin/hiss
LAKE   ?= lake
PYTHON ?= python3

.PHONY: help all gen build test coverage check clean

# The lines above that start "#   make", and the translator in use.
help:
	@sed -n 's/^#   //p' Makefile
	@echo
	@echo "HISS=$(HISS) (another: make gen HISS=path/to/hiss)"

all: gen test coverage

gen:
	HISS=$(HISS) FOLLOW=$(FOLLOW) ./scripts/gen.sh

build:
	$(LAKE) build

test:
	$(LAKE) build Tests

# lake build fails while some translations do not compile: the log says
# which, and coverage.py reads it.
coverage:
	$(LAKE) build > build.log 2>&1 || true
	$(PYTHON) scripts/coverage.py build.log

check: gen
	git diff --exit-code --stat -- GooseCrypto GooseCrypto.lean

clean:
	$(LAKE) clean
	rm -f build.log
