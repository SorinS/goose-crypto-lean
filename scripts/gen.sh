#!/bin/sh
# Translates every goose-crypto/*.goose (goose-crypto's sources, unchanged,
# at their paths in that repository) to Lean with hiss, Senya's
# Goose-to-Lean translator (https://github.com/Lemon4ksan/hiss): one module
# per file, GooseCrypto/<Path>.lean (goose-crypto/bignum/chacha20.goose is
# GooseCrypto.Bignum.Chacha20), and GooseCrypto.lean importing them all.
# Each file alone: a call into another goose-crypto module is skipped;
# with FOLLOW=1, hiss follows the imports and each module also holds what
# its file needs from the others.
#
#   [FOLLOW=1] scripts/gen.sh [path/to/hiss]
#
# The translator is the argument, else $HISS, else ../hiss-dev.git/bin/hiss
# beside this repository. scripts/coverage.py reports what was translated.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
hiss=${1:-${HISS:-$here/../hiss-dev.git/bin/hiss}}
cd "$here"
follow=""
[ -n "$FOLLOW" ] && follow="--follow-imports --root goose-crypto"
rm -rf GooseCrypto
: > GooseCrypto.lean.new
find goose-crypto -name '*.goose' | sort | while read -r src; do
    rel=${src#goose-crypto/}
    # bignum/chacha20.goose -> Bignum/Chacha20; x509/cms_env.goose -> X509/CmsEnv
    mod=$(echo "${rel%.goose}" | awk -F/ '{ for (i = 1; i <= NF; i++) { n = split($i, w, "_"); s = "";
        for (j = 1; j <= n; j++) s = s toupper(substr(w[j], 1, 1)) substr(w[j], 2); $i = s } } 1' OFS=/)
    out=GooseCrypto/$mod.lean
    mkdir -p "$(dirname "$out")"
    if "$hiss" lean "$src" -o "$out" --namespace "GooseCrypto.$(echo "$mod" | tr / .)" $follow > /dev/null 2>&1 && [ -f "$out" ]; then
        echo "import GooseCrypto.$(echo "$mod" | tr / .)" >> GooseCrypto.lean.new
    else
        echo "hiss failed on $src" >&2
        rm -f "$out"
    fi
done
mv GooseCrypto.lean.new GooseCrypto.lean
