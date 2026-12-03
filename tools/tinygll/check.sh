#!/bin/bash
#
# check.sh — check tinyGLL's two engines (LazyCNP.md, section 6).
#
# Translates ApusApus's test grammars to tinyGLL (translate.py) and parses every case with
# LazyCNP, with CNP, and with reference/ (CNP frozen on 2026-11-21, on the grammar as written).
# LazyCNP must agree with CNP in acceptance, derivations and every yield, in five runs (each process
# hashes with a new seed, so each run processes descriptors in another order: lazy CNP's choices
# depend on that order, its result must not). CNP must agree with the reference in acceptance and
# in the derivation trees themselves; their yields may differ in dead wood, since both engines run
# on the factored grammar (Factor.swift), which predicts differently. Also reports where tinyGLL
# differs from ApusApus's pass/fail expectations, and the descriptors and clusters each made.
#
# Usage: tools/tinygll/check.sh        (from anywhere; builds into a temporary folder)

set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

python3 "$here/translate.py" "$root/ApusApusTests/CoreGrammarTests.swift" "$root/ApusApusTests/LL1DetectionTests.swift" \
    "$root/ApusApusTests/OracleDisambiguationTests.swift" > "$work/corpus.json"

build() {  # $1 = output, $2 = engine class, $3... = engine files
    local out="$1" class="$2"; shift 2
    echo "typealias Engine = $class" > "$work/engine-$class.swift"
    swiftc -O -suppress-warnings -module-name tinyGLLCheck -default-isolation MainActor -o "$out" "$here/main.swift" "$here/corpus.swift" \
        "$work/engine-$class.swift" "$@"
}
live() { echo "$root/tinyGLL/Parser.swift" "$root/tinyGLL/Factor.swift" "$root/tinyGLL/$1.swift" "$root/tinyGLL/Prediction.swift" "$root/tinyGLL/extensions.swift" "$root/tinyGLL/Derivation.swift"; }
build "$work/lazy" LazyCNP $(live LazyCNP)
build "$work/cnp" CNP $(live CNP)
build "$work/reference" Parser "$here/reference/Engine.swift" "$here/reference/Prediction.swift" "$here/reference/extensions.swift" "$here/reference/Derivation.swift"

echo "CNP:";        "$work/cnp" "$work/corpus.json" > "$work/cnp.txt"
echo "reference:";  "$work/reference" "$work/corpus.json" > "$work/reference.txt"
echo "LazyCNP:";    "$work/lazy" "$work/corpus.json" > "$work/lazy.txt"
for run in 2 3 4 5; do "$work/lazy" "$work/corpus.json" > "$work/lazy$run.txt" 2>/dev/null; done

same() {  # $1, $2 = names of two outputs
    if cmp -s "$work/$1.txt" "$work/$2.txt"; then
        echo "IDENTICAL $1 and $2: acceptance, derivations and every yield, on $(wc -l < "$work/$1.txt" | tr -d ' ') inputs"
    else
        echo "DIFFERENT $1 and $2 on $(diff "$work/$1.txt" "$work/$2.txt" | grep -c '^<') inputs; the first:"
        diff "$work/$1.txt" "$work/$2.txt" | head -6 | cut -c1-300
        exit 1
    fi
}
for run in "" 2 3 4 5; do same "lazy$run" cnp; done

# Acceptance and the derivation trees (their number and digest): each line without its yields.
trees() { sed -E 's/^(.*" (true|false) [0-9]+ #[0-9]+).*$/\1/' "$work/$1.txt" > "$work/$1.trees"; }
trees cnp; trees reference
if cmp -s "$work/cnp.trees" "$work/reference.trees"; then
    echo "IDENTICAL cnp and reference: acceptance and derivation trees, on $(wc -l < "$work/cnp.trees" | tr -d ' ') inputs"
else
    echo "DIFFERENT cnp and reference on $(diff "$work/cnp.trees" "$work/reference.trees" | grep -c '^<') inputs; the first:"
    diff "$work/cnp.trees" "$work/reference.trees" | head -6
    exit 1
fi
