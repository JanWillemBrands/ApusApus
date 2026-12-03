#!/bin/bash
#
# check-generated.sh — check tinyGLL's generated LazyCNP parser (GenerateLazy.swift).
#
# For every grammar of the corpus (corpus.swift: the translated ApusApus test grammars plus the
# hand-made ones), generates the LazyCNP parser, compiles it, and parses the grammar's inputs
# with it. Acceptance and every yield must be identical to the interpreted LazyCNP's.
#
# Usage: tools/tinygll/check-generated.sh    (from anywhere; builds into a temporary folder)

set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

python3 "$here/translate.py" "$root/ApusApusTests/CoreGrammarTests.swift" "$root/ApusApusTests/LL1DetectionTests.swift" \
    "$root/ApusApusTests/OracleDisambiguationTests.swift" > "$work/corpus.json"

engine="$root/tinyGLL"
swiftc -O -suppress-warnings -module-name tinyGLLGenerated -default-isolation MainActor -o "$work/emit" \
    "$here/generated/main.swift" "$here/corpus.swift" "$engine/Parser.swift" "$engine/Factor.swift" \
    "$engine/Prediction.swift" "$engine/extensions.swift" "$engine/Derivation.swift" "$engine/LazyCNP.swift" \
    "$engine/Generate.swift" "$engine/GenerateLazy.swift"
grammars=$("$work/emit" "$work/corpus.json" "$work/gen")

# One job per grammar, eight at a time: compile (unoptimised: correctness only), parse, compare.
cat > "$work/job.sh" <<'JOB'
cd "$1" &&
swiftc -Onone -suppress-warnings -o parser GeneratedLazyCNPParser.swift 2> compile.txt &&
./parser --yields < inputs.txt > actual.txt &&
cmp -s expected.txt actual.txt || echo "$1"
JOB
ls -d "$work/gen"/*/ | xargs -P 8 -n 1 sh "$work/job.sh" > "$work/failed.txt"

# Every grammar must have been parsed: a job that never ran must not pass as identical.
ran=$(ls "$work"/gen/*/actual.txt 2>/dev/null | wc -l | tr -d ' ')
if [ "$ran" -ne "$grammars" ]; then
    echo "INCOMPLETE: $ran of $grammars generated parsers ran"
    exit 1
fi

inputs=$(cat "$work"/gen/*/inputs.txt | wc -l | tr -d ' ')
if [ ! -s "$work/failed.txt" ]; then
    echo "IDENTICAL generated and interpreted LazyCNP: acceptance and every yield, $grammars grammars, $inputs inputs"
else
    echo "DIFFERENT on $(wc -l < "$work/failed.txt" | tr -d ' ') of $grammars grammars; the first:"
    first=$(head -1 "$work/failed.txt")
    cat "$first/grammar.txt"; echo
    if [ -s "$first/compile.txt" ]; then head -5 "$first/compile.txt"
    else diff "$first/expected.txt" "$first/actual.txt" | head -6 | cut -c1-300; fi
    exit 1
fi
