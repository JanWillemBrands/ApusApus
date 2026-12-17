#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=${TMPDIR:-/tmp}/bend-cnp-large-compare
mkdir -p "$work"

swiftc -O -o "$work/large-inputs" \
  "$root/tools/tinygll/program.swift" \
  "$root/tools/tinygll/large-inputs.swift"

swiftc -Onone -o "$work/tinyGLLCompare" \
  "$root/tinyGLL/Parser.swift" \
  "$root/tinyGLL/Factor.swift" \
  "$root/tinyGLL/Prediction.swift" \
  "$root/tinyGLL/CNP.swift" \
  "$root/tinyGLL/LazyCNP.swift" \
  "$root/tinyGLL/extensions.swift" \
  "$root/tools/main.swift"

cc -O0 -o "$work/bend-cnp" "$root/BendGenerated/CNP/bend_cnp.c"

grammar=$(cat "$root/tinyGLLTests/Fixtures/small-language-bnf.grammar")
"$work/large-inputs" > "$work/inputs.txt"
index=0
while IFS= read -r input; do
  index=$((index + 1))
  length=${#input}
  "$work/tinyGLLCompare" --acceptance-only "$work/bend-cnp" "$grammar" "$input" \
    | sed "s/^/P${index} length=${length} /"
done < "$work/inputs.txt"
