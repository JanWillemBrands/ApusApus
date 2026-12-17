#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=${TMPDIR:-/tmp}/bend-cnp-compare
mkdir -p "$work"

swiftc -Onone -o "$work/tinyGLLCompare" \
  "$root/tinyGLL/Parser.swift" \
  "$root/tinyGLL/Factor.swift" \
  "$root/tinyGLL/Prediction.swift" \
  "$root/tinyGLL/CNP.swift" \
  "$root/tinyGLL/LazyCNP.swift" \
  "$root/tinyGLL/extensions.swift" \
  "$root/tools/main.swift"

cc -O0 -o "$work/bend-cnp" "$root/BendGenerated/CNP/bend_cnp.c"

check_case() {
  grammar=$1
  input=$2
  "$work/tinyGLLCompare" "$work/bend-cnp" "$grammar" "$input"
}

check_acceptance() {
  grammar=$1
  input=$2
  "$work/tinyGLLCompare" --acceptance-only "$work/bend-cnp" "$grammar" "$input"
}

bnf=$(cat "$root/tinyGLLTests/Fixtures/small-language-bnf.grammar")
ebnf=$(cat "$root/tinyGLLTests/Fixtures/small-language-ebnf.grammar")

# These are deliberately short smoke inputs for the shared tinyGLLTests grammars. The same
# fixture files are loaded by tinyGLLTests, so this is a cross-language check rather than a
# second grammar corpus.
check_case "$bnf" 'ns'
check_case "$bnf" 'nonsense'
check_acceptance "$ebnf" 'ns'
check_acceptance "$ebnf" 'nonsense'
