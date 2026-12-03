#!/bin/bash
#
# bench.sh — the tinyGLL benchmark (LazyCNP.md, sections 6 and 9).
#
# Builds one tinyGLL engine with bench/main.swift (release, -O) and prints one line per case:
# descriptors, clusters, return edges, yields and the median parse time of five runs.
# ENGINE=lazy (the default) runs LazyCNP, ENGINE=cnp runs CNP, ENGINE=reference the frozen
# CNP of 2026-11-21 (older prediction code). With a file argument, prints that file (an
# earlier run, e.g. a baseline) next to this run.
#
# Usage: [ENGINE=lazy|cnp|reference] tools/tinygll/bench.sh [baseline.tsv]

set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
engine="${ENGINE:-lazy}"

case "$engine" in
    lazy)      class=LazyCNP; files=("$root/tinyGLL/Parser.swift" "$root/tinyGLL/Factor.swift" "$root/tinyGLL/LazyCNP.swift") ;;
    cnp)       class=CNP;     files=("$root/tinyGLL/Parser.swift" "$root/tinyGLL/Factor.swift" "$root/tinyGLL/CNP.swift") ;;
    reference) class=Parser;  files=("$here/reference/Engine.swift") ;;
    *)         echo "ENGINE must be lazy, cnp or reference"; exit 1 ;;
esac
folder="$(dirname "${files[${#files[@]}-1]}")"
echo "typealias Engine = $class" > "$work/engine.swift"

swiftc -O -suppress-warnings -module-name tinyGLLBench -default-isolation MainActor -o "$work/bench" "$here/bench/main.swift" "$here/program.swift" \
    "$work/engine.swift" "${files[@]}" "$folder/Prediction.swift" "$folder/extensions.swift" "$folder/Derivation.swift"
"$work/bench" > "$work/now.tsv"

if [ $# -ge 1 ]; then
    paste "$1" "$work/now.tsv" | column -t -s $'\t'
else
    column -t -s $'\t' < "$work/now.tsv"
    cp "$work/now.tsv" "$here/last-bench-$engine.tsv"
fi
