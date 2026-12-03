#!/bin/bash
#
# bench-generated.sh — the small language three ways: generated CNP, generated LazyCNP and
# interpreted LazyCNP, all optimised (bench-generated/main.swift). Medians of seven runs, in ms.
# Correctness of the generated LazyCNP parser is check-generated.sh's.
#
# Usage: tools/tinygll/bench-generated.sh    (from anywhere; builds into a temporary folder)

set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

engine="$root/tinyGLL"
swiftc -O -suppress-warnings -module-name tinyGLLBenchGenerated -default-isolation MainActor -o "$work/driver" \
    "$here/bench-generated/main.swift" "$here/program.swift" "$engine/Parser.swift" "$engine/Factor.swift" \
    "$engine/Prediction.swift" "$engine/extensions.swift" "$engine/Derivation.swift" "$engine/CNP.swift" \
    "$engine/LazyCNP.swift" "$engine/Generate.swift" "$engine/GenerateLazy.swift"
"$work/driver" "$work" | column -t -s $'\t'
