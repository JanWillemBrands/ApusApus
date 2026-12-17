#!/bin/sh
# Run every gate: the laws every parser shares (here) and those of each parser variant
# (cnp/, lazy/), each with `bend PROOF.bend`; pass --verdict for the Lean-proven kernel.
# Prints one line per gate and exits non-zero when any gate fails.
cd "$(dirname "$0")" || exit 1
status=0
for dir in . cnp lazy; do
  out=$(cd "$dir" && bend PROOF.bend "$@" 2>&1 | grep -v 'is available')
  if printf '%s\n' "$out" | grep -q 'ALL PROOFS CHECK'; then
    echo "$dir: ALL PROOFS CHECK"
  else
    echo "$dir: FAILED"; printf '%s\n' "$out" | head -20; status=1
  fi
done
exit $status
