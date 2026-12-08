#!/usr/bin/env python3
"""Measure the frozen Swift sample set with the probe (one process per file and run).

Per file: the median over --runs of parse, Oracle, AST and SwiftSyntax-generation seconds, the
engine counts (descriptors, CRF, yields), and the process's peak resident memory. Rebuild the
probe first (SwiftSyntaxFuzzer/bin/build.sh). Usage:
  run_samples.py MANIFEST OUT.tsv [--runs 3]"""
import argparse, hashlib, json, statistics, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "SwiftSyntaxFuzzer/.build/advent-fuzz-probe"
GRAMMAR = ROOT / "grammars/Swift.apus"
FIELDS = ["parseSeconds", "oracleSeconds", "astSeconds", "generateSeconds"]
COUNTS = ["tokenCount", "descriptorCount", "crfCount", "yieldCount", "oraclePruned"]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest"); ap.add_argument("out"); ap.add_argument("--runs", type=int, default=3)
    a = ap.parse_args()
    lines = open(a.manifest).read().splitlines()[1:]
    with open(a.out, "w") as out:
        out.write("kind\tbytes\tstatus\t" + "\t".join(FIELDS) + "\ttotalSeconds\tpeakMB\t" + "\t".join(COUNTS) + "\tpath\n")
        for line in lines:
            kind, size, digest, path = line.split("\t")
            data = Path(path).read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                print(f"CHANGED, skipped: {path}", file=sys.stderr); continue
            runs = []
            for _ in range(a.runs):
                p = subprocess.run([str(PROBE), "--grammar", str(GRAMMAR)], input=data, capture_output=True)
                runs.append(json.loads(p.stdout))
            m = [r["metrics"] for r in runs if r.get("metrics")]
            if not m:
                out.write(f"{kind}\t{size}\t{runs[-1]['status']}\t" + "\t" * (len(FIELDS) + len(COUNTS) + 1) + f"\t{path}\n"); continue
            med = {f: statistics.median(x[f] for x in m) for f in FIELDS}
            total = sum(med.values())
            peak = max(x["peakResidentBytes"] for x in m) / 1e6
            out.write(f"{kind}\t{size}\t{runs[-1]['status']}\t" + "\t".join(f"{med[f]:.4f}" for f in FIELDS)
                      + f"\t{total:.4f}\t{peak:.0f}\t" + "\t".join(str(m[-1][c]) for c in COUNTS) + f"\t{path}\n")
            out.flush()
            print(f"{kind:16} {int(size):8d}  {total:8.3f}s  {peak:6.0f} MB  {Path(path).name}", flush=True)

if __name__ == "__main__":
    main()
