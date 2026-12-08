#!/usr/bin/env python3
"""Pick the frozen Swift sample set for performance snapshots (run once; the manifest is kept).

From a corpus crawl's results.jsonl: files with status `same`, 20 at evenly spaced size quantiles
plus the 10 slowest, and the frozen grammars/sampleLargeFile.swift. Each path is recorded with its
SHA-256, so a later run can confirm it measures the same bytes."""
import hashlib, json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def main(results, out):
    rows = [json.loads(l) for l in open(results)]
    same = sorted((r for r in rows if r["status"] == "same"), key=lambda r: r["bytes"])
    picked = {}
    for q in range(20):
        r = same[int((q + 0.5) / 20 * (len(same) - 1))]
        picked[r["path"]] = f"size-q{q:02d}"
    for r in sorted(same, key=lambda r: -r["seconds"])[:10]:
        picked.setdefault(r["path"], "slowest")
    picked[str(ROOT / "grammars/sampleLargeFile.swift")] = "frozen-benchmark"
    with open(out, "w") as f:
        f.write("kind\tbytes\tsha256\tpath\n")
        for p, kind in picked.items():
            f.write(f"{kind}\t{Path(p).stat().st_size}\t{sha(p)}\t{p}\n")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
