# Performance snapshot before lazy CNP (2026-12-05)

The engine as pushed at commit 42f9a999 (plain CNP-style GLL), measured before ApusApus became lazy
CNP (LazyCNP.md, section 6). Machine: MacBook Pro (arm64), macOS 27.2.1, Release builds.
Rerun the same way after a change and compare.

## 1. Test suites

| Run | Cases | Result | Wall | Sum of case times | Peak test-process RSS |
|---|---|---|---|---|---|
| `tools/run_tests.sh` (SwiftSyntax 603/604 correctness suites) | 19,504 | 0 reject, 0 accept, 0 ambiguity, 0 invariant, 0 trees differ | 50 s (incl. incremental build) | – | ≈ 1.0 GB |
| full `ApusApusTests` scheme (`xcodebuild test`, parallel) | 24,268 passed, 14 skipped, 0 failed | pass | 77 s (incl. build), 70 s testing | 415 s | ≈ 2.0 GB (one xctest process, sampled every 2 s) |

Per suite: `test-suites.tsv` (cases and summed case seconds, from the xcodebuild log).

## 2. The frozen CLI benchmark (TESTING.md, "Timing the parser")

`grammars/sampleLargeFile.swift` (544 KB), parse only, five runs:
CPU 3.574 / 3.605 / 3.609 / 3.639 / 3.648 s (median **3.609 s**); descriptors **1,837,127**,
clusters **936,634**, sizeOfSets 541,501, yields **1,386,607**; peak RSS **≈ 593 MB**
(`/usr/bin/time -l`).

## 3. Swift samples, whole pipeline (`samples.tsv`, `samples-results.tsv`)

31 files frozen by SHA-256: 20 corpus files at evenly spaced size quantiles, the 10 slowest of the
2026-11-19 crawl, and the frozen benchmark. One probe process per file and run
(`SwiftSyntaxFuzzer/.build/advent-fuzz-probe`, rebuilt), median of 3 runs per phase; peak is the
process's `ru_maxrss` (it includes the grammar load, ≈ 37 MB, and swift-syntax's reference parse).
Rerun: `bash SwiftSyntaxFuzzer/bin/build.sh` then
`python3 tools/perf/run_samples.py tools/perf/baseline-2026-12-05/samples.tsv OUT.tsv --runs 3`.

| Sample | Bytes | Parse s | Oracle s | AST s | Generate s | Total s | Peak MB | Descriptors | Clusters | Yields |
|---|---|---|---|---|---|---|---|---|---|---|
| size-q00 Package.swift | 198 | 0.003 | 0.004 | 0.001 | 0.001 | 0.009 | 37 | 584 | 322 | 437 |
| size-q01 PrimitiveMockObserver.swift | 504 | 0.006 | 0.005 | 0.002 | 0.002 | 0.016 | 39 | 1941 | 1015 | 1499 |
| size-q02 TestProjectTests.swift | 777 | 0.004 | 0.005 | 0.001 | 0.001 | 0.011 | 37 | 901 | 522 | 715 |
| size-q03 server.main.1.2.swift | 1059 | 0.010 | 0.007 | 0.004 | 0.003 | 0.023 | 41 | 3185 | 1566 | 2978 |
| size-q04 TopologicalSort2.swift | 1338 | 0.011 | 0.007 | 0.004 | 0.003 | 0.026 | 40 | 3886 | 2065 | 3047 |
| size-q05 Package.swift | 1644 | 0.011 | 0.006 | 0.004 | 0.002 | 0.024 | 39 | 3798 | 1965 | 2623 |
| size-q06 SBOMGraphsConverter.swift | 1978 | 0.011 | 0.007 | 0.005 | 0.003 | 0.027 | 41 | 4087 | 2126 | 3204 |
| size-q07 DocumentationDataVariants+SymbolGraphSymbol.swift | 2358 | 0.018 | 0.008 | 0.008 | 0.005 | 0.040 | 42 | 6311 | 3258 | 4695 |
| size-q08 DateInlineFieldRow.swift | 2799 | 0.018 | 0.007 | 0.007 | 0.005 | 0.036 | 42 | 5916 | 3060 | 4601 |
| size-q09 Tokenizer.swift | 3300 | 0.023 | 0.011 | 0.010 | 0.006 | 0.050 | 46 | 8053 | 3950 | 6733 |
| size-q10 HyperProviderDescriptor.swift | 3897 | 0.032 | 0.012 | 0.014 | 0.008 | 0.066 | 47 | 11975 | 6231 | 8437 |
| size-q11 SpendDashboardOpenCodexSourceTests.swift | 4585 | 0.041 | 0.014 | 0.016 | 0.009 | 0.080 | 48 | 14550 | 7438 | 11263 |
| size-q12 Contents.swift | 5439 | 0.042 | 0.020 | 0.017 | 0.008 | 0.087 | 52 | 17670 | 6434 | 19258 |
| size-q13 validate-headers.swift | 6443 | 0.078 | 0.025 | 0.034 | 0.017 | 0.155 | 63 | 29878 | 14667 | 24604 |
| size-q14 USB3TransportTests.swift | 7789 | 0.067 | 0.019 | 0.026 | 0.017 | 0.129 | 56 | 24369 | 12421 | 17723 |
| size-q15 AxUiElementWindowType.swift | 9590 | 0.064 | 0.023 | 0.027 | 0.013 | 0.127 | 59 | 26008 | 11194 | 22232 |
| size-q16 SemaToRenderNodeHTTPRequestTests.swift | 12105 | 0.084 | 0.022 | 0.040 | 0.020 | 0.166 | 66 | 29255 | 15100 | 22326 |
| size-q17 AboutConfiguration.swift | 16202 | 0.140 | 0.040 | 0.058 | 0.033 | 0.270 | 81 | 50057 | 24450 | 41196 |
| size-q18 TestKitRunner.swift | 24047 | 0.153 | 0.045 | 0.069 | 0.036 | 0.303 | 88 | 57154 | 28273 | 47511 |
| size-q19 FileSearchView.swift | 49522 | 0.512 | 0.156 | 0.217 | 0.110 | 0.995 | 193 | 180157 | 86772 | 158587 |
| slowest SwitcherModelFeatureTests.swift | 455040 | 12.078 | 23.083 | 1.786 | 0.780 | 37.727 | 3416 | 7561327 | 591939 | 10629566 |
| slowest PointerInputFeatureTests.swift | 236016 | 4.998 | 8.646 | 0.925 | 0.413 | 14.982 | 2307 | 3522980 | 340396 | 4865505 |
| slowest WorkspaceTests.swift | 728599 | 6.721 | 2.935 | 3.239 | 1.499 | 14.393 | 1841 | 2242463 | 1156058 | 1676043 |
| slowest FeatureCatalogTests.swift | 196741 | 4.092 | 6.625 | 0.893 | 0.399 | 12.008 | 1905 | 2510261 | 286171 | 3432013 |
| slowest GegorianCalendarInternationalizationTests.swift | 223558 | 5.245 | 5.506 | 1.642 | 0.663 | 13.055 | 1526 | 2625603 | 653843 | 2966296 |
| slowest ScreenshotFeatureTests.swift | 204588 | 3.703 | 5.313 | 0.920 | 0.412 | 10.349 | 1439 | 2254191 | 329610 | 2998536 |
| slowest RawSyntaxValidation.swift | 241444 | 3.865 | 1.557 | 2.181 | 0.930 | 8.533 | 1220 | 1519625 | 696282 | 1272350 |
| slowest RectangleTests.swift | 362102 | 4.142 | 1.681 | 2.018 | 0.904 | 8.745 | 1150 | 1404824 | 713990 | 1095470 |
| slowest NotchTests.swift | 188325 | 3.123 | 3.095 | 1.157 | 0.491 | 7.866 | 1081 | 1567489 | 360003 | 1864684 |
| slowest AssociationParallelRowScopesTests.swift | 153659 | 2.857 | 1.059 | 1.836 | 0.771 | 6.522 | 1000 | 958679 | 480406 | 789105 |
| frozen-benchmark sampleLargeFile.swift | 544194 | 5.554 | 2.312 | 2.611 | 1.231 | 11.708 | 1441 | 1837127 | 936634 | 1386607 |

## 4. The corpus crawl

`SwiftSyntaxFuzzer/crawls/2026-12-05-top100-before-lazycnp` (30,012 files, 8 workers,
`SWIFT_DETERMINISTIC_HASHING=1`): wall **1,265 s**; statuses same = 29,987,
reference-disagreement = 25 (unchanged from 2026-11-19). Per-file seconds (probe request, all
phases): sum 9,947 s, median 0.223, p90 0.541, p99 1.770, max 41.8.
