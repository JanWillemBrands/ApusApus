# Generated CNP artifact

Generated from Bend/cnp/Main.bend. Do not hand-edit bend_cnp.c; change Bend/cnp instead.

The current executable accepts the same compact grammar and input alphabet as tinyGLL:

```text
./bend_cnp 'S = a S | ε .' aaa
```

Its output is a count followed by Bend written-slot BSRs:

```text
true 7 0/2:0:1:3 0/2:1:2:3 ...
```

`production/path:i:k:j` is intentionally stable and lossless. The path is comma-separated for nested EBNF brackets. A later tinyGLL adapter will map these written slots to Swift `GrammarNode.number` values for exact yield comparison.

## CLI validation

Compile and run the generated artifact directly:

```sh
cc -O0 -o /tmp/bend-cnp BendGenerated/CNP/bend_cnp.c
/tmp/bend-cnp 'S = a S | ε .' aaa
/tmp/bend-cnp 'S = { a | b } .' ab
```

The first command exercises BNF left recursion; the second exercises nested EBNF translation. These checks do not launch Xcode or an app/test runner.

For a Swift-vs-C acceptance comparison using the tinyGLL interpreter sources, run:

```sh
tools/compare-bend-cnp.sh
```

This is the development harness for the shared corpus. It performs exact yield comparison for BNF cases and acceptance comparison for EBNF cases. EBNF yield comparison needs a separate origin-path adapter because Bend preserves lowering paths that do not directly equal tinyGLL surface node paths.

The larger deterministic tinyGLL inputs are generated from the same source used by
`tinyGLLTests` and can be exercised with:

```sh
tools/compare-bend-cnp-large.sh
```

These cases currently expose a performance limit: the generated CNP exact-step computation is
not yet practical for the 1,000- and 10,000-character benchmark inputs. The harness is retained
as the large-corpus gate for the later optimized/lazy implementation; it does not launch Xcode.
