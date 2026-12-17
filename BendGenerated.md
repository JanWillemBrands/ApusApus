# Bend-Generated CNP and LazyCNP

## Purpose

This document is the implementation handoff for generating independent C versions of tinyGLL's parsers from the Bend sources.

The first target is plain CNP. The directory structure and test protocol must also accommodate a later lazyCNP target without moving or renaming the CNP work.

The governing rule is:

> Swift remains a reference implementation and test harness. Handwritten C owns only compatibility I/O. Bend owns grammar semantics, parser execution, and proofs.

The generated C parsers must not be derived from the Swift parser sources.

## Target directory structure

Use this layout:

```text
ApusApus/
├── Bend/
│   ├── CORE.bend
│   ├── EBNF.bend
│   ├── GLL.bend
│   ├── CHECK.bend
│   ├── RUN.bend
│   ├── TABLES.bend
│   ├── PREDICT.bend
│   ├── LAWS.bend
│   ├── PROOF.bend
│   │
│   ├── cnp/
│   │   ├── LAWS.bend
│   │   ├── PROOF.bend
│   │   ├── Facade.bend
│   │   ├── Main.bend
│   │   └── README.md
│   │
│   └── lazy/
│       ├── LAWS.bend
│       ├── PROOF.bend
│       ├── Facade.bend
│       ├── Main.bend
│       └── README.md
│
├── BendGenerated/
│   ├── Common/
│   │   ├── include/
│   │   │   └── bend_generated_protocol.h
│   │   ├── src/
│   │   │   ├── grammar_reader.c
│   │   │   ├── grammar_reader.h
│   │   │   ├── input_reader.c
│   │   │   ├── input_reader.h
│   │   │   ├── result_writer.c
│   │   │   └── result_writer.h
│   │   └── README.md
│   │
│   ├── CNP/
│   │   ├── include/
│   │   │   └── bend_cnp.h
│   │   ├── src/
│   │   │   └── main.c
│   │   └── README.md
│   │
│   └── LazyCNP/
│       ├── include/
│       │   └── bend_lazy_cnp.h
│       ├── src/
│       │   └── main.c
│       └── README.md
│
├── tinyGLLTests/
│   ├── tinyGLLTests.swift
│   └── Fixtures/
│       ├── small-language-bnf.grammar
│       ├── small-language-ebnf.grammar
│       ├── small-language-bnf.inputs
│       └── small-language-ebnf.inputs
│
└── BendGenerated.md
```

Generated Bend C source, generated headers, and compiled executables belong in DerivedData or another build directory:

```text
DerivedData/
└── BendGenerated/
    ├── CNP/
    └── LazyCNP/
```

They must not be confused with the handwritten C compatibility layer.

## Ownership of each layer

### Bend sources

Bend owns:

- grammar-as-written representation;
- EBNF translation;
- source-origin and node numbering;
- prediction;
- CNP descriptor processing;
- clusters, return edges, pops, and BSRs;
- acceptance and parser results;
- proofs and proof gates.

The CNP facade must translate:

```text
grammar as written
    → EBNF translation
    → Core grammar
    → CNP
    → result
```

The Bend CNP engine must not receive only a handwritten C-specific grammar representation if that would bypass EBNF semantics.

The later lazy facade must use the same grammar-as-written boundary and replace only the execution layer:

```text
grammar as written
    → EBNF translation
    → Core grammar
    → lazyCNP
    → result
```

### Common handwritten C layer

The files under `BendGenerated/Common/` may:

- read grammar text;
- parse tinyGLL's surface grammar notation;
- read one input string per line;
- convert input text to the agreed token representation;
- preserve source-order numbering;
- format results and diagnostics.

They must not implement:

- CNP or lazyCNP;
- prediction;
- EBNF translation;
- factoring;
- BSR construction;
- ambiguity resolution.

The common layer must be usable by both `CNP/` and `LazyCNP/`.

### Variant-specific C layers

`BendGenerated/CNP/` contains only the CNP entry point and generated CNP linkage.

`BendGenerated/LazyCNP/` is reserved for the later lazyCNP entry point. It must use the same common reader, input protocol, result protocol, and comparison harness.

Do not put lazy-specific behavior into the common reader or the CNP entry point.

## tinyGLL grammar compatibility

The handwritten grammar reader must accept the same surface format as `tinyGLL/Parser.swift`, including:

```text
S = a S | ε .
A = { a | b c } [ d ] .
```

Supported forms include:

```text
( … )   group
[ … ]   optional
{ … }   zero-or-more
< … >   one-or-more
ε       empty production
```

The reader must preserve stable source-order identity for:

- nonterminal definitions;
- bracket bodies;
- alternatives;
- grammar occurrences.

This is necessary because tinyGLL reports BSR yields using grammar-node identities. The generated C result must remain addressable in terms of the grammar as written, even when Bend translates it into an internal core grammar.

Initially, input tokens may be represented as Unicode scalar values. Any deliberate difference from Swift's `Character` grapheme behavior must be documented and tested rather than left implicit.

## C command-line protocol

Both executables must expose the same protocol.

Example invocation:

```sh
bend-cnp --grammar grammar.txt --yields
bend-lazy-cnp --grammar grammar.txt --yields
```

The executable reads one input string per line from stdin:

```text
input-one
input-two
input-three
```

It writes one deterministic result line per input. The output must match the format already used by `tinyGLLTests.swift` and the tinyGLL generated-parser tests:

```text
"input-one" true 0:(...)
"input-two" false 0:(...)
```

Requirements:

- acceptance must be represented exactly and consistently;
- BSR spans must be sorted;
- node groups must be emitted in node-number order;
- trailing empty node groups must be omitted;
- diagnostics go to stderr;
- malformed grammar and operational failures return a nonzero exit status;
- CNP and lazyCNP must have identical output formatting.

The result writer belongs in `BendGenerated/Common/`, not in either variant directory.

## Generated C ABI

Before implementing the full C adapter, perform a small Bend-to-C generation spike.

Determine:

1. how Bend datatypes and lists appear in generated C;
2. how a Bend top-level function can be called from handwritten C;
3. whether the generated C is self-contained or requires a Bend runtime;
4. how generated symbols can be exposed through a stable wrapper;
5. whether Xcode can compile and link the generated source directly.

Only then finalize:

```text
BendGenerated/CNP/include/bend_cnp.h
BendGenerated/LazyCNP/include/bend_lazy_cnp.h
```

Prefer a small opaque C boundary. Do not expose Bend's internal list representation to the test harness.

If direct in-process linking is temporarily impractical, use a canonical serialized boundary as a first milestone. Do not duplicate the CNP algorithm in the adapter merely to avoid deciding the ABI.

## Shared comparison strategy

The comparison harness must make Swift and C easy to compare without duplicating test cases.

The first version should extend the existing Swift Testing pattern in `tinyGLLTests.swift`:

1. construct or load a grammar;
2. generate deterministic input strings;
3. run the Swift reference parser;
4. format its acceptance and yields as the expected text;
5. launch the generated C executable with `Process`;
6. feed all inputs through stdin;
7. compare stdout byte-for-byte.

For plain CNP, the Swift oracle must be `CNP`, not silently `LazyCNP`.

The initial matrix is:

| Grammar | Swift CNP | generated CNP |
|---|---:|---:|
| BNF | reference | must match |
| EBNF | reference | must match |

The later matrix is:

| Grammar | Swift lazyCNP | generated lazyCNP |
|---|---:|---:|
| BNF | reference | must match |
| EBNF | reference | must match |

A cross-variant comparison should also be added:

| Grammar | Swift CNP | Swift lazyCNP | CNP C | lazyCNP C |
|---|---:|---:|---:|---:|
| BNF/EBNF corpus | compare | compare | compare | compare |

The CNP and lazyCNP implementations should agree semantically even if their internal work differs.

## Test fixtures

Initially preserve the existing Swift-defined fixtures and deterministic input generator so the first port changes as little as possible.

Then move shared fixtures into `tinyGLLTests/Fixtures/`:

```text
small-language-bnf.grammar
small-language-ebnf.grammar
small-language-bnf.inputs
small-language-ebnf.inputs
```

Swift tests and both C executables should consume the same grammar and input files.

Expected output should normally be generated by the Swift reference parser during the test run. Checked-in expected-output files may be added later for regression testing, but they must not replace the Swift-vs-C differential comparison.

The existing `yieldsText` convention is the canonical serialization format. Do not create a second yield format for Bend-generated parsers.

## Xcode integration

Create separate executable targets:

```text
BendGeneratedCNP
BendGeneratedLazyCNP   // later
```

Each target should contain:

- its variant-specific handwritten `main.c`;
- the common C reader/writer sources;
- generated Bend C source;
- generated Bend runtime support, if required.

The Swift test target should depend on `BendGeneratedCNP`. When lazyCNP is implemented, add `BendGeneratedLazyCNP` as a second dependency.

The first implementation may generate C explicitly before building. Once stable, add an Xcode build phase that generates into DerivedData. Generation must be deterministic and must not write generated files into the source tree.

Tests must locate the built executable through Xcode's build/test environment, not through a hard-coded DerivedData path.

## Proof and generation gates

Before generating CNP C:

```sh
cd Bend/cnp
bend PROOF.bend
bend PROOF.bend --verdict
```

Before generating lazyCNP C later:

```sh
cd Bend/lazy
bend PROOF.bend
bend PROOF.bend --verdict
```

The C comparison suite is not a substitute for the Bend proof gates. It validates the generated artifact and the handwritten I/O boundary.

## Implementation order

1. Add `Bend/cnp/Facade.bend`.
2. Run the Bend-to-C ABI spike.
3. Add the common C reader and result writer.
4. Add the CNP executable entry point.
5. Match tinyGLL grammar parsing and node numbering.
6. Match the existing yield output format.
7. Add Swift CNP-vs-generated-CNP differential tests.
8. Move common grammar/input fixtures into `tinyGLLTests/Fixtures/`.
9. Add the shared protocol documentation and fixture loader.
10. Verify the complete CNP test target in Xcode.
11. Add `Bend/lazy/Facade.bend` and `BendGenerated/LazyCNP/` later, reusing the common C and test infrastructure.
12. Add cross-comparisons among Swift CNP, Swift lazyCNP, generated CNP, and generated lazyCNP.

## Completion criteria for the CNP milestone

The CNP milestone is complete when:

- both CNP Bend proof commands pass;
- generated C builds as an Xcode executable;
- the C reader accepts tinyGLL BNF and EBNF grammar syntax;
- EBNF translation is performed by Bend, not handwritten C;
- the executable accepts one input per stdin line;
- Swift CNP and generated CNP agree on acceptance and every BSR yield;
- BNF and EBNF fixture suites both pass;
- no Swift implementation source is linked into the generated CNP executable;
- generated artifacts are isolated from handwritten source;
- the directory structure requires no reorganization when lazyCNP is added.
