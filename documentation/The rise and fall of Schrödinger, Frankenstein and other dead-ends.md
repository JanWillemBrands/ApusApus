# The rise and fall of Schrödinger, Frankenstein and other dead-ends

A record of mechanisms this project built and later removed or replaced: what each was, why it went,
and what took its place. Kept so we don't re-invent them. (Absorbs the old `Schrodinger Tokens.md`
and `Frankenstein Tokens.md`.)

---

## Frankenstein tokens — *removed*

**What it was.** A partial-token sentinel (`≋`) plus bit-packed `Int32` token-index + sub-index
positions, so a single lexed `>>` could be split into `>` `>` to close nested generics
(`Array<Array<Int>>`).

**Why it was removed.** The machinery existed only to express a position *inside* a token while
positions were token indices. LCNP made `CharPosition = String.Index`, so a split ends at an ordinary
character position that the descriptor, CRF and BSR keys already handle.

**What replaced it.** Default maximal munch (`@literalMunch`) and munch-exempt single-character
regex terminals (`closeAngle - />/`, `openAngle - /</`).

## Schrödinger tokens — *removed*

**What it was.** The eager scanner emitted, at one position, a token with a `.dual` pointer to an
alternative reading when two terminals matched the same span (`if` as keyword or identifier); the
GLL parser explored both.

**Why it was removed.** The eager single-token-stream scanner was replaced by the on-demand LCNP
lexer, which returns every match at a position; there is no dual token to carry.

**What replaced it.** Multiple matches from the on-demand lexer; a load-time diagnostic for
overlapping terminals (`GrammarDiagnostics.detectSchrödingerConflict`); the `---(…)` exclusion
annotation to suppress an unwanted reading in context.

## `@unless(X)` — *retired 2026-07-30*

**What it was.** An alternate-level predicate: prune the alternate when nonterminal `X` could start
where it ends (swift's `canParseAsXxx`). Used three times, for `@unless(genericArgumentClause)`.

**Why it was removed.** It pointed at a remote target, away from the term it affected, and its job
split between two on-the-term annotations: extent preference and same-span preference. With the
generic cases migrated, no grammar used it.

**What replaced it.** `@longest` / `@shortest` (extent), `@prefer` (same span), `@avoid` (optional
skip), all on the affected term.

## `@within(Ctx)` / `WithinRule` — *retired 2026-08-23*

**What it was.** A production-level prefix marking a post-parse filter production: for each `LHS`
yield inside all of `Ctx…`'s extents, the Oracle evaluated a boundary gate and removed the yield if
it failed. It carried the B2 trailing-closure-in-condition rejects.

**Why it was removed.** The gate was procedural: it re-scanned the raw input and matched two
hard-coded gate shapes, breaking the invariant that the Oracle never re-reads input, and it
duplicated the declarative predicate family.

**What replaced it.** The grammar-predicate lookahead family (`Ambiguity.md`): `@confinedTo(N)` /
`@excludedFrom(N)` containment and the `>->`/`>+>` forward gate, which also fires at nonterminal
completion (`MessageParser.forwardGateAllows`). B2 became two disjoint alternates plus
`@excludedFrom`.

## Scanner-mode annotations `>>>` / `<<<` / `===` — *bare forms removed; unused by Swift*

**What it was.** A stack of lexer states: a terminal could push or pop a mode after matching, for
context-sensitive lexing such as nested multiline comments.

**Why the bare forms were removed.** `>>> "mode"` and `<<<` tangled eligibility (may this terminal
fire here?) with the post-action (what it does to the stack): when a terminal won longest match but
failed its state check there was no fallback (19 test regressions).

**What replaced them.** Gated transitions (2026-04-28): `=== "X"` checks eligibility before matching,
and `>>>`/`<<<` survive only as the post-action of a gated triple.

**Why Swift stopped using modes (2026-06-13).** Its one use, nested multiline comments, needed three
mode terminals and six annotations. A single recursive trivia nonterminal replaced them:

```apus
multilineComment structured : "/*" { /(?s)(?:[^*\/]|\*(?!\/)|\/(?!\*))+/ | multilineComment } "*/" .
```

## Postfix chain as an iteration — *tried 2026-10-02, not adopted*

**What it was.** swift-syntax parses postfix suffixes as a loop whose exits include "no trailing
closure directly after a trailing closure". We model the chain as left recursion, which cannot stop
iterating, so that exit became a `>n<` layout gate. The idea: make the chain an iteration, so the rule
becomes a plain restriction on the suffix sequence:

```
postfixExpression = primaryExpression postfixSuffixes? .
postfixSuffixes = postfixSuffix postfixSuffixes?
                | closureSuffix
                | closureSuffix postfixSuffix postfixSuffixes? .
```

**Why it was not adopted.** It moved the chain's other constraints instead of removing them:

* a call suffix absorbs its own trailing closure, so `callSuffix` overlapped a following
  `closureSuffix` (`f(a: 1) { x in }` became ambiguous, measured); removing the overlap needed two
  call-suffix variants and a separate suffix list;
* B1 (a bare literal callee takes no trailing closure) needed its own split of the base;
* the grammar grew from 588 to 594 rules before either fix;
* the converter resolves this family by name in 16 places and would have become a left fold.

The rule is also not a cardinality but adjacency (`x.map {}.filter {}.sorted {}` is legal), which is
associativity as a filter: what `@left`/`@right` became.

**What we kept.** `>n<` on the parenless trailing-closure alternate only: on 400 corpus files with a
`)`/`}` line followed by a `{` line it scores 392 against the gateless version's 391.

## Parameterised productions — *tried 2026-10-28, reverted*

**What they were.** Compile-time grammar templates, meant to write Swift conditional compilation once
and specialise it for statement, member, postfix, switch-case and attribute bodies. The mechanism
worked: applications expanded into ordinary grammar graphs and stayed transparent to the converter.

**Why they were removed.** The `#if` families differ in their first-clause admission rules and body
cardinalities, not in one small variation point. Parameterising hid the duplication behind more
templates, wrappers and indirection, and the grammar grew.

**What replaced them.** The explicit productions they had replaced.

## The factored cover in ApusApus — *ported 2026-12-06, reverted; ported again 2026-12-11, removed 2026-12-12*

**What it was.** A rewrite of the grammar the engine runs while every yield still lands on the
grammar as written: left factoring, inlining of leading nonterminals, and left recursion as a loop.
Built in tinyGLL, proven in Bend (`cover_every_parse_step`), and ported to ApusApus together with lazy
CNP, which runs a parse as recursive descent while one alternative fits.

**Why the first port was reverted (2026-12-07).** On the frozen benchmark lazy CNP saved memory (−30%)
but no time, and the cover saved 11% (3.61 s → 2.63 s overall). Prediction fixes found during the
port needed neither and alone gave 3.61 s → 2.92 s (2.77 s with one set representation), so the
machinery was not worth it.

**Why the cover was removed (2026-12-12).** In the second port, with LL(2) prediction at alternates,
lazy CNP was kept and the cover measured on its own (frozen benchmark, median of 3):

| Cover | CPU | Descriptors | Yields | Duplicate yield writes | Engine nodes | Peak |
|---|---|---|---|---|---|---|
| none | 2.26 s | 612,342 | 1,110,666 | 89,675 (7.5%) | 0 | 286 MB |
| all three | 2.09 s | 411,458 | 1,232,447 | 281,239 (18.6%) | 19,268 | 289 MB |

It was built from a recognizer's point of view, where a parser needs more:

* it carried every engine step back to the written grammar the moment it was made, before the parse
  knew which alternate it was in, so shared nodes wrote steps for every node they stood for: 11%
  more yields, most of them dead;
* inlining copied definitions into their callers, so one written step could be made along several
  engine paths (18.6% of yield writes were duplicates), and every copy needed its own prediction
  sets, relocated probes and a `DONE` node to imitate the return of the call it removed;
* left recursion as a loop added nothing next to factoring and inlining (2.05 → 2.09 s) and caused
  most of the duplicates;
* its law proved completeness, not economy: nothing bounded the dead steps.

End to end (parse, Oracle, AST over the full suite) it bought about 10%, against about 450 lines of
engine (`FORK`, `DONE`, `yieldOrigins`, `engineAlt`, probe relocation), 19,268 extra engine nodes and
no memory gain.

**What replaced it.** Lazy CNP on the grammar as written, with LL(2) at alternates, and a blocked call
reusing another path's private run instead of parsing it again: about 2.2 s, 518,000 descriptors,
289 MB, and (2026-12-12) no duplicate yield writes on the benchmark. tinyGLL, `LazyCNP.md` and the Bend laws keep the cover.

## Shorter obituaries

| Idea | What it was | Why it was removed / replacement |
|------|-------------|---------------------------|
| **Distance-2 lookahead** `>>2` `++2` `--2` | two-token lookahead/behind | nothing used it; the scheme is distance-1 only |
| **Old spellings** `>>1`, `++1`/`--1` | pre-unification lookahead/behind | → `>+> >-> <+< <-<` (`Ambiguity.md` §4.2) |
| **Start-keyed `@prefer`** | prune any loser sharing start `i` | broke `a?.b` and multi-argument subscripts → strictly same-span; prefer-longer → `@longest` |
| **`@greedy(class)` / `<suffix>`** | opt-in maximal munch | → always-on munch via `@literalMunch` |
| **Probe-alphabet / `regexExtenders`** | space-boundary munch heuristic | → the `@literalMunch` regex run directly |
| **Explicit Unicode-range regex classes** | ident/operator code-point ranges in a Swift `Regex` | Swift `Regex` rejects decomposable range bounds → `\p{…}` approximation (`TODO.md` #8) |
| **`distributedPackedBySlot` dedup** | per-slot descriptor dedup | benchmarked identical to the global set |
| **Eager single-token-stream scanner** | one token stream committed up front | → LCNP on-demand, parser-driven multi-lex |
| **LL(2) with FOLLOW₂** (`APUS_LL2_F2`, 2026-12-11) | second tokens at a decision's end from FOLLOW of length two | pruned more but made lazy CNP slower (2.19 s against 2.10 s): the fast-mode gate blocked more calls |
| **LL(2) skip/exit on the GLL path** (removed 2026-12-13) | skipping a bracket and leaving a registered loop chosen by the second token | without the cover it bought nothing (2.21 s against 2.19 s); kept in fast mode and at alternates |
| **Yields as append-only lists** (tried 2026-12-13, reverted) | `[[BinarySpan]]` instead of sets, since no yield should be written twice | 8% faster, but write-once was not provable for this engine: the suite still wrote 141 yields twice, through private clusters registered later |
