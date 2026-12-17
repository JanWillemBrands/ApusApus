# Lazy CNP

Lazy CNP is a GLL parser that runs deterministic stretches like plain recursive descent and makes
descriptors, clusters and return edges only where the grammar really branches. It was built in
`tinyGLL` with a factored cover of the grammar, proven in Bend, ported to ApusApus (2026-12-06),
reverted (2026-12-07), and ported again without the cover (2026-12-11). It is ApusApus's engine. The
tutorial is appendix A.

**The name.** It is still CNP: every cluster, return edge, pop, descriptor and yield it makes is one
plain CNP makes too (`lazy_saves_work`, section 5), and at a split the open calls become exactly
CNP's clusters. What changes is *when* a cluster is made: only once something can share it. Until
then a call is a cluster with one return edge that nobody else can see.

**The net result in ApusApus** (2026-12-13; frozen file `grammars/sampleLargeFile.swift`, CPU of the
parse, median of five alternating runs; both engines with the same prediction and LL(2) at
alternates, plain GLL being lazy CNP with fast mode off):

| Engine | CPU | Descriptors | Clusters | Yields | Peak memory |
|---|---|---|---|---|---|
| plain GLL | 2.58 s | 1,346,197 | 705,301 | 1,300,417 | 430 MB |
| lazy CNP | 2.15 s | 518,640 | 281,174 | 1,112,060 | 289 MB |
| change | −17% | −61% | −60% | −14% | −33% |

Against plain GLL with LL(2) also choosing skips and loop exits on the GLL path (2.33 s, 1,156,597
descriptors; removed, section 6), lazy CNP is about 8% faster with 55% fewer descriptors. Its
distinctive gain is work and memory; most of the speed since the baseline (3.61 s, 593 MB) came from
prediction fixes and LL(2), which serve both engines (section 6).

**The net result in tinyGLL** (2026-12-14; `tools/tinygll/bench.sh`; both engines on the factored
grammar with LL(1) prediction; time the median of five runs of factoring, prediction and parse;
peak memory how far one parse raises the peak resident size, measured in a fresh process per case).
The layout follows Table 1 of *Structuring the GLL parsing algorithm for performance* (Scott and
Johnstone), with yields (the BSR set) for its SPPF nodes, clusters and return edges for its GSS
nodes and edges, and |P| the pops. The grammars are described in section 4.

| Case (length) | Engine | ms | chars/s | Descriptors | Yields | Clusters | Edges | \|P\| | Peak KB |
|---|---|---|---|---|---|---|---|---|---|
| L1 expressions, LL(1) (9,999) | CNP | 37.16 | 269k | 40,001 | 55,001 | 20,001 | 20,000 | 20,001 | 12,576 |
| | lazy CNP | 22.21 | 450k | 1 | 55,001 | 1 | 0 | 1 | 3,760 |
| L3 `{ a }` (10,000) | CNP | 19.38 | 516k | 20,001 | 30,001 | 10,001 | 10,000 | 10,001 | 7,552 |
| | lazy CNP | 11.39 | 878k | 1 | 30,001 | 1 | 0 | 1 | 2,464 |
| M2 labels vs expressions (10,000) | CNP | 15.99 | 625k | 15,001 | 28,751 | 7,501 | 7,500 | 7,501 | 6,464 |
| | lazy CNP | 10.34 | 967k | 1 | 28,751 | 1 | 0 | 1 | 2,880 |
| M4 two readings survive (10,000) | CNP | 16.71 | 598k | 12,501 | 45,001 | 6,251 | 6,250 | 6,251 | 8,352 |
| | lazy CNP | 11.81 | 847k | 1 | 45,001 | 1 | 0 | 1 | 3,760 |
| L7 `S S S`, ambiguous (30) | CNP | 4.04 | 7.4k | 2,175 | 14,415 | 30 | 841 | 465 | 1,680 |
| | lazy CNP | 4.57 | 6.6k | 2,147 | 14,415 | 30 | 840 | 465 | 1,696 |
| B the bound (1,601) | CNP | 6.55 | 244k | 6,403 | 10,409 | 1,602 | 2,401 | 2,402 | 3,152 |
| | lazy CNP | 6.00 | 267k | 4,003 | 10,409 | 802 | 1,601 | 1,602 | 2,464 |
| P small language (10,009) | CNP | 28.41 | 352k | 23,803 | 42,170 | 11,831 | 11,833 | 11,904 | 8,688 |
| | lazy CNP | 19.73 | 507k | 377 | 42,170 | 159 | 158 | 232 | 3,776 |
| Q postfix, left-recursive (10,029) | CNP | 32.73 | 306k | 25,754 | 45,785 | 12,824 | 12,826 | 12,878 | 11,408 |
| | lazy CNP | 22.26 | 451k | 266 | 45,785 | 114 | 113 | 168 | 4,896 |
| Q postfix, indirect (10,029) | CNP | 34.37 | 292k | 25,754 | 49,053 | 12,824 | 12,826 | 12,878 | 12,112 |
| | lazy CNP | 23.46 | 427k | 266 | 49,053 | 114 | 113 | 168 | 5,024 |

On deterministic input, possibly after factoring, lazy CNP makes one descriptor and one cluster, is
1.4 to 1.7 times faster, and needs 2.2 to 3.3 times less memory. What it cannot save is the yield
set, which both engines keep whole, and the per-character work of matching and prediction. On truly
ambiguous input (L7) it is CNP. The yields are identical in every row (`tools/tinygll/check.sh`).
Peak memory is page-granular and includes allocator slack; below about 1,000 characters it is mostly
the process's baseline, so those rows are left out here.

Side by side, the two show where lazy CNP's gain goes. tinyGLL has no lexer and a small grammar, so
the engine's bookkeeping is most of the work: 1.4 to 1.7 times in time, 2.2 to 3.3 times in memory.
In ApusApus every token is lexed, predicted against a large grammar and given its yields, so the same
engine saves 61% of the descriptors but 17% of the time and 33% of the memory.

| Part | Where |
|---|---|
| ApusApus engine: fast gate, private clusters, registration, reuse, empty stamp | `CallReturnForest.swift`, `Descriptor.swift` |
| ApusApus LL(1) and LL(2) tables | `Grammar.swift` (`populatePrediction`, `populateLL2`) |
| tinyGLL: plain CNP and lazy CNP, two files with no switch between them | `CNP.swift`, `LazyCNP.swift` |
| tinyGLL: prediction, the cover, derivations, the generated parser | `Prediction.swift`, `Factor.swift`, `Derivation.swift`, `GenerateLazy.swift` |
| Bend: the lazy parser, the cover, seeding by need, ApusApus's steps checked | `LAZY.bend`, `COVER.bend`, `NEED.bend`, `STEPCHECK.bend` (section 5) |

## 1. Why

Measured on Swift.apus (Oracle.swift: 4,583 tokens, 125,468 descriptors, about 27 per token,
2026-11):

- 79% of decisions let through at most one alternative: the parse is deterministic there, but GLL
  still pays for a cluster, a return edge and descriptors at every call.
- The other 21% make all the waste, 98% of it dying within one token.

So: run the deterministic part cheaply (lazy CNP), and predict better where alternatives share
their first token (LL(2); in tinyGLL also the cover).

## 2. The design

### Notation

| Written | Means |
|---|---|
| `X = α .` | a production: `=`, never `::=` |
| `X = α·β` | a slot: the dot is how far the parse has got in X's alternate |
| `G` | a call of G that may read anything, including nothing (the need *anything*) |
| `G¹` | a call of G that must read at least one character (the need *something*) |
| `G⁰` | a call of G that must read nothing (the need *nothing*) |
| `ε` | reads nothing |
| `FORK( … \| … )` | (cover) a choice inside an alternate, in the caller's cluster |
| `DONE(X)` | (cover) where an inlined X ends: the yields X's call would have written |
| ALT, END, FORK, DONE | node kinds, in capitals; `seq` and `alt` are the links, in lowercase |

The need is a property of the occurrence, not of G: the same body G is called as G¹ by the rounds
of a loop and as G⁰ by the first round of `< >` over nothing.

### CNP in four words: enter, leave, resume, cluster

A **cluster (A, j)** is a notebook for "A, starting at j": its **returns** (return edges: who
waits, from where, with what need) and its **pops** (where A, started at j, has ended so far). A
descriptor `(L, cluster, i)` is pending work: continue at slot L, in that cluster, at i.

- **enter** "I want A at j": add yourself as a waiter in (A, j). A new notebook starts A (a
  descriptor per viable alternate); an existing one hands you its pops through `resume`.
- **leave** "A, started at k, ended at i": add `i` to the pops (once), and `resume` every waiter.
- **resume** "one waiter, one ending", the one place a return is handled: does the waiter's need
  accept the span? Then write the occurrence's yield and go on after the call, if that is viable.

Results reach a waiter through `leave` (it came first) or `enter` (it came after the pop); both go
through `resume`, so arrival order does not matter. A cluster is an object that descriptors and
edges hold (the register `cC`), so a return reaches its edges without a lookup; `crf` serves only
sharing. In ApusApus a nonterminal and a bracket are both calls, with a cluster keyed by (node,
start); a loop re-enters its own cluster.

### Need

Brackets give "reading nothing" exactly one tree: a pick of `[ ]` must read something (the skip
reads nothing), every round of `{ }` and `< >` must read something, and only `< ε >` over nothing has
one empty round. The need is kept **on the return edge**: one shared cluster, each waiter filtering
in `resume` (`{ A B } c` with nullable A, B on `c`: 7 → 1 descriptors). A cluster started only by
`something` callers seeds only the alternates that can begin with the next token; an `anything`
caller arriving later also seeds those that read nothing, once (`seededEmptyAlternatives`).

### Prediction

`viable(node)` is FIRST of the rest of the alternate from that node, or ε in it and the node's
FOLLOW: one token of lookahead; a caller that needs something asks FIRST alone. In ApusApus it is
one AND of a few machine words with the terminals known to match at the position.

**LL(2) at alternates** (`Grammar.populateLL2`). Where one token lets more than one alternate
through, a table per alternate gives, for each first token, the tokens that can come next. The first
token is reached through leading calls, whose continuations are known, so the second token is
taken in that context; FOLLOW of the owner (length one, any second token) only where the decision's
own alternate ends. Gates, exclusions and predicates are left out, so an alternate is ruled out only
when no reading of it begins with the two tokens; when the filter would rule out all, all are kept.
The same tables choose between skipping a bracket or leaving a loop and going on, in fast mode.
Proven: `need2_every_parse_step` (section 5).

### Lazy CNP

A call **goes fast** when no other path ran it fast (the **per-call gate**: `fastOwner` maps a call
(X, j) to the private run that owns it), there is no registered cluster (X, j) (the lookup is skipped
beyond the `watermark`, where none can exist), X is not already open at j on the current path (left
recursion needs GLL), and exactly one alternate is viable. Then it makes a **private** cluster with
its one return edge and runs that alternate in place: no dictionary entry, no descriptor.

- `leave` from a private cluster returns straight to its caller, through the same need test and yield
  as `resume`; the completion yield is written once, a registered cluster's once per new pop.
- A **split** (several viable alternates, skip and body both viable, a multi-match token, a loop pop
  with both exit and round) **registers the open path**: every private cluster up the chain of edges,
  at the moment a second path could need them.
- **Reuse instead of rerun.** A blocked call that finds the owning run still private goes on where
  that run ended, writing only its own call-slot yield, or ends if the run died. A private run was
  deterministic (a split would have registered it) and its prediction does not depend on the caller,
  so its outcome holds for every caller.
- **The empty stamp.** A fast call that returned having read nothing is stamped with its position; a
  later fast call there returns as the first did.
- A parse predicate's probe of a call open on the current path registers the path instead of making a
  second cluster at the same key, and returns at once where a private run of its target already wrote
  its yields.

tinyGLL uses an integer **frontier** instead of the per-call gate: a path goes fast only beyond the
highest position an earlier path went fast at. That blocked 85% of fast calls on Swift.

### The cover (in tinyGLL and Bend; removed from ApusApus, section 6)

The cover rewrites the grammar the engine runs while every yield still lands on the grammar as
written: each factored node has `origins`, the written nodes it stands for, and writes its yield on
each. Per definition, in four steps:

1. **Left recursion as a loop.** `X = β | X α` runs as `X = β LOOP`, `LOOP = FORK( on | DONE(X·) α ↺ )`,
   all in X's own cluster, when X has a base and no round can read nothing. Indirect left recursion
   is made direct first by substituting the leading nonterminals that lead back to X (Nijholt §5.1).
2. **Inline** a nonterminal at the start of an alternate (its alternates, then `DONE`), only where
   that lets more alternates share their beginning, at most 32 alternates.
3. **Abstract** (left factoring) the beginnings alternates share, as a trie, with a `FORK` where they
   part.
4. **Hidden calls.** A `FORK` whose branches begin with different nonterminals that begin alike
   becomes a call of a hidden definition H, each alternate ending at the port of its nonterminal.

Brackets become FORK graphs: `[ X ]` is `FORK(call G¹ | skip)`, `{ X }` is
`FORK(call G¹ → LOOP | skip)` with `LOOP: FORK(call G¹ → LOOP | on)`, `< X >` is
`FORK(call G⁰ | call G¹ → LOOP)`. tinyGLL's `GenerateLazy.swift` writes a standalone parser per
grammar from the factored copy (small language: generated 9.7 ms, interpreted 17.9 ms, generated CNP
60 ms).

## 3. Correctness and the bound

**The invariant: a private cluster is used by the current path alone.** Nothing else can refer to
it, so it completes at most once and needs no pops. A split registers the whole open path before a
second path exists. Registering only the innermost call breaks the invariant (the 2026-11-22 bug: a
call left private gets descriptors through a registered callee's returns, completes on several paths
without pops, and later joiners miss those returns); it passed the corpus once and failed in 11 of 40
runs on `S = { { x } } .`, depending on the hash seed. Hence several hash seeds in every check.

**Every step is a CNP step**, proven in Bend (`lazy_saves_work`).

**The bound: at most about twice CNP's work.** Without a bound lazy CNP is asymptotically worse: on
`S = a S | Z . Z = W E . W = a W | ε . E = c { d } .` with aⁿ c dⁿ, n paths reach E at the same
position and each would run it fast again (n = 800: 833 ms against CNP's 7.8 ms). The gate stops it:
each call (X, j) runs fast on one path at most. Then fast work ≤ CNP's work (each (X, j) once, each
step a CNP step), and general work ≤ CNP's work (each step on a registered cluster at most once), so
lazy CNP ≤ about 2 × CNP + O(n). Within one path calls that read nothing return to the same position:
`S = A1 A1 . A1 = A2 A2 . … Ak = ε` ran 2^(k+1) − 2 fast calls; the empty stamp makes it k (packrat
memoisation, Ford, ICFP 2002, cut down to empty spans at the current position).

**How it is checked.** In tinyGLL, `tools/tinygll/check.sh` runs 200 grammars and 34,004 inputs:
lazy CNP equals CNP in every yield under five hash seeds, and CNP equals a frozen general-mode
reference. In ApusApus, the full suite (24,268 cases) under two hash seeds, and BendCheck: ApusApus's
own steps pass the proven check by need (section 5).

## 4. Results in tinyGLL

The grammars: L1 BNF expressions (LL(1)); L3 `{ a }`; M2 labels against expressions; M4 two readings
that both survive; L7 `S = b | S S | S S S` (ambiguous); B the bound grammar above; P a small
programming language; Q the same with postfix expressions (left-recursive, or indirect as in
Swift.apus).

The measurements (2026-12-14: speed, the data structures and peak memory) are in the table at the
top, next to ApusApus's. Where the input is deterministic, possibly after factoring, lazy CNP needs
one descriptor; where it is truly ambiguous it is CNP. Even 40,001 → 1 descriptors is only 1.7× in
time: every character is still matched, predicted and given its yields. The cover did most of the
work on P and Q (2026-12-05: P 14,409 → 126 descriptors, Q 29,714 → 266).

**Tried and rejected in tinyGLL.**

- *Elkhound's rule* (go fast only when the worklist is empty): the worklist is depth first, so after
  the first split everything runs slow (307 descriptors against 4 with fast mode per path).
- *Brackets as plain nonterminals*: correct and simpler, but 1.5 to 2.4 times slower on brackets (a
  round became two nested calls).
- *Registering only the innermost call*: wrong (section 3).
- *A memo of fast calls*: a lookup keyed by (call, position) is the cluster lookup fast mode exists
  to skip.
- *A queue bypass* (removed 2026-12-14): one descriptor of each step claimed and run in place
  instead of queued. In both engines this was the first branch of a FORK split; in CNP it was also tried
  for a new cluster's first alternate and the first return after a pop. CNP got 3 to 9% faster on
  deterministic input with the same descriptors, clusters and yields (a claimed descriptor still
  counts), and lazy CNP did not change beyond noise: it runs deterministic stretches in place
  already. Removed for simplicity: a split now queues every branch. For lazy CNP this moved L6 from
  239 to 278 descriptors (length 80) and B from 2,802 to 2,003 (length 801); the rest is unchanged.

## 5. In Bend

**A GLL state is a view of its steps.** Apart from the steps and the root, everything in it can be
read off the steps, so engines are untrusted and their steps are checked.

| Law | What it says |
|---|---|
| `steps_every_parse_step` (`VIEW.bend`) | a step set that passes the step check contains every step of every parse tree, however it was computed |
| `lazy_saves_work` | every fact of the lazy parser's state is one plain GLL makes too |
| `lazy_finishes` (`PROOF_BUDGET.bend`) | the lazy parser ends, with at most O(\|G\|·n²) descriptors; only the empty stamp is needed |
| `lazy_complete`, `lazy_every_parse_step`, `lazy_parser_answers` | lazy CNP's state holds every step of every parse tree the predictor admits, and it always answers: from the algorithm itself (a ghost log and run invariant), no step check, no fallback |
| `gll_writes_once` (`PROOF_ONCE.bend`) | plain GLL writes every step once, without looking for it |
| `need_every_parse_step` (`NEED.bend`) | seeding by need, as tinyGLL and ApusApus do, misses no step |
| `need2_every_parse_step` (`PROOF_NEED2.bend`) | the same with LL(2) prediction, as ApusApus predicts |
| `STEPCHECK.bend` | ApusApus's own steps, mapped to the core, pass the check by need with two tokens (`BendCheck.stepsPassTheCheck`, every test case) |
| `inline_covers`, `abstract_covers`, `loop_covers`, `factor_covers`, `cover_every_parse_step` (`COVER.bend`) | the cover's primitives are covers, covers compose, and a set with every parse step of the factored grammar, carried back, has every step of the written one |
| `oracle_with`, `extent_with` | the oracles choose the same trees on a factoring's steps carried back as on the written grammar's own |

`LAZY.bend` models tinyGLL's integer frontier, not ApusApus's per-call gate and reuse (section 8).

## 6. Results in ApusApus

All on the frozen file `grammars/sampleLargeFile.swift` (544 KB, about 70–76k tokens), CPU of the
parse alone, median of three to five runs. Numbers from different days vary by a few percent, so
compare rows of the same day.

| Date | Engine | CPU | Descriptors | Clusters | Yields | Peak |
|---|---|---|---|---|---|---|
| 12-05 | baseline (pushed) | 3.61 s | 1,837k | 937k | 1,387k | 593 MB |
| 12-06 | first port: lazy CNP, with the prediction fixes | 2.95 s | 1,217k | 676k | 1,387k | 442 MB |
| 12-06 | + cover (abstract, inline, left recursion as a loop) | 2.63 s | 786k | 480k | 1,522k | 470 MB |
| 12-07 | reverted: plain GLL with the prediction fixes | 2.92 s | 1,837k | 937k | 1,387k | 600 MB |
| 12-07 | + one set representation (`TerminalSet`) | 2.77 s | 1,837k | 937k | 1,387k | 584 MB |
| 12-11 | plain + LL(2) at alternates | 2.58 s | 1,346k | 705k | – | – |
| 12-11 | second port: lazy CNP + cover + LL(2) | 2.10 s | 416k | 272k | 1,232k | 289 MB |
| 12-12 | lazy CNP + LL(2), cover removed | 2.25 s | 612k | 339k | 1,111k | 280 MB |
| 12-12 | + reuse instead of rerun | 2.15 s | 518k | 281k | 1,111k | 292 MB |
| 12-13 | + LL(2) skip/exit only in fast mode (the engine now) | 2.15 s | 519k | 281k | 1,112k | 289 MB |

**What was kept, and why.**

- *Prediction fixes* (12-06), found during the first port and kept in both engines; each put back
  alone, the parse doing identical work:

  | Change | Saves | Why it was slow |
  |---|---|---|
  | prediction by words | ≈ 0.30 s | choosing an alternative asked the lex cache once per terminal of FIRST; now one AND of a few machine words with the terminals known to match there |
  | mismatch bookkeeping on IDs | ≈ 0.15 s | every failed alternative copied a set of terminal names and hashed every string |
  | exclusions by literal length | ≈ 0.13 s | an identifier was compared with every excluded keyword; now only those of its length |
  | token start per position | ≈ 0.09 s | each move between positions re-skipped the trivia |

- *LL(2) at alternates* (12-11): 10–14% for plain GLL and lazy CNP alike. It cost about 160 ms of
  load time and 23 MB after loading (Swift.apus: 6,167 tables, 1.25 MB of bit words).
- *Lazy CNP* (re-ported 12-11): against plain GLL with the same prediction, −17% CPU, −61%
  descriptors, −33% memory (the table at the top).
- *Reuse instead of rerun* (12-12): 99.3% of the duplicate yield writes left without the cover were in
  clusters registered because the gate blocked a call another path had run privately; the call was
  parsed again. Reusing the private run's outcome removed them: 2.25 → 2.15 s, 612k → 518k
  descriptors, duplicate writes 89,675 → 0 on the benchmark. Writing a completion once per new pop
  and letting probes skip privately parsed targets removed the last 640.

**What was removed or rejected, and why.**

- *The first port* (reverted 12-07): lazy CNP alone bought memory (−30%) but no time, the cover 11%,
  while the prediction fixes, which need neither, bought more than both. Swift is not tinyGLL's
  small language: it runs at about 10 descriptors per token even after all factoring (the small
  language at 0.04 per character), and every token is still lexed, predicted and given its yields.
  The second port came back with the per-call gate (the integer frontier blocked 85% of fast calls)
  and LL(2), and paid.
- *The cover* (removed 12-12). Measured primitive by primitive on the second port (LL(2) on, median
  of 3):

  | Cover | CPU | Descriptors | Engine nodes | Yields | Duplicate writes | Peak |
  |---|---|---|---|---|---|---|
  | none | 2.26 s | 612,342 | 0 | 1,110,666 | 89,675 (7.5%) | 286 MB |
  | factoring only | 2.17 s | 523,781 | 1,967 | 1,112,652 | 80,838 (6.8%) | 283 MB |
  | loop only | 2.11 s | 473,752 | 12,178 | 1,200,529 | 222,595 (15.6%) | 288 MB |
  | factoring + inlining | 2.05 s | 429,029 | 6,322 | 1,221,992 | 107,600 (8.1%) | 277 MB |
  | all three | 2.09 s | 411,458 | 19,268 | 1,232,447 | 281,239 (18.6%) | 289 MB |

  It was built from a recognizer's point of view. It carried every step back to the written grammar
  the moment it was made, before the parse knew which alternate it was in, so shared nodes wrote
  steps for every node they stood for (11% more yields, mostly dead). Inlining's copies made one
  written step along several engine paths (duplicates), each copy with its own prediction sets,
  relocated probes and a `DONE` imitating the return of the call it removed. Left recursion as a loop
  added nothing next to factoring and inlining and caused most duplicates. Its law proved
  completeness, not economy. End to end (parse, Oracle, AST over the suite) it bought about 10%,
  against about 450 lines of engine (`FORK`, `DONE`, `yieldOrigins`, `engineAlt`, probe relocation)
  and no memory gain. Carrying probes into inlined lists, tried first (12-11), changed nothing.
- *LL(2) with FOLLOW₂* (rejected 12-11): taking FOLLOW of length two at a decision's own end pruned
  more but made lazy CNP slower (2.19 s against 2.10 s): private paths ran further ahead and the gate
  blocked more calls of other paths, which then went general.
- *LL(2) skip/exit on the GLL path* (removed 12-13): the same choice where the bracket's cluster is
  registered. It took plain GLL from 2.58 to 2.33 s, but lazy CNP had made those choices in fast mode
  already: without it 2.21 s against 2.19 s (noise), descriptors and yields +0.13%.
- *Alphabet refinement for exclusions* (not pursued): a keyword that also lexes as an identifier
  keeps LL(2) from separating `statement → … | "return"` and similar, but each such split is under
  1,000 on the benchmark.
- *Yields as append-only lists* (tried and reverted 12-13): with no duplicate on the benchmark, each
  slot's yields as a list instead of a set gave 1.98 s against 2.16 s and 256 MB against 292 MB. The
  suite still wrote 141 yields twice, all through private clusters that were registered later, which
  the descriptor set exempts. Making write-once provable needs every arrival point claimed, with no
  private exemption, and a Bend twin of this engine: too much for 8%.

**Engineering rules kept from the ports.** A probe at a call open on the current path in fast mode
registers the path, never makes a second cluster (`OracleDisambiguationTests/
inadmissibleRivalDoesNotWin`). An occurrence that carries a probe must stay a call. Per-run state
sized by the grammar (the empty stamp) is reset only where touched: sub-parses run the engine very
often.

## 7. Where the ideas come from

- **GLL and CNP.** GLL is Scott and Johnstone's (*GLL parsing*, 2010). The form used here (clusters
  (X, k), descriptors (L, k, i), `call`/`rtn`/`ntAdd`, the BSR set of yields instead of an SPPF) is
  Clustered Nonterminal Parsing from *Derivation representation using binary subtree sets* (Scott,
  Johnstone, van Binsbergen, 2019) and *A reference GLL implementation* (2023). `enter`/`leave` are
  the papers' `call`/`rtn`; the pops are GLL's contingent return set P, a need Earley's algorithm has
  too (*Structuring the GLL parsing algorithm for performance*).
- **resume** is ours: the two copies of "deliver an ending to a waiter" in `call` and `rtn`, made one
  function.
- **Prediction** is classic LL(1): FIRST, FOLLOW and select sets (Aho, Sethi, Ullman); the GLL papers
  apply them through `testSelect`. Strong LL(k) prediction is classic too (Rosenkrantz and Stearns,
  1970); the second token in the context of an alternate's leading calls is ours. The rules are
  Bend's (`TABLES.bend`, `TABLES2.bend`).
- **EBNF loops** as one shared call follow *GLL Syntax Analysers for EBNF Grammars* (Scott,
  Johnstone); that a group at the end of an alternate needs no return point is the observation behind
  FGLL (*Structuring the GLL parsing algorithm for performance*).
- **Need** is this project's: the rule on empty brackets and Bend's needs on occurrences, related to
  the ε-free variants of nonterminals in classic ε-removal, but kept at run time on the caller.
- **Lazy CNP** is inspired by Elkhound (McPeak and Necula, 2004), which runs plain LR while there is
  one stack top and GLR only where the parse splits; its condition does not carry over to depth-first
  GLL (section 4), so here each path goes fast on its own and a split turns its open calls into
  clusters. ANTLR's ALL(*) (Parr, Harwell, Fisher, 2014) is related in spirit. *Prior art checked*:
  the original GLL paper and *GLL parse-tree generation* (§4.6) give LL(1) nonterminals a template
  that skips the descriptor, decided statically, but calls still create stack nodes, edges and pops;
  *A reference GLL implementation* adds a FIFO short circuit and says the conditions for suppressing
  descriptors "are yet to be fully studied"; ART v2 declares an unused option
  `artExploitDeterminism`; Iguana's LL(1) sub-grammar detection is commented out. Not found: calls
  without any cluster or edge, materialised only at a split; the per-position, need-aware decision;
  fast mode per path; reusing a private run's outcome for later callers.
- **The cover.** Left factoring and the removal of left recursion are textbook (Aho, Lam, Sethi,
  Ullman, *Compilers*, §4.3.3–4.3.4; Kurki-Suonio, CACM 9, 1966; Foster, The Computer Journal 11(1),
  1968), as is substituting a leading nonterminal (Nijholt, *Context-Free Grammars: Covers, Normal
  Forms, and Parsing*, LNCS 93, 1980, §5.1, §5.2.1). Keeping the original trees is what covers are
  for (Gray and Harrison, JACM 19(4), 1972; Nijholt, the book, and *From LL-regular to LL(1)
  grammars*, RAIRO 16(4), 1982). FGLL (*Structuring the GLL parsing algorithm for performance*,
  §3.5–3.6) factors each nonterminal's productions into a trie and maps end-of-alternate slots back
  after the parse; Bilyk (Onward! 2025) removes left recursion and common prefixes while building the
  original trees through parsing actions; Warth, Douglass, Millstein (PEPM 2008) grow a left-recursive
  seed in packrat parsing. Not found: inlining leading nonterminals with DONE, hidden calls with
  ports, yields written on the user's slots during the parse.

## 8. Open

1. **The bound in Bend.** Lazy CNP ≤ about 2 × CNP + O(n) is argued (section 3), not proven;
   `lazy_finishes` bounds the work by O(|G|·n²) descriptors, not by CNP's.
2. **A Bend twin of ApusApus's engine.** `LAZY.bend` models the integer frontier, not the per-call
   gate and reuse, and on blocked reruns it writes steps twice. A twin with the gate and reuse, proven
   complete from a state invariant, is planned (a prototype is in `Bend/_scratch_reuse.bend`).
3. A static `mayRecurseWithoutConsuming` per definition could let most definitions skip the
   open-call scan; unmeasured.

## Appendix A. Tutorial: LazyCNP in tinyGLL

*(Written 2026-12-03, before the port; "section 7" below is section 7 of this document.)*

LazyCNP is a GLL-style parsing algorithm that behaves like recursive descent while the parse is deterministic and turns into full general parsing only when sharing or branching becomes necessary.

That sentence contains the whole idea. The rest of this tutorial builds it one piece at a time.

LazyCNP stands on earlier work. It is a variant of CNP, the clustered form of GLL parsing by Scott, Johnstone and van Binsbergen (*Derivation representation using binary subtree sets*, 2019), which builds on GLL itself (Scott and Johnstone, *GLL parsing*, 2010). The idea of running deterministic stretches as plain, cheap parsing and the general machinery only where the parse splits comes from GLR, in the Elkhound parser generator (McPeak and Necula, 2004). The grammar transformations are classic as well. Section 7 says what comes from where.

We assume the CNP model: descriptors suspend paths; a cluster `(X, j)` shares every call of definition `X` at input position `j`; return edges represent waiting callers; and pops represent results already found. LazyCNP preserves those rules whenever a computation is shared. Its innovations concern how long a path can remain private before that machinery is needed.

### 1. Predict before branching

tinyGLL computes FIRST and FOLLOW information for every slot before parsing.

At a slot `X = α · β`, a next character `t` is viable when:

```
t ∈ FIRST(β)
```

or, if `β` can be empty:

```
t ∈ FOLLOW(X)
```

This test may retain a path that fails later, but it never removes a successful path.

For example:

```
S = a b | c d .
```

With next input `a`, only the first alternative is viable. There is no reason to schedule both alternatives and discover the failure afterward.

Prediction removes dead work, but plain CNP still creates `(S, j)`, registers it globally, creates its return edge, and schedules a descriptor. LazyCNP asks a stronger question:

> If exactly one alternative fits, and nobody can share this call, why not run it immediately?

### 2. Fast mode: an unregistered one-caller cluster

Suppose the parser reaches a call of `A` at position `j`, and prediction finds exactly one viable alternative. LazyCNP makes a cluster, but does **not** put it in the global cluster table. It stores only its one return edge, the **private edge**, and continues with the selected alternative in the current loop.

Instead of registering `(A, j)`, adding its edge, enqueueing its alternative and later dequeueing it, LazyCNP makes a private `(A, j)` with the caller edge as its private edge and jumps directly to the alternative.

When the private cluster finishes, it needs no pop table. No other computation can refer to it, so the result returns directly through its private edge, and the caller continues in place.

For:

```
S = A .
A = a A | b .
```

On input `aab`, lookahead chooses `a A` twice and then `b`. The execution resembles ordinary recursive descent:

```
S(0) → A(0) → A(1) → A(2) → return → return → return
```

Yet the private clusters retain enough structure to become general GLL clusters if a split is discovered below them.

The invariant is:

> An unregistered cluster belongs to the current path alone.

That invariant justifies direct calls and returns. Preserving it is the heart of LazyCNP.


### 3. A split promotes the open path

A deterministic stretch may lead to a genuine choice:

```
S = a B .
B = x | x y .
```

On input `axy`, both alternatives of `B` initially fit: one-character lookahead sees `x` for both. The parser must create two paths.

Before it splits, LazyCNP registers `B` and any private callers above it, stopping at the first already-registered cluster. In this example, `S` is already registered, so only `B` is promoted. Its private edge becomes an ordinary return edge and `B` is inserted into the global table. Branches can now be represented by descriptors exactly as in CNP.

Why promote private callers too in a deeper chain? One branch may return through a caller before another branch does. Later paths must be able to find both results, so every private caller above the split must be able to record and share its pops.

A split inside a production is represented by a `FORK`. When one branch is viable the current path takes it immediately; when several are, each becomes a descriptor in the same cluster. The promotion happens before those descriptors exist, so the private-cluster invariant is never broken.

### 4. When fast mode is unsafe

Fast mode is allowed only if all of these conditions hold:

1. Exactly one alternative is viable.
2. No registered cluster already exists for `(X, j)`.
3. The same call is not already open at the same position.
4. The call lies beyond the path's prior frontier, explained shortly.

If a registered `(X, j)` exists, using it is essential: its callers and results are the sharing mechanism.

The open-call check handles left recursion:

```
E = E p N | N .
N = n .
```

Trying `E` at position 0 leads back to `E` at position 0 before consuming input. Recursive descent would recurse forever. LazyCNP notices that `(E, 0)` is already open, promotes the path, and lets the descriptor/cluster machinery reach the fixed point.

In practice this grammar never gets that far: factoring (section 5) first rewrites direct left recursion as a loop, the classic removal of left recursion kept as a cover, so `E` runs as `N` followed by rounds of `p N`, all in `E`'s cluster, and stays in fast mode. The open-call check remains for cases the rewrite does not cover, such as indirect left recursion.

Nullable calls need similar care. tinyGLL attaches a **need** to a call:

- **anything**: it may consume zero or more characters;
- **something**: it must consume at least one;
- **nothing**: it must consume zero.

These needs make EBNF loops safe. A repeated body is called with “something,” preventing an empty body from producing infinitely many empty rounds. A return is resumed only if its consumed span satisfies the edge's need.


### 5. Factoring lets deterministic work stay deterministic

One-character prediction cannot distinguish alternatives with the same prefix:

```
S = a b | a c .
```

Both alternatives fit when the next character is `a`, so the parser would split before reading anything. Ordinary left factoring first rewrites the grammar in the natural way:

```
S = a ( b | c ) .
```

As an algebraic rewrite, this says exactly what we want: read the common `a`, then choose between `b` and `c`. At that later choice the lookahead distinguishes the branches, so LazyCNP can remain on one path.

The parentheses in that equation mean only “factor this suffix.” They cannot be copied literally into tinyGLL's execution grammar. A user-written `( b | c )` is an EBNF group, and tinyGLL implements such a group as a call. That call has a separate body, a separate cluster start, and yields for the group occurrence and its body.

Those yields would be false history. The grammar as written contains no group between `a` and `b` or `c`; its only relevant nodes are the nodes of the two original `S` alternatives. The cover must execute the delayed choice without creating any node that could appear as a new grammatical constituent.

There is a second, less visible problem with using a call. BSR spans carry the left extent of the production being parsed. On input `ab`, the original `b` belongs to an `S` production that started at position 0, so its span has left extent 0. If `( b | c )` were called after reading `a`, its body would start at position 1, and executing `b` there would give it left extent 1. Merely redirecting that yield to the old `b` node would therefore record the wrong span for the original `S` production.

The execution graph instead needs a control-only branch point. It must choose a suffix while keeping the current cluster—and hence the start position of `S`—unchanged. That node is `FORK`:

```
S = a FORK( b | c ) .
```

`FORK` has three precise properties:

1. It is **yield-silent**. Reaching or choosing at a `FORK` never inserts a BSR yield, so there is no “fork group” in the result.
2. It is **call-silent**. Its branches execute in the current cluster. For `S`, the cluster start remains the start of `S`, so the branch nodes produce spans with the extents required by the original `S` alternatives.
3. It is **path-producing**. Prediction selects the fitting branches; one can continue in place, while any additional fitting branches become descriptors in that same cluster. It therefore preserves ambiguity without introducing a nonterminal.

The `FORK` itself preserves no grammar node because it represents none. It only routes execution. The nodes reached through it are responsible for the yields.

#### Why this is a cover

The parser must not merely recognize the same strings. It must report a derivation in terms of the grammar the user wrote. In the original graph there are two different `a` nodes:

```
S = a₁ b | a₂ c .
```

After factoring there is only one physical `a` node. If the new graph forgot where it came from, the parser could recognize the input but could not reconstruct which nodes of the written grammar had yielded.

Every node in the factored graph therefore carries a list called `origins`: references to the nodes in the grammar as written that it represents. In this example:

```
factored a  → origins { a₁, a₂ }
factored b  → origins { original b }
factored c  → origins { original c }
```

When an executable terminal matches, the parser does not store the yield under that factored node. It stores the same BSR span under every node in the factored node's `origins`. Thus the shared `a` supplies a possible yield to both `a₁` and `a₂`; the `b` branch supplies one to the original `b`, and the `c` branch supplies one to the original `c`.

For input `ab`, execution stays in the `S` cluster throughout:

```
factored a matches [0,1)  → yield on original a₁ and a₂
FORK chooses b            → no yield
factored b matches [1,2)  → yield on original b, with S's left extent 0
end of S                   → completion yield on original S
```

The extra yield on `a₂` cannot by itself create the second alternative: that alternative also needs a compatible yield for `c`, which this path never produces. The derivation builder then walks the original grammar graph—not the factored graph—and tiles each original alternative from these yields. `FORK` is neither visited nor emitted. The result is the original derivation `S = a b`.

This relationship is why the transformed grammar is called a **cover**. Its control graph may share prefixes and insert routing nodes, but every yield-producing action maps back to nodes of the grammar as written. `origins` performs that mapping, `FORK` changes control flow without producing a yield, and keeping its branches in the caller's cluster preserves the original span coordinates. Successful work in the cover can therefore be projected onto the original yields and derivations.

#### Inlining needs an end marker

Factoring sometimes has to expose a common prefix hidden behind leading nonterminals. For example:

```
S = A d | B e .
A = a b .
B = a c .
```

Substituting the leading calls reveals the useful grammar:

```
S = a b d | a c e .
  = a ( b d | c e ) .
```

But plain substitution has erased the points where `A` and `B` returned. Those returns belong in the original derivation. The cover retains them explicitly:

```
S = a FORK(
        b DONE(A) d
      | c DONE(B) e
    ) .
```

`DONE(A)` records the completion and call-occurrence yields that an actual return from `A` would have produced; `DONE(B)` does the same for `B`. These markers consume no input. Together with `origins`, they let the optimized graph execute the inlined paths while producing the same yields as the original calls.

The cover is therefore built in two understandable steps:

1. **Inline** a leading nonterminal when doing so exposes a useful common prefix, leaving `DONE` where that call originally ended.
2. **Abstract** equal beginnings into one shared path, leaving a `FORK` where the paths diverge.

Inlining and left factoring are standard grammar transformations. Attaching `origins` and `DONE` turns them into a cover that preserves the user's derivations (Gray and Harrison, 1972; Nijholt, 1980). Section 7 gives the references.

#### Removing left recursion, then covering the original grammar

Consider the conventional left-recursive expression grammar:

```
E = E p N | N .
N = n .
```

The first alternative calls `E` again without consuming input. The standard BNF-to-BNF transformation introduces a fresh definition `R` for the remaining rounds:

```
E = N R .
R = p N R | ε .
```

This recognizes the same strings. It starts with the base `N`, then performs zero or more `p N` rounds. It also removes the left-recursive call, so a deterministic input can run forward.

But it does not preserve the original derivation. For `n p n`, the written grammar derives:

```
E ⇒ E p N ⇒ N p N
```

The rewritten grammar derives `E ⇒ N R`; it contains a new `R` node and no inner `E`. That is fine for language recognition, but not for tinyGLL's yields: the parser must still record the completion of the inner `E` and the occurrence of the leading `E` in `E = E p N`.

The cover therefore keeps the shape of the standard transformation but replaces the helper definition with control nodes inside `E`:

```
E = N LOOP .

LOOP:
    FORK(
        END(E)
      | DONE(E-leading-call) p N → LOOP
    )
```

Read this in two stages. After the base `N`, the `FORK` chooses either to finish `E`, or to perform another left-recursive round. The round consumes `p N` and then returns to the same choice.

The `DONE` comes before `p N` because that is exactly where the inner `E` ended in the original derivation. If the base `N` read `[0,1)`, then `DONE` records both:

- completion of the inner definition `E` over `[0,1)`;
- completion of the leading `E` occurrence in `E = E p N` over `[0,1)`.

After `p N` extends the input position, another round's `DONE` records the next, larger inner `E`. On `n p n p n`, the successive round boundaries record original `E` spans `[0,1)` and `[0,3)`; choosing `END(E)` finally records `[0,5)`. Those are exactly the nested left extents needed to reconstruct:

```
E ⇒ E p N ⇒ E p N p N ⇒ N p N p N
```

`FORK` has the same role as in left factoring: it chooses between stopping and taking a round without producing a yield or entering a helper nonterminal. Both branches stay in the current `E` cluster, so every recorded span retains the start position of `E`.

#### What `LOOP` means

`LOOP` is not another `GrammarNode` kind. It is a name in the explanation for the `FORK` node just shown. The arrow `→ LOOP` is a back edge to that same node:

```
                 ┌───────────────┐
                 ↓               │
LOOP: FORK( END(E) | DONE(E) p N ┘ )
```

The implementation creates one `FORK` object and points the end of the round back to it. The diagram may render that edge as `↺`. Calling it `LOOP` makes the cyclic control flow readable, but no `LOOP` node is executed, no cluster is created for it, and no yield can be assigned to it.

This transformation is used only when there is a non-left-recursive base and each recursive round is known to consume input. When those conditions are not established, tinyGLL leaves the recursion in the grammar and the ordinary cluster machinery handles it.

EBNF brackets are first understood as equivalent BNF grammars. Write `G¹` for a parse of `G` that must consume something, and `G⁰` for one that must consume nothing. With fresh helper definitions `O`, `R`, and `P`:

```
( G )  ≡ G
[ G ]  ≡ O       O → G¹ | ε
{ G }  ≡ R       R → G¹ R | ε
< G >  ≡ P       P → G⁰ | G¹ R
```

These are canonical forms for nullable bodies. An optional or repeated round must consume, so it cannot add arbitrarily many empty rounds. The one-or-more form has two distinct cases: exactly one empty round, `G⁰`, or one or more consuming rounds, `G¹ R`—equivalently `G¹ { G¹ }`. This is why the parser distinguishes the needs *anything*, *nothing*, and *something*.

The cover then implements those equivalent grammars with calls and `FORK` nodes:

```
( G )  → call G, then next
[ G ]  → FORK(call G¹, then next | ε, then next)
{ G }  → FORK(call G¹, then LOOP | ε, then next)
LOOP:    FORK(call G¹, then LOOP | next)
< G >  → FORK(call G⁰, then next | call G¹, then LOOP)
```

Here too, `LOOP` names a back edge to a `FORK`, not a node kind. Thus EBNF adds no special parsing operation. The engine still needs only terminals, empty steps, calls, `FORK`, `DONE`, and definition ends; the call's need filters which results may follow each edge.

#### The complete `GrammarNode` vocabulary

It helps to separate the graph **as written** from the factored graph **used for execution**.

The ordinary BNF graph uses five node kinds:

- `T` is a terminal. It matches one input symbol and writes that span to its original terminal node or nodes.
- `N` is a nonterminal definition or an occurrence that calls one. A call enters the definition; its return writes the occurrence yield and continues after the call.
- `EPS` is an explicit empty symbol. It consumes nothing but writes an empty yield to its original `ε` node.
- `ALT` starts one alternative of a definition. `ALT` nodes link the alternatives together and point to their first symbols. They are graph structure and write no yields themselves.
- `END` finishes a definition. It writes the definition's completion yield and returns to the callers waiting for that definition.

The grammar as written also has four EBNF node kinds:

- `DO` represents `( G )`;
- `OPT` represents `[ G ]`;
- `KLN` represents `{ G }`;
- `POS` represents `< G >`.

These nodes are important in the original graph because the resulting derivation must contain the brackets the user wrote. They are not executed directly. The cover replaces them with calls, `EPS`, `FORK`, and back edges, but those executable nodes write their yields onto the original `DO`, `OPT`, `KLN`, or `POS` occurrence and body nodes.

The cover introduces only two new node kinds:

- `FORK` is a yield-silent choice inside the current cluster;
- `DONE` recreates the definition and occurrence yields of an inlined call.

Everything else that may look special in a diagram is built from ordinary nodes or graph metadata.

#### Hidden calls

Sometimes factoring finds a common prefix inside several different calls:

```
S = z A c | z B d | z C e .
A = a x .
B = a y .
C = a q .
```

After the shared `z`, the calls of `A`, `B`, and `C` all begin with `a`. We would like to read that `a` once. Directly inlining the three definitions at this point would be wrong, however. An inlined `DONE(A)` uses the current cluster start as the start of `A`, but the current cluster is still `S`, which started before `z`. The yields for `A`, `B`, and `C` would receive the wrong left extent.

The cover therefore creates a hidden definition—say `H`—and calls it after `z`:

```
S = z H( 0 → c | 1 → d | 2 → e ) .
H = a FORK( x → 0 | y → 1 | q → 2 ) .
```

`H` is not a new node kind. Its definition and occurrence are ordinary `N` nodes. Calling it creates a real cluster at the position after `z`, so the shared `a` and the completions of `A`, `B`, and `C` receive the correct start position.

The hidden call itself produces no `H` yield in the user's grammar, because there was no `H` there. Its executable nodes instead refer through `origins` and port metadata to the original `A`, `B`, and `C` definitions and occurrences.

#### Ports

The hidden definition has several possible meanings when it finishes. Completing `x` means that the original call was `A` and parsing must continue at `c`; completing `y` means `B` and continuation `d`; completing `q` means `C` and continuation `e`.

A **port** records that result. Each exit is an ordinary `END` node carrying a small port number:

```
END 0  → return as A, continue at c
END 1  → return as B, continue at d
END 2  → return as C, continue at e
```

On return, the port selects both the correct continuation and the original call occurrence that receives the yield. Ports therefore let one shared hidden definition stand for several original calls without merging their meanings. A port is metadata on `END` and on the calling `N`; it is not a separate `GrammarNode` kind and contributes no node to the reconstructed derivation.

#### Metadata and labels

Finally, three names describe relationships rather than node kinds:

- `origins` maps an executable node to the nodes in the grammar as written that receive its yields;
- a port maps one hidden-call exit to its original call and continuation;
- `LOOP` names a back edge to an existing `FORK`.

The distinction is useful: `FORK` and `DONE` are real execution nodes; hidden calls use ordinary `N` and `END`; `origins`, ports, and `LOOP` only explain how those nodes relate to the original grammar or to each other.

Factoring and LazyCNP reinforce each other: factoring postpones a split until the inputs truly differ; LazyCNP makes the shared prefix run like recursive descent.

### 6. The frontier prevents repeated private work

Delayed registration has a danger. Suppose one path privately parses a long call `E` at position `j`. A later path reaches the same `(E, j)`. Because the first cluster was never registered, the second path cannot find it and might parse all of `E` again.

With many paths and a long suffix, repeated private work can turn linear sharing into quadratic work.

LazyCNP prevents this with two positions:

- `frontier`: the greatest input position at which any call has entered fast mode;
- `priorFrontier`: the value of `frontier` when the current descriptor path began.

A path may enter fast mode only at a position strictly beyond its `priorFrontier`. Whenever a descriptor begins, it snapshots `frontier`.

Therefore, after one path runs a call privately at position `j`, later paths cannot also run privately at `j`. A later occurrence uses general mode: it creates or finds a registered cluster and becomes shareable.

This gives a useful work bound:

- each `(X, j)` can contribute fast work on at most one path;
- registered work is deduplicated like ordinary CNP;
- a call may be done once privately and once generally, but not privately on every path.

Thus LazyCNP does at most roughly the fast work of CNP plus the general work of CNP: about twice CNP's work in the constructed worst case, while usually doing much less bookkeeping on deterministic inputs.

The **watermark** is a smaller optimization. It is the greatest start position of any registered cluster. Beyond it, no registered cluster can exist, so the parser skips the global-table lookup. The watermark improves constants; unlike the frontier, it is not needed for the complexity bound. This is a familiar high-water-mark technique, but its application to CRF cluster lookup does not appear in the standard CNP description; it would also be valid, though less effective, in plain CNP.


### 7. The complete algorithm

The parser begins with a registered start cluster and one descriptor. Each descriptor restores its slot, cluster, and input position, snapshots the frontier, and runs nodes in a tight loop.

For each node:

- **Terminal:** if it matches, record its yield, advance the input and slot, and continue; otherwise stop this path.
- **Empty or DONE:** record the appropriate yields and continue.
- **Call:** discard it if prediction says it is not viable. Otherwise try fast mode using the four conditions above. If fast mode fails, promote the open path and perform the ordinary cluster/edge/pop operation.
- **FORK:** find viable branches. If one fits, continue with it in place. If several fit, promote the open path, then enqueue every branch.
- **End:** record the completion. A private cluster returns directly through its private edge; a registered cluster records a pop and resumes all return edges.

In compact pseudocode:

```
while a descriptor remains:
    restore (slot, cluster, input)
    priorFrontier = frontier

    while this path can continue in place:
        case terminal:
            match or stop
        case call X at j:
            fitting = predicted alternatives
            if j > priorFrontier
               and no registered (X, j)
               and (X, j) is not open
               and fitting.count == 1:
                make private cluster with one edge
                frontier = max(frontier, j)
                continue in its sole alternative
            else:
                register all private callers
                join/create (X, j), exchange edges and pops,
                and schedule fitting alternatives
                stop this path
        case fork:
            if several branches fit:
                register all private callers
                schedule all but one
            continue with one branch
        case end:
            if cluster is private:
                return directly to its sole caller
            else:
                record pop and resume every caller
                stop this path
```

LazyCNP is therefore best understood as **speculative recursive descent with a lossless upgrade path to CNP**. Prediction and factoring make long stretches single-path. Private clusters make those stretches cheap. Promotion restores full GLL sharing before a second path can observe them. Open-call detection handles recursion, needs handle empty repetition, and the frontier prevents speculation from changing the asymptotic cost.

The result is still a general parser: on a genuinely ambiguous grammar it behaves like CNP; on a deterministic or well-factored stretch it behaves much more like the parser one would have written by hand.
