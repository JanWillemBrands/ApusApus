# Lazy CNP and the factored cover

*An archive (2026-12-07).* Lazy CNP is a GLL parser that runs deterministic stretches like plain
recursive descent and makes descriptors, clusters and return edges only where the grammar really
branches. It was built in `tinyGLL`, proven in Bend, ported to ApusApus on 2026-12-06 and
reverted there on 2026-12-07 (section 6): on Swift it gained too little to carry its machinery.
tinyGLL and this document are the record. The tutorial is appendix A.

**The name.** It is still CNP: every cluster, return edge, pop, descriptor and yield it makes is
one plain CNP makes too (`lazy_saves_work`, section 5), and at a split the open calls become
exactly CNP's clusters. What changes is *when* a cluster is made: only once something can share
it. Until then a call is a cluster with one return edge that nobody else can see.

| Part | Where in tinyGLL |
|---|---|
| FIRST / FOLLOW on the nodes of the factored copy (a fixpoint), `viable` | `Prediction.swift` |
| EBNF brackets `( ) [ ] { } < >` | `Parser.swift` (reader), `Factor.swift` (calls and FORKs), `Derivation.swift` (trees) |
| grammar, descriptors, yields, `resume` and the descriptor loop, shared by both engines | `Parser.swift` |
| plain CNP: `enter` / `leave`, Need on return edges | `CNP.swift` |
| lazy CNP: the same, plus unregistered clusters, split, watermark, frontier, empty stamp | `LazyCNP.swift` |
| the factored cover: `origins`, FORK, DONE, hidden calls with ports, brackets, left recursion | `Factor.swift` |
| a standalone generated parser per grammar | `GenerateLazy.swift` (lazy CNP), `Generate.swift` (CNP, BNF only) |

The two engines are two files with no switch between them, so `diff CNP.swift LazyCNP.swift`
shows exactly what lazy CNP adds.

| Part | Where in Bend (section 5) |
|---|---|
| the step check: a GLL state as a view of its steps | `VIEW.bend` |
| the lazy parser, no step check, no fallback | `LAZY.bend`, `LAZY_LOG.bend`, `LAZY_EX.bend` |
| the factored cover | `COVER.bend`, `COVER_EX.bend` |
| seeding by need; ApusApus's steps checked | `NEED.bend`, `STEPCHECK.bend` |

## 1. Why

Measured on Swift.apus (Oracle.swift: 4,583 tokens, 125,468 descriptors, about 27 per token,
2026-11):

- 79% of decisions let through at most one alternative: the parse is deterministic there, but
  GLL still pays for a cluster, a return edge and descriptors at every call.
- The other 21% make all the waste, 98% of it dying within one token: about 76% from left
  recursion in the postfix-expression family, about 15% from alternatives with different first
  symbols but the same first token, at most 4% from alternatives with an identical first symbol.

So: run the deterministic part cheaply (lazy CNP), and remove the busiest non-LL(1) sites by
grammar transformations kept as a cover (left recursion to loops, inlining plus left factoring).

## 2. The design

### The pipeline

```
grammar as written ──reader──▶ nodes as written (EBNF brackets)        Parser.swift
                    ──factor──▶ the factored copy: BNF with FORK/DONE   Factor.swift
                    ──predict─▶ first/follow on every factored node      Prediction.swift
input ──engine (shared loop + enter/leave)──▶ yields, keyed by nodes as written
                                           ──▶ derivations                Derivation.swift
```

The user's grammar is never changed. The engines run on the factored copy only, and every yield
they write lands on a node as written, with the extents the grammar as written gives it. So
yields, derivations and diagrams are those of the grammar as written.

### Notation

| Written | Means |
|---|---|
| `X = α .` | a production: `=`, never `::=` |
| `X = α·β` | a slot: the dot is how far the parse has got in X's alternate |
| `G` | a call of G that may read anything, including nothing (the need *anything*) |
| `G¹` | a call of G that must read at least one character (the need *something*) |
| `G⁰` | a call of G that must read nothing (the need *nothing*) |
| `ε` | reads nothing |
| `FORK( … \| … )` | a choice inside an alternate, in the caller's cluster |
| `DONE(X)` | where an inlined X ends: the yields X's call would have written |
| `↺` | (factored text) back to a node already on this path: a loop |
| `→p` | (factored text) the end of a hidden call's port p |
| ALT, END, FORK, DONE | node kinds, in capitals; `seq` and `alt` are the links, in lowercase |

The need is a property of the occurrence, not of G: the same body G is called as G¹ by the rounds
of a loop and as G⁰ by the first round of `< >` over nothing.

### CNP in four words: enter, leave, resume, cluster

A **cluster (A, j)** is a notebook for "A, starting at j": its **returns** (return edges: who
waits, from where, with what need) and its **pops** (where A, started at j, has ended so far).
A descriptor `(L, cluster, i)` is pending work: continue at slot L, in that cluster, at i.

- **enter** "I want A at j": add yourself as a waiter in (A, j). A new notebook starts A (a
  descriptor per viable alternate); an existing one hands you its pops through `resume`.
- **leave** "A, started at k, ended at i": add `i` to the pops (once), and `resume` every waiter.
- **resume** "one waiter, one ending", the one place a return is handled: does the waiter's need
  accept the span (`something` refuses an empty one, `nothing` a non-empty one)? Then write the
  occurrence's yield and go on after the call, if that is viable.

Results reach a waiter through `leave` (it came first) or `enter` (it came after the pop); both go
through `resume`, so arrival order does not matter.

### Need

Brackets give "reading nothing" exactly one tree: a pick of `[ ]` must read something (the skip
reads nothing), every round of `{ }` and `< >` must read something, and only `< ε >` over nothing
has one empty round. The need belongs to the call, so it is kept **on the return edge**: one
shared cluster, each waiter filtering in `resume`. A cluster started only by `something` callers
seeds only the alternates that can begin with the next character; when an `anything` caller
arrives later it also seeds the alternates that read nothing, once (`seededEmptyAlternatives`).

| Where the need is kept | Effect |
|---|---|
| in the body (one cluster per need) | the same work twice |
| nowhere (filtered when building trees) | empty rounds parsed for nothing |
| **on the return edge** | one cluster; `{ A B } c` (nullable A, B) on `c`: 7 → 1 descriptors |

Without need-aware seeding `{ a | ε } b` loses its fast path (lazy CNP 1 → 30,001 descriptors,
11.6 → 30.3 ms at 10,001 characters); over the check corpus lazy CNP makes 2.5% more descriptors.

### Prediction

`viable(node)` is FIRST of the rest of the alternate from that node, or ε in it and the node's
FOLLOW: one character of lookahead. A caller that needs something asks FIRST alone. The sets are
a fixpoint over the factored definitions reachable from the start symbol (a loop is a cycle);
nothing is computed at parse time. FOLLOW is global, so a step may pass that dies later, but no
step that could succeed is stopped. Starting from the start symbol matters: definitions left
without callers by a factoring step polluted FOLLOW and made loops split.

### The factored copy (the cover)

| Node | Meaning |
|---|---|
| `T` | a terminal |
| `EPS` | reads nothing |
| `N` | a call, with the caller's need; a hidden call may have ports |
| `FORK` | a choice inside an alternate, in the caller's cluster; its `alt` chain lists the branches |
| `DONE` | the end of an inlined nonterminal: writes the yields its call would have written |
| `END` | the end of a definition; a port when it ends one nonterminal of a hidden call |

Every factored node has `origins`, the nodes as written it stands for (several where alternates
merged), and writes its yield on each. It is built per definition in four steps:

1. **Left recursion as a loop.** `X = β | X α` runs as `X = β LOOP`,
   `LOOP = FORK( on | DONE(X·) α ↺ )`, all in X's own cluster. Every node of a left-recursive
   chain starts where X starts, at `cU`, so a round's yields get the extents of the grammar as
   written, and the DONE writes the inner X's completion and the leading occurrence. Used when X
   has a base and no round can read nothing (until 2026-12-07: when a terminal followed the
   leading X; see section 6). Indirect left recursion is made direct first by substituting the
   leading nonterminals that lead back to X, each with its DONE (Nijholt §5.1). All recursive
   alternatives take part or none. X is inlined elsewhere in this loop form too.
2. **Inline** a nonterminal at the start of an alternate: its alternates, then `DONE`; only where
   that lets more alternates share their beginning, never one already being inlined, at most 32
   alternates. Only leading nonterminals: a yield needs its alternate's left extent, and the
   registers hold only `cU`.
3. **Abstract** (left factoring) the beginnings alternates share, as a trie, with a `FORK` where
   they part. Shared by key: a terminal by name, a call by definition, a bracket by kind and body
   as written, all DONEs together.
4. **Hidden calls.** A `FORK` whose branches begin with different nonterminals that begin alike
   becomes a call of a hidden definition H: their alternates, inlined and abstracted, each ending
   at the port of its nonterminal; the call goes on at that port's branch. One H per set of
   nonterminals, an ordinary shared cluster.

Brackets are not engine concepts:

| Written | Factored |
|---|---|
| `( X )` | call G |
| `[ X ]` | FORK(call G¹ \| skip) |
| `{ X }` | FORK(call G¹ → LOOP \| skip), LOOP: FORK(call G¹ → LOOP \| on) |
| `< X >` | FORK(call G⁰ \| call G¹ → LOOP) |

In grammar terms an in-cluster FORK is a hidden nonterminal in tail position and LOOP its tail
recursion, so what the engines run is BNF; DONE and ports keep the yields exact.

Example, `T = L | X`, `L = i k X`, `X = i Y s`, with origins in braces:

```
T:  ALT → i{L.i, X.i} → FORK ─┬─ k{L.k} → X{L.X} → DONE(L) → END(T)
                              └─ Y{X.Y} → s{X.s} → DONE(X) → END(T)
```

### The data

| Thing | Fields |
|---|---|
| `ParseCluster` | `definition`, `start`, `returns`, `pops`, `seededEmptyAlternatives`, `state` |
| `ClusterState` | `unregistered`, `privatePath(edge)` (one path owns it), `registered` (in `crf`, shareable) |
| `ReturnEdge` | `slot` (the call node), `caller` (a cluster), `need` |
| `Pop` | `end`, `port` |
| `Descriptor` | (`L`, `cluster`, `i`) |
| registers | `cL` slot, `cC` cluster, `cI` position; `cU = cC.start` |

A cluster is an object that descriptors and edges hold, so a return reaches its edges without a
dictionary lookup; `crf` serves only sharing.

### One loop, two engines

`Parser.swift` runs the descriptor loop and `resume` for both engines:

| Node | Step |
|---|---|
| `T` | match: yield, advance; else the path ends |
| `EPS` | yield, on |
| `N` | `viable`, then `enter`; on in place only if `enter` says so |
| `FORK` | on in place with the first branch that fits; every other fitting branch is a descriptor in the same cluster (`willSplit` first; the current path claims its own branch in `unique`) |
| `DONE` | the completion and occurrence yields of the inlined call, from `cU` |
| `END` | the completion yield, then `leave(port)`; on in place only if `leave` says so |

An engine is `enter`, `leave`, and two hooks: `startPath` (a descriptor starts) and `willSplit` (a
FORK splits). CNP.swift is 54 lines, LazyCNP.swift 175.

**Lazy CNP** adds one case to each:

- `enter` goes **fast** when the position is beyond the `priorFrontier`, there is no registered
  cluster (X, j) (the lookup is skipped beyond the `watermark`, where none can exist), (X, j) is
  not already open on the current path (`recursiveWithoutConsuming`: left recursion that the
  cover did not remove needs GLL), and exactly one alternate fits. Then it makes a **private**
  cluster with its one return edge and runs that alternate in place: no dictionary entry, no
  descriptor.
- `leave` from a private cluster returns straight to its caller, through the same need test and
  yield as `resume`.
- `willSplit`, and any `enter` that cannot go fast, **registers the open path**: every private
  cluster up the chain of edges, at the moment a second path could need them.
- `startPath` sets `priorFrontier = frontier`, the highest position any call ran fast at.
- **The empty stamp.** When a fast call of X returns having read nothing, `leave` stamps X with
  the position and the port (two integers per definition). A later fast `enter` of X there, for
  a caller that accepts empty, returns as the first did. No reset is needed: a stamp at or below
  the prior frontier is never read, so every stamp read is the current path's.

### The generated parser

`GenerateLazy.swift` writes a standalone Swift parser for one grammar: factoring and prediction
happen in the generator, and the generated file has one `switch` case per factored node, with
FIRST, FOLLOW and the origins as tables; the engine is LazyCNP.swift's, line for line. On the
small language (BNF, 10,009 characters): generated lazy CNP 9.7 ms, interpreted 17.9 ms,
generated CNP 60 ms (before left recursion was covered: 22, 38 and 60 ms).

## 3. Correctness and the bound

**The invariant: a private cluster is used by the current path alone.** Nothing else can refer
to it, so it completes at most once and needs no pops. A split registers the whole open path
before a second path exists; a registered cluster that was fast is still open, so its empty pop
set is right. Registering only the innermost call breaks the invariant (a call left private gets
descriptors through a registered callee's returns, completes on several paths without pops, and
later joiners miss those returns): it passed the corpus once and failed in 11 of 40 runs on
`S = { { x } } .`, depending on the hash seed. Hence five hash seeds in every check.

**Every step is a CNP step**, proven in Bend (`lazy_saves_work`) and checked yield for yield.

**The bound: at most about twice CNP's work.** Without a bound lazy CNP is asymptotically worse:
on `S = a S | Z . Z = W E . W = a W | ε . E = c { d } .` with aⁿ c dⁿ, n paths reach E at the
same position and each would run it fast again (n = 800: 833 ms against CNP's 7.8 ms). The
frontier stops it: once any path ran (X, j) fast, every later path has its prior frontier at or
beyond j, so (X, j) never runs fast on two paths. Then:

1. *Fast work*: each (X, j) runs fast at most once, each step a CNP step: ≤ CNP's work.
2. *General work*: on registered clusters, each step a CNP step at most once (`crf`, `unique`),
   including one rerun of a call another path ran fast first: ≤ CNP's work.

So lazy CNP ≤ about 2 × CNP + O(n). Measured on that grammar: 5,602 descriptors against CNP's
6,403, 6.6 ms against 6.2 ms. Within one path the frontier does not help: calls that read nothing
return to the same position, and `S = A1 A1 . A1 = A2 A2 . … Ak = ε` ran 2^(k+1) − 2 fast calls
(k = 16: 131,070 calls, 129 ms) where CNP makes 3k + 1 descriptors. The empty stamp fixes it (k
fast calls), at no measurable cost; it is packrat memoisation (Ford, ICFP 2002) cut down to empty
spans at the current position. The price of the frontier: a second path through a stretch an
earlier path ran fast goes general, most of P's descriptors below.

**How it is checked.**

- `tools/tinygll/check.sh`: the ApusApus test grammars translated (`translate.py`) plus hand-made
  ones, 200 grammars and 34,004 inputs (pass/fail cases and every input up to length 4 to 7).
  Lazy CNP equals CNP in every yield in five processes (five hash seeds); CNP equals a frozen
  general-mode reference (`tools/tinygll/reference`, CNP of 2026-11-21 on the grammar as written)
  in acceptance and derivation trees; all meet ApusApus's pass/fail expectations.
- `tools/tinygll/check-generated.sh`: the generated parser on 188 grammars of the same corpus:
  acceptance and every yield equal the interpreter's.
- `tools/tinygll/bench.sh` and `bench-generated.sh`: fixed long inputs, against saved baselines.
- `tinyGLLTests`: the generated parser against the interpreter on long programs of the small
  language, in BNF and EBNF. (The `tinyGLLTests` scheme does not rebuild the app: build `tinyGLL`
  first.)

## 4. Results in tinyGLL

The grammars: L1 BNF expressions (LL(1)); L2 `E { p E }`; L3 `{ a }`; L4 `{ a | ε } b`; L5
`{ [ a ] b }`; L6 `{ a | a a }` and L7 `S = b | S S | S S S` (ambiguous); M1 one early split;
M2 labels against expressions; M3 two readings sharing an expression; M4 two readings that both
survive; M5 M2 after a shared `a`; B the bound grammar above; P a small programming language
(statements, blocks, dangling else, labels against expressions, calls against variables,
precedence); Q the same with postfix expressions (as loops, left-recursive, indirect as in
Swift.apus).

**Where it ended** (2026-12-05, median of five; lazy descriptors, ms; CNP from
`baseline-2026-11-23-forks-*`, the Q rows from `-2026-12-02-indirect-*`):

| Case | Length | CNP descriptors | CNP ms | Lazy descriptors | Lazy ms |
|---|---|---|---|---|---|
| L1 expressions (LL(1)) | 9,999 | 40,001 | 40.1 | 1 | 21.6 |
| L3 `{ a }` | 10,000 | 20,001 | 20.3 | 1 | 11.1 |
| M2 labels against expressions | 10,000 | 15,001 | 17.0 | 1 | 10.5 |
| M4 two readings survive | 10,000 | 12,501 | 17.7 | 1 | 11.2 |
| L7 `S S S` (ambiguous) | 30 | 2,178 | 3.8 | 2,146 | 3.8 |
| B the bound | 1,601 | 6,403 | 6.2 | 5,602 | 6.6 |
| P small language | 10,009 | 23,803 | 30.4 | 377 | 19.2 |
| Q postfix, left-recursive | 10,029 | – | 32.7 | 266 | 21.8 |
| Q postfix, indirect | 10,029 | – | 33.1 | 266 | 23.4 |

Where the input is deterministic, possibly after factoring, lazy CNP needs one descriptor and is
1.4 to 1.9 times faster; where it is truly ambiguous it is CNP. Even 40,001 → 1 descriptors is
only 1.9× in time: every character is still matched, predicted and given its yields.

**What each step brought** (lazy CNP, P and the cases it was aimed at):

| Step (date) | Effect |
|---|---|
| fast mode with frames (11-22) | P 27,459 → 13,825 descriptors, 30.8 → 28.2 ms; M3 slower (repeated fast work) |
| clusters as objects; register the whole open path (11-22) | P 27.1 ms; a return needs no lookup |
| the frontier (11-22) | B linear again; P 27.6 ms |
| inline + abstract (11-22) | P 14,409 → 126 descriptors, 27.6 → 19.4 ms; M2, M3 deterministic; CNP itself 12% faster |
| brackets alike merged; hidden calls with ports (11-22) | M4 8,752 → 1 (11.3 ms); M5 6,502 → 1; B 9.3 → 5.5 ms |
| brackets as FORK graphs, one descriptor loop (11-23) | loops 10–14% slower (one FORK step per round), calls faster (L1 12%); P 126 → about 380 descriptors (the frontier's insurance) |
| left recursion as a loop (12-02) | Q left-recursive 29,714 → 266 descriptors, 38.5 → 20.9 ms; generated BNF small language 22.3 → 9.7 ms |
| indirect left recursion, reachable-only prediction (12-02) | Q indirect 10,783 → 266, 25.2 → 20.1 ms |
| empty stamp (12-04) | the nullable chain from 2^(k+1) − 2 fast calls to k; nothing else changes |
| left recursion when no round reads nothing (12-07) | L7 now a loop: 2,178 → 2,146 descriptors, same time |

**Tried and rejected.**

- *Elkhound's rule* (go fast only when the worklist is empty): the worklist is depth first, so
  after the first split everything runs slow (`S = A T`, `A = a | a`, 300 × `b`: 307 descriptors,
  as plain GLL; fast mode per path: 4).
- *Brackets as plain nonterminals* (Bend's EBNF translation, "2B"): correct and simpler, but 1.5
  to 2.4 times slower on brackets (L3 9.9 → 20.0 ms): a round became two nested calls.
- *Registering only the innermost call*: wrong (section 3).
- *A memo of fast calls*: a lookup keyed by (call, position) is the cluster lookup fast mode
  exists to skip.

**Costs that stay.** `origins` cost L1 about 4% (precomputed node numbers, a direct path for one
origin); dead wood differs from the grammar as written (a merged node predicts with the union of
its origins' sets), derivations do not.

## 5. In Bend

**A GLL state is a view of its steps.** Apart from the steps and the root, everything in it can be
read off the steps: a descriptor (q, d ≥ 1, k, j) from a step `Bsr{q, d, k, _, j}`, a cluster
(x, i) from the root or a descriptor at i whose next item is x, a return edge from a descriptor
whose next item is the called x, a pop from a descriptor at the end of a production. So engines
are untrusted and their steps are checked.

| Law | What it says |
|---|---|
| `steps_every_parse_step` (`VIEW.bend`) | a step set that passes the step check contains every step of every parse tree, however it was computed |
| `lazy_saves_work` | every fact of the lazy parser's state is one plain GLL makes too |
| `lazy_finishes` (`PROOF_BUDGET.bend`) | with fuel ≥ 1 + \|univ\| and `depthBound` (linear in n), the lazy parser ends; at most \|univ\| = O(\|G\|·n²) descriptors, each run in place O(\|G\|·R·n) steps. Only the stamp is needed: without it the nullable chain is the counterexample |
| `lazy_complete` | whenever lazy CNP finishes, its state holds every step of every parse tree the predictor admits: a ghost log (`LAZY_LOG.bend`, checks P1–P8, all holding on 338 exported Swift-suite grammars; registering only the innermost call fails P6 on 10, a stamp that skips its caller's step fails P1 on 4), a walk proving the checks complete (`PROOF_LAZY_WALK.bend`), and a run invariant proving lazy CNP always passes them (`PROOF_LAZY_RUN/STATE/INV.bend`) |
| `lazy_every_parse_step`, `lazy_parser_answers` | the lazy parser misses no step and always answers, from the algorithm itself: no step check, no fallback since 2026-12-05 |
| `inline_covers`, `abstract_covers`, `covers_chain` (`COVER.bend`) | both primitives are covers, and covers compose |
| `loop_covers` (`PROOF_GROUP`, `PROOF_LOOP`) | left recursion as group + abstract + loop is a cover (map rules Rooted/RootedHead find X's start through the roots) |
| `factor_covers`, `okPrims` | any factoring given as data (a list of primitives) is a cover |
| `cover_every_parse_step`, `lazy_cover_every_parse_step` | a set with every parse step of F, carried back, has every step of G; also for the lazy parser run on F |
| `oracle_with`, `extent_with` | the oracles (@left, @right, >?>, >!>, @prefer, @avoid, @longest, @shortest, in any combination) choose the same trees on a factoring's steps carried back as on G's own |
| `need_every_parse_step` (`NEED.bend`) | seeding by need, as tinyGLL and ApusApus do, misses no step |
| `STEPCHECK.bend` | ApusApus's own steps, mapped to the core, pass the check by need (`BendCheck.stepsPassTheCheck`, every test case) |

FORK, DONE and ports are not modelled: they are the engines' way of running hidden nonterminals
in tail position while keeping yields exact. Bend's lazy parser on its examples (`LAZY_EX`):

| Grammar | Descriptors predicting GLL → lazy | Clusters |
|---|---|---|
| list `L = a L \| ε`, 8 tokens (LL(1)) | 27 → 1 | 10 → 1 |
| `{ c }`, 4 rounds | 23 → 1 | 10 → 1 |
| `[ a ] b` | 7 → 1 | 3 → 1 |
| `E = E + E \| n` (ambiguous, left-recursive) | 21 → 15 | 3 → 3 |
| `< ( d \| ε ) >` (need-aware FIRST) | 27 → 13 | 11 → 7 |

## 6. The port to ApusApus (2026-12-06), and why it was reverted (2026-12-07)

**What was done.** Lazy CNP on ApusApus's native EBNF graph (a nonterminal and a bracket are both
calls with a cluster keyed by (node, start); a loop re-enters its own cluster): clusters as the
register `cC`, private clusters with one return edge, `registerPath` at every split (several
viable alternates, `[ ]`/`{ }` with skip and body both viable, a multi-match token, a loop pop
with exit and round), the watermark, the empty stamp, private loop pops. Then the cover from
`Factor.swift`: abstract, inline, left recursion as a loop. Every step passed the full suite
(24,268 cases). The whole port is kept as `tools/perf/lazycnp-port-2026-12-06.patch`; the
snapshot before it is `tools/perf/baseline-2026-12-05/`.

**The numbers** (frozen file `grammars/sampleLargeFile.swift`, CPU of the parse alone):

| Engine | CPU | Descriptors | Clusters | Yields | Peak memory |
|---|---|---|---|---|---|
| baseline (pushed, 2026-12-05) | 3.61 s | 1,837k | 937k | 1,387k | 593 MB |
| lazy CNP, with the prediction fixes below | 2.95 s | 1,217k | 676k | 1,387k | 442 MB |
| the same, fast mode off | 2.99 s | – | – | 1,387k | 631 MB |
| + abstract | 2.85 s | 1,045k | – | 1,404k | 476 MB |
| + inline | 2.67 s | 850k | 511k | 1,512k | 437 MB |
| + left recursion as a loop | 2.63 s | 786k | 480k | 1,522k | 470 MB |
| **reverted**: plain GLL with the prediction fixes | 2.92 s | 1,837k | 937k | 1,387k | 600 MB |
| + one set representation (`TerminalSet`) | 2.77 s | 1,837k | 937k | 1,387k | 584 MB |

Lazy CNP itself bought memory (−30%), not time; the cover bought 11%. The prediction fixes, which
need neither, bought more than both together, and stay. Overall the port reached 1.37× against
the baseline, about what tinyGLL gives on the small language (1.5×), but for much more code.

**Where the plain engine's speed-up comes from** (each fix put back alone, three runs each; the
parse does identical work, the same descriptors, clusters and yields):

| Change | Saves | Why it was slow |
|---|---|---|
| prediction by words | ≈ 0.30 s | choosing an alternative asked the lex cache once per terminal of FIRST, often dozens; now one AND of a few machine words with the terminals known to have been tried and to match at that position, lexing only those never asked there |
| mismatch bookkeeping on IDs | ≈ 0.15 s | every failed alternative (621k) and rejected return (470k) copied a set of terminal names and hashed every string in it; now a few word operations, names made only for a message |
| exclusions by literal length | ≈ 0.13 s | an identifier was compared with every excluded keyword (about 100); now only those of its length |
| token start per position | ≈ 0.09 s | prediction moves between a few positions, and each move re-skipped the trivia; now each position remembers where its token starts |

All four put back together: 3.57 s against the baseline's 3.61 s.

**Why Swift is not the small language.**

- *Real local nondeterminism.* The small language runs at 0.04 descriptors per character; the
  frozen file (about 70–76k tokens) at 10 descriptors, 6 clusters and 20 yields per token even
  after all factoring. The grammar reproduces swift-syntax's trees, and many alternates begin
  alike and are decided a token later (largest remaining split site: `primaryExpression →
  genericIdentifier | moduleGenericIdentifier | …`, 16.5k splits). Lazy CNP pays only where paths
  do not split.
- *A per-token floor.* Every token is still lexed, predicted and given its yields; on Swift that
  is most of the parse, and the profile after the port was flat (hashing and sets 10–15%,
  retain/release about 8%, strings in the lexer about 7%). The next lever is representation
  (Scott and Johnstone, *Structuring the GLL parsing algorithm for performance*), not the
  algorithm.

**What was learned.**

1. *Prediction by words* (above; kept in ApusApus). General; tinyGLL's one-character tokens make
   its prediction cheap already.
2. *The integer frontier blocks most fast calls on real input* (85% on Swift). A per-call gate
   keeps the guarantee with far fewer blocks: a call (X, j) run fast belongs to the path that ran
   it, and no other path may run it fast. Each (call, position) then runs fast at most once, so
   fast work ≤ CNP's by a simpler argument than the frontier's. Not in tinyGLL or Bend
   (`LAZY.bend` models the integer frontier): open.
3. *Probes and private clusters.* A parse predicate's probe at a call open on the current path in
   fast mode must register the path, never make a second cluster at the same key
   (`OracleDisambiguationTests/inadmissibleRivalDoesNotWin`).
4. *Left recursion as a loop needs "no round reads nothing"*, not "a terminal after X": Swift's
   postfix chain is `X = X ifConfigSameLine >s< postfixOperator`. Folded back into tinyGLL
   (`Factor.swift`, `readsNothing`, a nullability fixpoint of its own since factoring runs
   before FIRST): check.sh identical on all inputs, only L7 changes. A probe on the leading X asks
   about where X starts, so it moves to the start of the bases.
5. *Inlining and probes.* An occurrence that carries a probe must stay a call: inlined, it would
   be a DONE and probe nothing (`if let x = y {} as Int` was accepted). Inlined alternates also
   escape the call's prediction of the definition as a whole: on Swift 9% more yields, all dead
   wood.
6. *Memory of the factored engine* was not live data: about 30 MB of "Malloc Large (empty)", old
   storage of large sets left by doubling.
7. *Per-run state sized by the grammar* (the empty stamp) cost 10% where sub-parses (trivia,
   structured tokens) run the engine very often: reset only the entries touched.

## 7. Where the ideas come from

- **GLL and CNP.** GLL is Scott and Johnstone's (*GLL parsing*, 2010). The form used here
  (clusters (X, k), descriptors (L, k, i), `call`/`rtn`/`ntAdd`, the BSR set of yields instead of
  an SPPF) is Clustered Nonterminal Parsing from *Derivation representation using binary subtree
  sets* (Scott, Johnstone, van Binsbergen, 2019) and *A reference GLL implementation* (2023).
  `enter`/`leave` are the papers' `call`/`rtn`; the pops are GLL's contingent return set P, a need
  Earley's algorithm has too (*Structuring the GLL parsing algorithm for performance*).
- **resume** is ours: the two copies of "deliver an ending to a waiter" in `call` and `rtn`, made
  one function.
- **Prediction** is classic LL(1): FIRST, FOLLOW and select sets (Aho, Sethi, Ullman); the GLL
  papers apply them through `testSelect`. The rules are Bend's (`TABLES.bend`).
- **EBNF loops** as one shared call follow *GLL Syntax Analysers for EBNF Grammars* (Scott,
  Johnstone); that a group at the end of an alternate needs no return point is the observation
  behind FGLL (*Structuring the GLL parsing algorithm for performance*).
- **Need** is this project's: the rule on empty brackets and Bend's needs on occurrences, related
  to the ε-free variants of nonterminals in classic ε-removal, but kept at run time on the caller.
- **Lazy CNP** is inspired by Elkhound (McPeak and Necula, 2004), which runs plain LR while there
  is one stack top and GLR only where the parse splits; its condition does not carry over to
  depth-first GLL (section 4), so here each path goes fast on its own and a split turns its open
  calls into clusters. ANTLR's ALL(*) (Parr, Harwell, Fisher, 2014) is related in spirit.
  *Prior art checked*: the original GLL paper and *GLL parse-tree generation* (§4.6) give LL(1)
  nonterminals a template that skips the descriptor, decided statically, but calls still create
  stack nodes, edges and pops; *A reference GLL implementation* adds a FIFO short circuit and says
  the conditions for suppressing descriptors "are yet to be fully studied"; ART v2 declares an
  unused option `artExploitDeterminism`; Iguana's LL(1) sub-grammar detection is commented out.
  Not found: calls without any cluster or edge, materialised only at a split; the per-position,
  need-aware decision; fast mode per path.
- **The cover.** Left factoring and the removal of left recursion are textbook (Aho, Lam, Sethi,
  Ullman, *Compilers*, §4.3.3–4.3.4; Kurki-Suonio, CACM 9, 1966; Foster, The Computer Journal
  11(1), 1968), as is substituting a leading nonterminal (Nijholt, *Context-Free Grammars: Covers,
  Normal Forms, and Parsing*, LNCS 93, 1980, §5.1, §5.2.1). Keeping the original trees is what
  covers are for (Gray and Harrison, JACM 19(4), 1972; Nijholt, the book, and *From LL-regular to
  LL(1) grammars*, RAIRO 16(4), 1982). FGLL (*Structuring the GLL parsing algorithm for
  performance*, §3.5–3.6) factors each nonterminal's productions into a trie (FBNF groups, our
  FORK) and maps end-of-alternate slots back after the parse; they find most of GLL's gain comes
  from left factoring. Bilyk (Onward! 2025) removes left recursion and common prefixes while
  building the original trees through parsing actions, excluding empty derivations. Warth,
  Douglass, Millstein (PEPM 2008) grow a left-recursive seed in packrat parsing, the base-then-
  rounds shape. ART's GIFT fold-under annotation reads back like our abstract. Not found: inlining
  leading nonterminals with DONE, hidden calls with ports, merging brackets written alike, yields
  written on the user's slots during the parse, the rounds of a left-recursion loop in the
  definition's own cluster.

## 8. Open

1. **The bound in Bend.** Lazy CNP ≤ about 2 × CNP + O(n) is argued (section 3), not proven;
   `lazy_finishes` bounds the work by O(|G|·n²) descriptors, not by CNP's.
2. **The per-call fast gate** (section 6, lesson 2) in tinyGLL and `LAZY.bend`.
3. **Dead wood** differs from the grammar as written; exact dead wood needs a test per origin.
4. A static `mayRecurseWithoutConsuming` per definition could let most definitions skip the
   open-call scan; independent of the cover, unmeasured.

## 9. Design: what stops the cover on Swift, and how to lift it (2026-12-11)

**The measurement.** `resolutionStatistics()` (Descriptor.swift, `APUS_DECISION_STATS=1`) looks at
every call where more than one alternate passed `viable` on four Swift files (plain GLL, the grammar
as written). For each alternate it finds the terminals that can read the first token there, reached
through leading calls and brackets as inlining would reach them, together with the gates passed,
the terminal's exclusion, and whether an occurrence on the way carries a probe. A decision is then
labelled by the hardest pair of alternates to share:

| What stops sharing the first token | Decisions | Main sites | Static LL(2) resolves |
|---|---|---|---|
| nothing: the cover shares it today | 56–57% | the postfix and type chains (fan-out) | 56–63% |
| a probe on a leading occurrence | 26–27% | `functionCallExpression` (`@right( literal, typePrimaryExpression )`), labelled expressions, `trailingClosures`, `infixExpression` | 56–62% |
| exclusions only | 10–11% | `primaryExpression` (`expressionIdentifier` excludes `await`, `identifierToken` does not) | 85–89% |
| different terminals, same text | 2–3% | operators, `conditionList` | 7–21% |
| an alternate that reads nothing (FIRST/FOLLOW) | 4% | `statement` | 41–54% |
| gates | < 0.5% | | |

This is a first-token analysis: "nothing" means the first token can be shared, not that the split
disappears. Gates matter after the first token (the `.` gates of a member access), not before.

**Probes (the large one).** A probe (`slotProbes`: the targets of `>?>`/`>!>` on an alternate's
first slot, of `@right( … )` on a first body symbol, of `@left( … )` on a last one) is an action at
a slot: when the parser stands there at position i, it calls the target at i with no return edge
(`MessageParser.probe`). The Oracle reads the target's yields; Bend states the predicates on G and
the input, so the engine's only duty is that the forest holds the target's steps from every
position where the written grammar would have probed it. Two properties make probes easy to move:

1. *Probing more is harmless.* An extra probe adds a cluster and its yields, which are dead wood
   unless the parse uses them (`YieldGraph` removes them); the Oracle's verdicts do not change.
2. *A leading occurrence starts where its alternate starts.* Inlining only replaces a leading
   occurrence, recursively, so every probe of an inlined chain belongs to position 0 of the list
   that results.

So: a list remembers the probes due where it starts, and the node the trie builds for position 0
of a group carries the union of its lists' probes. The engine already fires `slotProbes` on any
node it stands on, `DONE` and `FORK` included, in fast mode too. The probe of a call open on the
current path in fast mode registers the path instead of making a second cluster (section 6,
lesson 3). The port does this already for left recursion (a `.probes` item before the bases); the
change generalises it:

- `List` gets `probes: [GrammarNode]`, due where the list starts; the `.probes` item goes.
- `inline` and `substituteLeft` drop the `first.slotProbes.isEmpty` guard; a list made by inlining
  inherits the probes of the occurrence it replaced, plus those of the list it came from.
- `leftRecursion` puts the leading X's probes on the bases' `probes` instead of an item.
- `trie`/`path`: the node built at position 0 for a group (an entry, a `DONE`, or a loop's `FORK`)
  gets the union of the group's `probes`.

Over-probing happens only where lists with different probes share their first node: then each
probe fires for all of them, which the engine does today anyway (every alternate of a fan-out
decision is started, so its probes fire).

*Bend.* `oracle_with` and `extent_with` already show the Oracle chooses the same trees on a
factoring's steps carried back. What is new is an obligation on the engine: for every probe
(target, i) of the written grammar's run, the factored run probes target at i. It follows from
(2) and the cover map (each factored node at position 0 of a list stands for the leading
occurrences that list inlined), and could be stated as a law next to `cover_every_parse_step`.

**Exclusions (second, smaller).** An alternate whose ALT has an exclusion (propagated from its
leading terminal) is pinned: never shared, never inlined. That is a choice for prediction, not
for correctness, because the terminal node keeps its own exclusion in `tokenMatch`. The general
fix is alphabet refinement: `identifier ---(E₁)` and `identifier ---(E₂)` share a node that
excludes E₁ ∩ E₂; each origin gets the shared node's yield only when the token is not in its own
exclusion, and each branch after the shared node carries the rest of its exclusion as a
lookbehind on the token just read. Since static LL(2) already resolves 85–89% of these decisions,
this comes after probes.

**The test** (the port restored, then): (a) the frozen benchmark (`sampleLargeFile.swift`, CPU of
the parse) and the full suite under five hash seeds, for the port as it was; (b) the same with
probes inlined; (c) the probe on decisions with factoring on, to see which blockers remain.

**Results (2026-12-11, port restored on branch `lazycnp-port-again`, one machine, median of 3):**

| Engine | CPU | Descriptors | Clusters |
|---|---|---|---|
| plain (`APUS_PLAIN=1 APUS_NOFACTOR=1`) | 2.88 s | 1,837,127 | 936,634 |
| lazy CNP, no cover (`APUS_NOFACTOR=1`) | 2.87 s | 1,217,242 | 676,296 |
| lazy CNP + cover (the port as it was) | 2.53 s | 785,663 | 480,479 |
| + probes carried by inlined lists | 2.53 s | 787,196 | 478,687 |

The counts reproduce section 6 exactly. Carrying probes changes nothing: on the grammar as written
the "probe" decisions are mostly the postfix chain's `@right(…)`, which the left-recursion loop
already handled (it moved those probes before), so the first-token analysis overstated what was
left. What remains after the cover (`APUS_SPLIT_DIAG=1`, splits per site) is LL(2)-shaped:
`primaryExpression` 16,525 (`::`, `(` labels, and the exclusion pin), the labelled-expression group
`expression | operatorReference` 12,529, `[ argumentLabel ":" ]` 7,942, `codeBlockItemBoundary`
5,953, `moduleSelector | memberName` 3,464 and three more at 1,507 each, the type chain about
1,700 each, `typeName`, `labeledStatement`, `statement`. Next: LL(2) prediction at the splits.

**LL(2) at the splits (`APUS_LL2=1`, 2026-12-11).** `Grammar.populateLL2` builds, per alternate of
a decision whose one-token sets overlap (as written, as factored, FORK branches), and per `[ ]`,
`{ }`, `< >` occurrence (going on after it), a table: for each first token t₁, the tokens that can
come next. The first token is reached through leading calls, whose continuations are known, so the
second token is taken in that context (LL(2) with the context of the alternate's own leading calls);
FOLLOW of the owner is used only where the decision's own alternate ends, and "anything" only where
that owner is a probe target or can end one. Gates, exclusions and predicates are left out, so an
alternate is ruled out only when no reading of it begins with the two tokens. At run time
(`secondTokenFilter`, `secondTokenChoice`) the filter is asked only when one token let more than one
choice through, and keeps everything when it would rule out all.

The first version read `followedByAnything` globally (`identifierToken` can end a probe target, so
every identifier was "followed by anything", also in `moduleSelector` before `::`) and cut 1%. With
the context of the leading calls:

| Engine | CPU | Descriptors | Clusters |
|---|---|---|---|
| plain | 2.90 s | 1,837,127 | 936,634 |
| plain + LL(2) at alternates | 2.58 s | 1,346,197 | 705,301 |
| lazy CNP, no cover | 2.86 s | 1,217,243 | 676,297 |
| lazy CNP, no cover + LL(2) (alternates, skip, exit) | 2.26 s | 627,746 | 349,536 |
| lazy CNP + cover | 2.56 s | 787,196 | 478,687 |
| lazy CNP + cover + LL(2) at alternates | 2.29 s | 530,970 | 322,315 |
| lazy CNP + cover + LL(2) (alternates, skip, exit) | **2.11 s** | **434,145** | **286,812** |

(One machine, median of 3, `SWIFT_DETERMINISTIC_HASHING=1`; skip and exit are only chosen between in
fast mode, so plain has no row for them.) LL(2) at alternates gives plain and lazy CNP about the
same 10–14%; the extra fast-mode choices (skip, exit) take lazy CNP + cover to −17% against itself
and −27% against plain. The full suite passes with LL(2) on (deterministic and a random hash seed)
and with it off (random seed).

*The `moduleSelector | memberName` sites* (3,464 + 1,507 + 1,001) were a gap: entering a bracket
competes with skipping it even when the bracket has one alternate, but sets were made only for
decisions with two or more overlapping alternates, so `moduleSelector?` always "fitted". With sets
for every skippable bracket's alternates they are gone, as is `[ argumentLabel ":" ]`:
**2.10 s, 416,202 descriptors, 271,879 clusters**; the suite passes (deterministic and random seed,
LL(2) on). What remains is of three kinds:

- *exclusions*: `statement → … | "return"`, `statement → … | declaration`, `expression → … | "if"`:
  the keyword also lexes as an identifier, and the sets leave exclusions out, so LL(2) cannot tell
  them apart (the alphabet refinement above);
- *more than two tokens*: `foo(x)` against `foo(a:)` (3,774), `conditionList`;
- *loops left on the registered path*: `KLN#3365` (2,622); skip and exit are chosen by LL(2) only
  in fast mode.

*Skip and exit on the GLL path.* The same choice made where the bracket's cluster is registered
(`enterOptional` beyond fast mode, a registered loop's pop: each caller's exit against another
round). Plain GLL + LL(2) goes from 2.58 s to **2.33 s** (1,346,197 → 1,156,597 descriptors);
lazy CNP + cover + LL(2) is unchanged at **2.10 s** (411,458 descriptors), its choices were already
made in fast mode; lazy CNP without the cover: 2.28 s, 612,368.

`KLN#3365` turned out not to be a registered loop but strong LL(2)'s own limit: it is the loop of
`labeledExpressionList = labeledExpression { "," labeledExpression }`, whose exit is followed by
`","? ")"` in a call, and at the decision's own end the sets took FOLLOW of length one with any
second token. Taking FOLLOW of length two through the owner's occurrences (`APUS_LL2_F2=1`) removes
the split and prunes more (82,831 alternates against 75,194), but makes lazy CNP slower: 453,004
descriptors, 2.19 s. Private paths now run further ahead (loop rounds in place: 2,905 against 16),
and the fast-mode gate blocks more calls of other paths (99,693 against 67,958), which then go
general. Better prediction can cost lazy CNP more than it saves while the gate is that coarse; the
option stays off until the gate is revisited (section 8, item 2). Plain GLL gains slightly with it
(1,137,263 descriptors). The suite passes with LL(2) on (deterministic and random seed) and with
`APUS_LL2_F2=1`.

*Table sizes* (Swift.apus, `APUS_TABLE_SIZES=1`): 350 symbols, so a full set is 6 words; 29,050
nodes, of which 12,687 are engine copies made by the cover. LL(1): 40,370 non-empty sets (FIRST,
FOLLOW, suppressed FIRST, exclusion), 748 KB of bit words. LL(2): 6,167 tables (459 "anything"),
38,788 first tokens with a second-token set, 6.3 first tokens per table and 56 second tokens per
first, 1.25 MB of bit words (F2: 117,133 first tokens, 3.8 MB). Load time: the cover 47 ms, the
LL(2) sets about 160 ms (F2 about 310 ms). Footprint after loading: 23 MB, 46 MB with LL(2), 64 MB
with F2, most of it likely the construction's memo rather than the tables; after the benchmark
parse it is lower with LL(2) (288 MB against 443 MB).

*Suite time* (2026-12-12): the full suite's testing phase takes about 58 s against 70 s on
2026-12-05; summed case time 353 s (LL(2) off) and 333 s (on) against 415 s. `NamePositionTests`
went from 101 s to 137 s summed, but alone it takes the same on `main` and on this branch (about
134 s summed, 15 s wall): the change predates the port.

*Not pursued:* alphabet refinement for exclusions. The pattern is not Swift's alone (contextual
keywords in C#, Kotlin, Python, JavaScript, TypeScript, SQL), but the splits it would remove on the
benchmark are each under 1,000.

## 10. The cover seen from a parser, not a recognizer (2026-12-12)

**The question.** The duplicates and dead wood found in section 9 (a `DONE` with 11 origins,
writing the same completion 11 times and 10 occurrence yields that no round uses) are side effects
of the cover. Did the cover take over too much from recognizers, which only need to accept or
reject, and too little from what a parser must deliver?

**Where the recognizer view shows.**

1. *Steps are carried back eagerly, not derivations.* The classic covers (Gray and Harrison; Nijholt)
   map a whole parse of the transformed grammar to a parse of the original. The engine maps every
   step at the moment it is made: a step on a shared node is written as a step of every written
   node it stands for, before the parse knows which alternate it is in. A recognizer never has to
   say; a parser has to, but only for the derivations that survive.
2. *Copies instead of sharing.* Inlining copies definitions into their callers, so one written step
   can be made along several engine paths (duplicates), every copy gets its own prediction and LL(2)
   sets, probes had to be moved, and `DONE` exists only to imitate the return of a call that
   inlining removed.
3. *Merged nodes predict with the union of their origins:* harmless to a recognizer, dead wood to a
   parser.
4. *The laws prove completeness, not economy.* `cover_every_parse_step` says the engine's steps,
   carried back, include every step of every parse tree of G. What a parser also wants, that the
   live steps carried back are no more than the steps of G's live derivations, was never stated, so
   nothing optimized for it.

**What a parser needs:** G's derivations, exactly, on G's slots (the Oracle, the AST builder and
error messages speak G); few dead steps (memory, the Oracle's sweep); annotations that stay where
they are written; speed, which prediction (LL(1), LL(2)) and lazy CNP now give on G directly.

**The cover, primitive by primitive** (`APUS_NOINLINE`, `APUS_NOABSTRACT`, `APUS_NOLOOP`, TEMP;
LL(2) on; frozen benchmark, median of 3; yields and duplicates of the main parse; peak RSS):

| Cover | CPU | Descriptors | Clusters | Engine nodes | Yields | Duplicate writes | Peak |
|---|---|---|---|---|---|---|---|
| none | 2.26 s | 612,342 | 339,323 | 0 | 1,110,666 | 89,675 (7.5%) | 286 MB |
| factoring only | 2.17 s | 523,781 | 329,826 | 1,967 | 1,112,652 | 80,838 (6.8%) | 283 MB |
| loop only | 2.11 s | 473,752 | 300,588 | 12,178 | 1,200,529 | 222,595 (15.6%) | 288 MB |
| factoring + loop | 2.07 s | 438,284 | 293,947 | 12,687 | 1,230,836 | 244,879 (16.6%) | 291 MB |
| **factoring + inlining** | **2.05 s** | 429,029 | 258,533 | 6,322 | 1,221,992 | 107,600 (8.1%) | **277 MB** |
| all three (the port) | 2.09 s | 411,458 | 271,879 | 19,268 | 1,232,447 | 281,239 (18.6%) | 289 MB |

Left recursion as a loop pays only on its own; next to factoring and inlining it adds nothing in time
(2.05 → 2.09 s), triples the engine nodes, takes most of the duplicates (108k → 281k, the 11-origin
`DONE` among them) and some memory. Inlining pays only together with factoring (2.17 → 2.05 s): it
is what lets alternates that begin with different nonterminals share their beginning. Factoring plus
inlining is the fastest and the leanest configuration; the suite passes with `APUS_NOLOOP=1`.

**What follows.**

- *Drop left recursion as a loop* (`leftRecursion`, `substituteLeft`, `leadsBack`, the `.goOn` and
  `.leftLoop` items, the loop in `path`, the probes moved for it). The 11-origin `DONE` disappears
  with it, so the fix of section 9 for it is not needed.
- *The remaining cover cost* is about 110k extra yields against no cover (1.22M against 1.11M) and
  some duplicates, from eager mapping and copies. Two ways, to be measured before choosing: carry
  back after the parse (the engine writes each step once on its own nodes; one pass maps only live
  steps, taking the origin of a shared step from the branch that went on: the Oracle's dead-wood
  sweep and the cover map in one), or replace inlining by cheaper calls in the engine (private calls
  as frames, not objects: the profile puts calls and clusters at 24% of the parser's own time), after
  which factoring alone may be enough.
- *Bend:* state the parser's law next to `cover_every_parse_step`: live steps carried back are the
  steps of G's live derivations.

**Decision (2026-12-12): the cover is removed from ApusApus.** End to end (the full suite: parse,
Oracle, AST) it bought about 10% (15% on large files), against a much larger engine (`FORK`, `DONE`,
`yieldOrigins`, `engineAlt`, probe relocation, about 450 lines) and no memory gain. tinyGLL, this
document and the Bend laws keep it. Without it: 2.25 s, 612,342 descriptors, 339,322 clusters,
1,110,666 yields, 89,675 duplicate writes, 280 MB peak; the suite passes (two hash seeds).

**Reuse instead of rerun.** 99.3% of the duplicate writes left (89,035) were in clusters registered
because the fast-mode gate blocked a call that another path had run privately: the call was parsed
again, in general mode. But a run that stayed private was deterministic (a split, a multi-match or a
blocked inner call would have registered it) and its prediction does not depend on the caller, so
its outcome holds for every caller: it ended at one position, or it died. `fastOwner` now maps a call
to its private run (which knows its path and where it ended), and a blocked call that finds a run
still private goes on at its end, writing only its own call-slot yield, or fails if it died. Loops
(several ends) and optional brackets still rerun.

Two smaller sources of duplicates followed the same rule. A completion's yield is written in `leave`,
once per new pop (two alternates ending alike completed it twice: genuine local ambiguity, 635
writes); a probe returns at once where a private run of its target already wrote its yields (5).

| Engine | CPU | Descriptors | Clusters | Yields | Duplicate writes |
|---|---|---|---|---|---|
| no cover | 2.25 s | 612,342 | 339,322 | 1,110,666 | 89,675 |
| + reuse instead of rerun | 2.15 s | 517,907 | 281,179 | 1,110,666 | 640 |
| + completion once per pop, probes over private runs | 2.15 s | 517,902 | 281,174 | 1,110,666 | **0** |

The yields are the same set throughout; the suite passes (two hash seeds). Open: reuse for optional
brackets and loops, then yields as append-only lists instead of sets (the Oracle keeps a set where it
needs membership), backed by a Bend law that every step is written once.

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

A split inside a production is represented by a `FORK`. The current path may take one viable branch immediately; the others become descriptors in the same cluster. The promotion happens before those additional paths exist, so the private-cluster invariant is never broken.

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
- **FORK:** find viable branches. If several fit, promote the open path before scheduling the extra branches. Continue one branch in place and enqueue the others.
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
