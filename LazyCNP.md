# Lazy CNP and the factored cover

A GLL parser that only sporadically uses the full machinery: deterministic stretches run like
plain recursive descent, and descriptors, clusters and return edges are made only where the
grammar really branches. It is built in `tinyGLL`; ApusApus follows only if it pays off (it is
an engine change there, agreed first).

**The name.** It is still CNP: every cluster, return edge, pop, descriptor and yield it makes is one plain CNP
makes too (`lazy_saves_work`, section 8), and at a split the open calls become exactly CNP's
clusters. What changes is *when* a cluster is made: only once something can share it. Until
then a call is a cluster with one return edge that nobody else can see. Hence *lazy* CNP.

| Part | Where in tinyGLL |
|---|---|
| FIRST / FOLLOW on the nodes of the factored copy (a fixpoint), `viable` | `Prediction.swift` |
| EBNF brackets `( ) [ ] { } < >` | `Parser.swift` (reader), `Factor.swift` (calls and FORKs), `Derivation.swift` (trees) |
| grammar, descriptors, yields, `resume` and the descriptor loop, shared by both engines | `Parser.swift` |
| plain CNP: `enter` / `leave`, Need on return edges | `CNP.swift` |
| lazy CNP: the same, plus unregistered clusters, split, watermark, frontier | `LazyCNP.swift` |
| the factored cover: the copy both engines run on, `origins`, FORK, DONE, hidden calls with ports, brackets | `Factor.swift` |

The two engines are two files with no switch between them, so `diff CNP.swift LazyCNP.swift`
shows exactly what lazy CNP adds. The app uses `LazyCNP`.

| Part | Where in Bend (section 8) |
|---|---|
| the step check: a GLL state as a view of its steps | `VIEW.bend`, law `steps_every_parse_step` |
| the lazy parser, no step check, no fallback (since 2026-12-05) | `LAZY.bend`, laws `lazy_complete`, `lazy_every_parse_step`, `lazy_finishes`, `lazy_parser_answers`; `LAZY_EX.bend` |
| the factored cover: covers, `inline`, `abstract` | `COVER.bend`, laws `covers_chain`, `cover_every_parse_step`, `lazy_cover_every_parse_step`, `inline_covers`, `abstract_covers` |

## The design as it stands (2026-11-23)

This section is the design for review: what the code does now, why it is correct, what it costs,
and what is still open. The numbered sections that follow are the history and the measurements
behind it; where they describe something since replaced (frames, recorded loop rounds, native
brackets in the engines), this section wins.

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
yields, derivations and the diagrams are those of the grammar as written.

### Notation

Used in this document, in Factor.swift and Prediction.swift, in the Bend EBNF files and in
tinyGLL's grammar diagram.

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
| `G12`, `^40` | (diagram) a bracket body, a hidden definition, by node number |
| ALT, END, FORK, DONE | node kinds, in capitals; `seq` and `alt` are the links, in lowercase |

The need is a property of the occurrence, not of G: the same body G is called as G¹ by the
rounds of a loop and as G⁰ by the first round of `< >` over nothing (section 4). Plain G is the
default and has no mark. The superscript counts characters only as zero against at least one:
G¹ reads one *or more*.

### The factored copy (the cover)

What the engines see, node by node:

| Node | Meaning |
|---|---|
| `T` | a terminal |
| `EPS` | reads nothing |
| `N` | a call, with the caller's need (`anything`, `something`, `nothing`); a hidden call may have ports |
| `FORK` | a choice inside an alternate, in the caller's cluster; its `alt` chain lists the branches |
| `DONE` | the end of an inlined nonterminal: writes the yields its call would have written on its return |
| `END` | the end of a definition; a port when it ends one nonterminal of a hidden call |

It is built per definition with the two primitives of a cover, and each leaves one marker:
*abstract* leaves a `FORK` where the abstracted rest begins, *inline* leaves a `DONE` where the
inlined nonterminal ends. Four steps:

- **left recursion as a loop** (section 10): a definition `X = β | X α` runs as its bases β
  followed by a FORK loop in X's own cluster, each round a DONE for the leading X and then α;
  only when every recursive alternative goes on with a terminal. Indirect left recursion is made
  direct first, by substituting the leading nonterminals that lead back to X. X is inlined in
  this form too.
  The classic removal of left recursion (Kurki-Suonio 1966; Aho et al. §4.3.3), kept as a cover;
- **inline** a nonterminal at the start of an alternate: its alternates, followed by `DONE`; only
  where that lets more alternates share their beginning, never one already being inlined, at most
  32 alternates;
- **abstract** the beginnings alternates share, as a trie, with a `FORK` where they part. Items
  are shared by key: a terminal by name, a call by definition, a bracket by kind and body as
  written, all DONEs together;
- **hidden calls**: a `FORK` whose branches begin with different nonterminals that begin alike
  becomes a call of a hidden definition H (their alternates, inlined and abstracted, each ending at
  the port of its nonterminal). One H per set of nonterminals, an ordinary shared cluster.

Brackets are not engine concepts; they become calls of their body G and FORKs in the caller's
cluster:

| Written | Factored |
|---|---|
| `( X )` | call G |
| `[ X ]` | FORK(call G¹ \| skip) |
| `{ X }` | FORK(call G¹ → LOOP \| skip), LOOP: FORK(call G¹ → LOOP \| on) |
| `< X >` | FORK(call G⁰ \| call G¹ → LOOP) |

(For G¹ and G⁰ see Notation above.) Every factored node has `origins`: the nodes as
written it stands for. One node may stand for several where alternates merged; then it writes
its yield on each. (`DONE` was called `EXIT` until 2026-11-23, and inline and abstract were
called unfold and merge in Factor.swift.)

In grammar terms: *inline* replaces `X = Y γ` by `X = β γ` for each alternate β of Y, and
*abstract* replaces `X = α β | α γ` by `X = α N`, `N = β | γ`. Both are textbook transformations:
inline is the substitution of a leading nonterminal (Nijholt, *Context-Free Grammars: Covers,
Normal Forms, and Parsing*, §5.2.1), abstract is left factoring (Aho, Lam, Sethi, Ullman,
*Compilers*, §4.3.4); what this project adds is running them as a cover whose yields land on the
grammar as written during the parse (section 7). An in-cluster FORK is a hidden nonterminal in tail
position, and LOOP is its tail recursion. Bend proves both primitives covers, and covers compose
(`COVER.bend`, laws `inline_covers`, `abstract_covers`, `covers_chain`). So a parser that finds
every step of F finds, carried back, every step of G. FORK, DONE and ports are not in the Bend
model: they are how the engines run those hidden nonterminals without a cluster, while keeping
yields exact.

**Why only leading nonterminals are inlined.** A yield needs its alternate's left extent, and the
registers hold only `cU`, where the current cluster started. An inlined nonterminal at the start
of an alternate starts at `cU`; further in, no register knows its start. Where that is needed, a
hidden call gives it a fresh start.

### Prediction

`viable(node, at:)` is FIRST of the rest from that node, or `ε` in it and FOLLOW: one character
of lookahead. It is computed as a fixpoint over the factored definitions reachable from the start symbol and
their nodes (a loop is a cycle), and no
sets are computed at parse time. A caller that needs something asks FIRST alone. FOLLOW is
global, so a step may pass that dies later, but no step that could succeed is stopped.

### The data

| Thing | Fields |
|---|---|
| `ParseCluster` | the call (X, k): `definition`, `start`, `returns`, `pops`, `seededEmptyAlternatives`, `state` |
| `ClusterState` | `unregistered` (being built), `privatePath(edge)` (one path owns it, with its one return edge), `registered` (in `crf`, shareable) |
| `ClusterKey` | (`definition`, `start`): the `crf` key |
| `ReturnEdge` | `slot` (the call node), `caller` (a cluster), `need` |
| `Pop` | `end`, `port` |
| `Descriptor` | (`L`, `cluster`, `i`) |
| registers | `cL` slot, `cC` cluster, `cI` position; `cU = cC.start` |

A cluster is an object, and descriptors and edges hold it. So a return reaches its edges without
a dictionary lookup, and the `crf` dictionary serves only sharing: `register` enters a cluster
there.

### One loop, two engines

`Parser.swift` runs the descriptor loop and `resume` for both engines. Per node kind:

| Node | Step |
|---|---|
| `T` | match: yield, advance; else the path ends |
| `EPS` | yield, on |
| `N` | `viable`, then `enter`; on in place only if `enter` says so |
| `FORK` | go on in place with the first branch that fits; every other fitting branch is a descriptor in the same cluster (`willSplit` first). With a split, the current path claims its own branch in `unique`, so no other path repeats it |
| `DONE` | the completion and occurrence yields of the inlined call, from `cU` |
| `END` | the completion yield, then `leave(port)`; on in place only if `leave` says so |

`resume(edge, start, end, port)` is the one place a return is handled. Does the need allow it
(`Need.accepts(start:end:)`: `something` refuses an empty span, `nothing` a non-empty one)? Then write the
occurrence's yield on the port's origins, and add a descriptor after the call at the port's
branch. Every result reaches a waiter through `resume`, whether the waiter came before the pop
(through `leave`) or after it (through `enter`), so arrival order does not matter.

An engine is `enter`, `leave`, and two hooks, `startPath` (a descriptor starts) and `willSplit`
(a FORK splits). `CNP.swift` is 54 lines, `LazyCNP.swift` 175. Their diff is exactly lazy CNP.

**CNP.** `enter` finds or makes the cluster (X, j), adds the edge (once), hands it the pops found
so far, and seeds the alternates `viable` admits for the caller's need. A later caller that
accepts nothing seeds the alternates that read nothing, once (`seededEmptyAlternatives`). `leave` records the pop
(once) and resumes every edge.

**Lazy CNP.** The same, plus one case in each:

- `enter` goes **fast** when all of these hold:
  - the position is beyond the `priorFrontier`;
  - there is no registered cluster (X, j): the lookup is skipped beyond the `watermark`, where
    none can exist (a shortcut only, not part of the bound; worth 4.4% overall, re-measured
    2026-11-23);
  - (X, j) is not already open on the current path (`recursiveWithoutConsuming`: left recursion
    needs GLL);
  - exactly one alternate fits.

  Then it makes a **private** cluster, `state = .privatePath(edge)` with its one return edge, and
  runs that alternate in place: no dictionary entry, no descriptor.
- `leave` from a private cluster returns straight to its edge's caller: the same need test and
  yield as `resume`, in place.
- `willSplit`, and any `enter` that cannot go fast, **registers the open path**: every
  private cluster from the current one up its chain of edges. They become exactly the clusters
  CNP would have, at the moment a second path could need them.
- `startPath` sets `priorFrontier = frontier`: the highest position at which any call ran fast,
  as earlier paths left it.
- **The empty stamp** (2026-12-04). When a fast call of X returns having read nothing, `leave`
  stamps X with the position and the port (`emptyAt`, `emptyPort`: two integers per definition).
  A later fast `enter` of X at that position, for a caller whose need accepts empty, returns as
  the first call did, without running X again. No set and no reset: a stamp at or below the
  prior frontier is never read, since no path goes fast there, so every stamp read is the current
  path's, and on one path the same call reading nothing has the same outcome.

### The generated LazyCNP parser

`GenerateLazy.swift` (menu Parse ▸ Generate LazyCNP Parser…) writes a standalone Swift parser
for one grammar. The factoring and prediction happen in the generator: the generated file has
no grammar graph, only one `switch` case per node of the factored copy, with FIRST, FOLLOW and
the origins baked in as tables. The engine is LazyCNP.swift's, line for line (`enter`, `leave`,
`registerPath`, `recursiveWithoutConsuming`, `priorFrontier`), so the generated parser works on
EBNF grammars too. The CNP generator (`Generate.swift`) reads the grammar as written and takes
BNF only. A generated parser parses its operand, or with `--time` times its operands, or with
`--yields` prints acceptance and every yield for each input line on stdin, which is what
check-generated.sh compares. On the small language (BNF, `bench-generated.sh`, 10,000
characters) generated LazyCNP takes about 22 ms, interpreted LazyCNP 38 ms, generated CNP 60 ms.

### Why lazy CNP is correct

**The invariant: a private (unregistered) cluster is used by the current path alone.** Nothing else can
refer to it, so it completes at most once, and its completions need no pops. A split registers
the whole open path before a second path exists. A registered cluster that was fast is still
open, so its empty pop set is right. Registering only the innermost call breaks the invariant:
tried, and caught by the five-seed check (section 6).

**Every step is a CNP step.** Every cluster, edge, pop, descriptor and yield lazy CNP makes is one
CNP makes too. This is proven in Bend for the Bend lazy parser (`lazy_saves_work`), and checked
in tinyGLL yield for yield.

### The bound: at most about twice CNP's work

**Why a bound is needed.** Lazy CNP saves work by not registering a call that only one path
uses; the flip side is that nobody else can share it. If another path later wants the same call
at the same position, it cannot find it, and parses it again in fast mode. Grammar B makes that
blow up: `S = a S | Z . Z = W E . W = a W | ε . E = c { d } .` on aⁿ c dⁿ. n different paths
each reach `E` at the same position; without a bound each runs `E` (n characters) fast again.
CNP runs `E` once and shares it: linear. Lazy CNP without a bound: quadratic (n = 800: 833 ms
against CNP's 7.8 ms, 107 times slower).

**The fix: the frontier.** `frontier` is the highest position at which any call ran fast. A path
takes `priorFrontier = frontier` when it starts, and may go fast only beyond it. Once any path
has run (X, j) fast, every later path has its prior frontier at or beyond j, so (X, j) never
runs fast on two paths.

**The argument.** Split lazy CNP's work in two:

1. **Fast work.** Each (X, j) runs fast at most once, and each fast step is a step CNP also takes
   for that call (the same yields, the same characters read). So fast work ≤ CNP's work, and
   O(n) for a fixed grammar.
2. **General work.** Everything on registered clusters (descriptors, edges, pops, yields) is a
   CNP step, and `crf` and `unique` make it happen at most once. So general work ≤ CNP's work.
   This includes rerunning a call that another path ran fast first: that happens once, after
   which the call is registered and shared.

Together: lazy CNP ≤ fast + general ≤ CNP + CNP, about 2 × CNP, plus O(n) for the overhead per
call. Never asymptotically worse. Measured on B now: 5,602 descriptors against CNP's 6,403, and
6.6 ms against 6.2 ms: about 6% slower, on the case built to hurt it. Twice is a worst case, not
the norm.

**How solid it is.**
- The general half is partly proven in Bend: `lazy_saves_work` shows that every fact of the Bend
  lazy parser's state (cluster, edge, pop, descriptor) is one plain GLL makes too. That parser
  is not tinyGLL's engine.
- The counting (fast work, at most once per (X, j), at most one general rerun) is not proven
  anywhere. It is open item 1 below.
- Within one path the frontier does not help: calls that read nothing come back to the same
  position and call again. Until 2026-12-04 that was claimed "a constant factor"; it is one for
  a fixed grammar, but exponential in the grammar. `S = A1 A1 . A1 = A2 A2 . … Ak = ε` ran
  2^(k+1) − 2 fast calls (k = 16: 131,070, 129 ms) where CNP makes 3k + 1 descriptors; Bend's
  lazy parser ran out of fuel on it for k = 3 and fell back. **The empty stamp** fixes it: on one
  path a call comes back to a position only after reading nothing, and then it is stamped, so
  each (X, j) runs fast at most once on a path as well as across paths. Now k fast calls. Cost:
  none measurable (bench.sh and bench-generated.sh, old against new, identical counts, times
  within noise); check.sh and check-generated.sh identical. The idea is packrat memoisation
  (Ford, ICFP 2002), cut down to empty spans at the current position.

**The price.** To protect the worst case, the frontier sometimes sends a second path through a
stretch an earlier path ran fast into general mode, where it could have stayed fast: most of
the small language P's 377 descriptors, and B's 6%.

### How it is checked

- `tools/tinygll/check.sh`: 185 grammars (the ApusApus test grammars translated, plus the hand-made
  ones) on 29,133 inputs.
  - Lazy CNP equals CNP in every yield, in five processes (five hash seeds: descriptor order
    changes).
  - CNP equals a frozen general-mode reference in acceptance and in a digest of the derivation
    trees.
  - All meet ApusApus's pass/fail expectations.
- `tools/tinygll/bench.sh`: fixed long inputs, both engines, compared against the saved baselines.
- `tools/tinygll/check-generated.sh`: the generated LazyCNP parser (below) for every grammar of the
  same corpus that has a start symbol (173), compiled and run on the same 29,133 inputs: acceptance
  and every yield equal the interpreted LazyCNP's. A deliberately broken generator fails it.
- `tinyGLLTests`: the same comparison on long programs of the small language, once in BNF with
  `+` and `*` left-recursive and once in EBNF.
- `tools/tinygll/bench-generated.sh`: the small language (BNF) as generated CNP, generated
  LazyCNP and interpreted LazyCNP, all optimised.
- Bend: the step check (`steps_every_parse_step`); the lazy parser misses no step and always
  answers (`lazy_every_parse_step`; `lazy_answers` was proven through a fallback and removed on 2026-12-04); covers (above), also for the lazy parser
  run on F (`lazy_cover_every_parse_step`).

### What it costs and gains (median of five, `baseline-2026-11-23-forks-*.tsv`)

| Case | Length | CNP descriptors → lazy | CNP ms → lazy |
|---|---|---|---|
| L1 expressions (LL(1)) | 9,999 | 40,001 → 1 | 40.1 → 22.0 |
| L3 `{ a }` | 10,000 | 20,001 → 1 | 20.3 → 11.7 |
| M2 labels against expressions | 10,000 | 15,001 → 1 | 17.0 → 10.6 |
| M4 two readings survive | 10,000 | 12,501 → 1 | 17.7 → 11.9 |
| L7 `S S S` (ambiguous) | 30 | 2,178 → 2,178 | 3.8 → 3.8 |
| B the bound | 1,601 | 6,403 → 5,602 | 6.2 → 6.6 |
| P small language | 10,009 | 23,803 → 377 | 30.4 → 20.3 |

Where the input is deterministic, possibly after factoring, lazy CNP needs one descriptor and is
1.4 to 1.8 times faster. Where it is truly ambiguous, it is CNP. On the small language it needs
under 2% of CNP's descriptors and is a third faster.

The costs:
- **Loops** pay one FORK step per round (10–14% against native loops).
- **The frontier** sends a second path through a stretch an earlier path ran fast into general
  mode. That is most of P's 377 descriptors, and B's 6% loss.
- **Origins** cost L1 about 4%.

### Open, for the review

1. **The bound in Bend.** Lazy CNP ≤ about 2 × CNP + O(n) is argued, not proven.
2. **The lazy parser's steps are always closed** (Bend section 8, item 4), so that no fallback is
   ever needed. Deferred.
3. ~~**Need-aware seeding** (`seededEmptyAlternatives`): keep it, or drop it to match Bend until Bend gets item 6b.~~
   Decided 2026-12-03: keep it. Measured by seeding every call as if its caller accepted nothing
   (Bend's rule; the flag then never fires). Correctness is unchanged (check.sh identical on
   34,004 inputs), but `{ a | ε } b`, the loop whose body can read nothing, loses its fast path:

   | L4, 10,001 characters | Descriptors | ms |
   |---|---|---|
   | lazy CNP, need-aware | 1 | 11.6 |
   | lazy CNP, not | 30,001 | 30.3 |
   | CNP, need-aware | 20,001 | 19.8 |
   | CNP, not | 30,001 | 29.3 |

   Every other benchmark case is unchanged; over the check corpus lazy CNP makes 2.5% more
   descriptors without it (35,805 → 36,714), CNP 0.3%. A round that must read something no
   longer starts the body's empty alternative, so the loop stays LL(1). What remains open is
   Bend's side: item 6b (section 8), so that the twin seeds as tinyGLL does.
4. **Dead wood differs** from the grammar as written: a merged node predicts with the union of
   its origins' sets. Derivations are identical; `check.sh` compares yields engine against engine
   and derivations against the reference. Exact dead wood would need a test per origin.
5. **Porting to ApusApus**, after the review and agreed first:
   - multi-character tokens;
   - the four annotation rules (section 9, item 9): merge only equal slots, never inline an
     observed nonterminal, factor after flavor specialization, actions are merge barriers;
   - counters and messages will describe the factored grammar.

## 1. Why

Measured on Swift.apus (Oracle.swift: 4,583 tokens, 125,468 descriptors, about 27 per token):

- 79% of decisions let through at most one alternative: the parse is already deterministic
  there, but GLL still pays for a cluster, a return edge and descriptors at every call.
- The other 21% make all the waste, 98% of it dying within one token. About 76% of the dead
  alternatives come from left recursion in the postfix-expression family, about 15% from
  alternatives with different first symbols but the same first token, at most 4% from
  alternatives with an identical first symbol (what FGLL-style factoring would fix).

So: run the deterministic 79% cheaply (this document), and remove the busiest non-LL(1) sites
by grammar transformations (left recursion to loops, inlining plus factoring), a separate track.

## 2. The picture

GLL is a recursive-descent parser that may try every alternative. Two things differ from plain
recursive descent:

- a call can return more than once (`A = a | a a` at 3 may end at 4 and at 5);
- the same call can be asked for from many places, and is done once and shared.

What is shared is the **cluster (A, j)**: a notebook for "A, starting at j", with

- **returns**: who waits for the answer. A *return edge* says "I called A from this place in my
  alternative, and my own work started at u", and what the caller needs (section 4).
- **pops**: where A, started at j, has ended so far.

A descriptor `(L, k, i)` is one piece of pending work: continue at slot `L`, inside a cluster that
started at `k`, at input position `i`.

## 3. enter, leave, resume

**enter: "I want A at position j".** Write yourself down as a waiter in the notebook (A, j). If
the notebook is new, start A: a descriptor for every alternate that is viable (section 5). If it
existed, A at j is already running or done: the endings it has found so far are yours too,
handed over through `resume`.

**leave: "A, started at k, has just ended at i".** Write `i` in the pops of (A, k); if it was
already there, stop (everyone was told). Otherwise tell every waiter, through `resume`.

**resume: "one waiter, one ending".** The single place where "a call came back" is handled:

1. Does this waiter accept this ending? (A caller that needs something refuses an empty one.)
2. Record the yield: this occurrence of A, called at `start`, read up to `end`.
3. Continue the waiter's alternative after A, from `end`, if that is viable.
4. For a loop: perhaps go round again: call the body at `end` with the same waiter.

Results reach a waiter by two routes: through `leave` (the waiter was there first) and through
`enter` (the waiter came after A had already ended). Both call `resume`, so the outcome does not
depend on who came first, which is what makes GLL correct.

Example, `S = A A . A = a | ε .` on `a`: the first `A` enters (A, 0) and seeds it; the ε
alternate ends at 0, so the second `A` enters (A, 0), an existing notebook with pop 0, and is
resumed at once; the `a` alternate ends at 1 and resumes both waiters. A at 0 was parsed once.

### Fast mode

*(As first built, with frames. Now a fast call is an unregistered cluster and a split registers
the open path: see "The design as it stands".)*

| | general | fast (deterministic stretch) |
|---|---|---|
| **enter** | find or create the notebook, add the waiter, seed descriptors | exactly one alternative fits: push a **frame** on an ordinary call stack and run that alternative in place; no notebook, no descriptor |
| **leave** | write the pop, tell all waiters | the only waiter is the top frame: pop it and resume it |
| **resume** | as above | **the same** (`ways(after:)` is shared) |

How a call is made and remembered differs; what happens when it returns does not. So both modes
record the same yields, and the lazy parser can be checked against plain GLL yield for yield.

**When a call may go fast.** Exactly one alternate is viable, there is no cluster for the call,
and the same call is not already open at this position (left recursion needs GLL). "No cluster"
is a lookup, but only at or below the **watermark**, the highest position at which any cluster
was made: beyond it none can exist.

**A split.** When two options are viable (two alternates; or, after a loop round, both "stop"
and "round again"), every open call of the current path is registered: entered in the crf
dictionary, so the calls the split makes, and later callers, find and share them. Descriptors
run in fast mode again until their next split. (Until 2026-11-22 fast calls were frames on a
separate stack, copied into clusters at a split: section 6.)

**Why other paths do not matter.** The invariant: *an unregistered call is used by the current
path alone*; nothing else refers to it. So it completes at most once, and its completions need
no record (pops). A split registers the whole open path before a second path can exist; then a
call that is registered is still open, so its empty pop set is right. Registering only the
innermost call breaks this (section 6: missed returns). A path that calls the same nonterminal at
the same position as an earlier path makes its own call, and repeats that work in fast mode:
section 6, the bound.
So each path uses its own LL(1) stretches, also in the middle of ambiguous regions.

**The cost: repeated fast work.** A call one path completed in fast mode leaves no cluster, so a
different path wanting the same call at the same position parses it again: the same yields, the
work twice. The repeat is bounded: it is a deterministic parse (one result, cost its length), and
a call that split inside became a cluster and is joined, not repeated. Paths that merge (two
readings returning to one cluster) lose their duplicate there, so what follows the merge is
parsed once. It costs only where two genuinely different readings parse the same construct at
the same position (section 6). A memo of fast calls would remove it, but a lookup keyed by
(call, position) is exactly the cluster lookup fast mode exists to skip.

**Return edges keep their duplicate check.** Afroozeh and Izmaylova's simplification (no check:
a call happens only while a descriptor is processed, which fixes the edge, and no descriptor is
processed twice) holds on the BNF core (`Bend/GLL.bend`) but not here, for two reasons: the next
round of a loop is a tail call with the loop's own edge, so two rounds ending at the same
position offer the same edge; and steps taken inline (a skip of `[ ]` or `{ }`, anything in fast
mode) are not descriptors, so `unique` does not catch them. Measured on the 20 test grammars:
674 edges offered twice, all from loop rounds, the same number in general and fast mode; in
general mode, `S = [ a ] [ a ] B . B = b .` on `ab` adds one more from an inline skip.

**Rejected: Elkhound's rule.** Elkhound runs plain LR only while the GLR stack has a single top.
The GLL version, "go fast only when the worklist is empty", was built and measured: it fails,
because the worklist is depth first. After a split one branch runs while its sibling waits, so
everything after the first split ran slow: `S = A T`, `A = a | a`, then 300 × `b`, gave 307
descriptors, the same as plain GLL. Fast mode per path (above) gives 4. GLR escapes the problem
by processing all stacks in step, token by token; processing descriptors in position order would
do the same, but needs a priority queue and still goes slow through every ambiguous stretch.

**A loop that started in general mode** *(history: since 2026-11-23 a loop is a FORK cycle in
its caller's cluster, and `nextRounds`/`startRounds` are gone)*. The next round of `{ }` or `< >` is a tail call with
the loop's own edge, started by `resume`, which runs inside a loop over all waiters and cannot
take over the registers. So `resume` only records the round (`nextRounds`); when every waiter
has been told, `startRounds` starts them, all but the last by descriptor, the last in place if
it can go fast, since the current path would end there anyway. Bend has no such problem: its
loops are recursive nonterminals, and a resumed descriptor is run in place like any other. (The
first version forgot that a recorded round starts where its call ended, not at `cI`; the
reference check below caught it at once.)

## 4. Need

**The rule.** Brackets must give "reading nothing" exactly one tree. `[ ε ]` over nothing could
otherwise be a skip or a pick of ε, and `{ a | ε }` could take any number of empty rounds. The
rule (FormalGrammar.md §5): a pick of `[ ]` must read something (the skip is how it reads
nothing), every round of `{ }` and `< >` must read something, and only `< ε >` over nothing has
one empty round.

**On the return edge.** The need belongs to the call, not to what is called: the body of `< A >`
is called by its first round (may be empty) and by later rounds (must read something), the same
body, possibly at the same position.

| Where the need is kept | Effect |
|---|---|
| in the body (one notebook per need) | the same work done twice |
| nowhere (filtered when building trees) | empty rounds parsed for nothing; dead wood in the yields |
| **on the return edge** | one shared notebook; each waiter applies its own need in `resume` |

Measured: keeping the need on the edge rather than nowhere takes `{ A B } c` (nullable A and B)
on `c` from 7 descriptors to 1, and `{ a | ε } b` on `aaab` from 12 to 7; where no bracket body
can read nothing it costs nothing. Two values suffice, `anything` and `something`; Bend's "must
read nothing" is not needed, because a round that read nothing gets no next round.

**What it does in the code.**

1. `resume`: a `something` waiter ignores an ending equal to its start.
2. Seeding: a notebook started only by `something` callers seeds only the alternates whose FIRST
   holds the next character; an alternate that cannot begin with it could only read nothing.
3. `seededEmptyAlternatives`: when an `anything` caller arrives later, the notebook also seeds the alternates
   that read nothing, once. What a notebook starts is the union of what its callers asked for,
   so arrival order does not matter.

**In lazy CNP.** A frame carries its need like an edge does, and keeps it when a split turns
it into an edge. Need also makes more choices deterministic: in `{ a | ε } b` a round must read
something, so only `a` is a candidate and the parse stays fast, where without the rule every
round would be a split between `a` and ε.

Where a bracket body consists of nullable nonterminals (`{ A B }`), bookkeeping cannot remove all
the work; the grammar has to change (ε-removal). That belongs to the transformation track.

## 5. Prediction

At a slot X = α·β the parse can go on with next character t only if t ∈ FIRST(β), or β can
read nothing and t ∈ FOLLOW(X). `viable(slot, at:, acceptsNothing:)` asks this before every step
that may fail: choosing an alternate, entering, skipping a bracket, going on after a return.
FOLLOW is global, so a step may pass that dies later, but no step that would succeed is
stopped: leaving out a step that fails removes only dead wood. A caller that needs something
asks FIRST alone.

The sets are kept on the grammar nodes, as in ApusApus (`first`, `follow`, `viable`):

- a slot's `first` is FIRST of the rest of its alternate, with `ε` in it when that rest can read
  nothing; a slot's `follow` is what can come right after it, and at END the FOLLOW of the
  definition the alternate belongs to (END links back to it). Both are built right to left;
- a definition's `first` is the union of its alternates' first slots, its `follow` collects what
  can come after each of its occurrences, plus its own FIRST for loops.

So a definition's FOLLOW flows back through its alternates by itself, and `viable` reads it at the
slot: FIRST of the slot, or `ε` in it and the slot's `follow`.

`computeFirstAndFollow` applies these rules until nothing changes; at parse time there are no
scans. The sets are `Set<Character>` and `viable` combines FIRST and FOLLOW when asked, like
ApusApus, rather than a precomputed bit mask: readable, and extensible towards ApusApus's
multi-character terminals.

In lazy CNP the same test decides the mode: a choice where exactly one option is viable is
deterministic.

## 6. Results in tinyGLL

**Correctness.** On every input up to length 7 (5 for larger alphabets) over 20 grammars (EBNF
brackets, nullable bodies, ambiguous, left-recursive and nullable-cyclic BNF grammars, and
mostly-LL(1) grammars with local ambiguity), tinyGLL agrees with its own general mode in
acceptance, derivations and **every yield** (20,537 inputs), with 52,895 descriptors against
100,397. General mode in turn agrees with the original BNF-only tinyGLL, run on exact BNF
translations, in acceptance and number of derivations.

**Long valid inputs.** The grammars:

- L1, BNF expressions (LL(1)): `S = T R . R = p T R | ε . T = F U . U = m F U | ε . F = o S c | i .`
- L2: `S = E { p E } . E = i | o S c .`
- L3: `S = { a } .`
- L4: `S = { a | ε } b .`
- L5: `S = { [ a ] b } .`
- L6, ambiguous: `S = { a | a a } .`
- L7, ambiguous: `S = b | S S | S S S .`

| Grammar | Length | Descriptors general → lazy | Clusters general → lazy |
|---|---|---|---|
| L1 | 201 | 845 → **1** | 423 → **1** |
| L2 | 201 | 344 → **1** | 202 → **1** |
| L3 | 300 | 302 → **1** | 301 → **1** |
| L4 | 301 | 302 → **1** | 301 → **1** |
| L5 | 300 | 402 → **1** | 301 → **1** |
| L6 | 40 | 82 → 82 | 41 → 41 |
| L7 | 20 | 972 → 972 | 20 → 20 |

The one descriptor and cluster left are the start symbol's. Where the grammar really branches
(L6, L7), nothing changes, as it should.

**Mostly LL(1) with local ambiguity**, the profile of Swift. The grammars:

- M1, one early split: `S = A T . A = a | a . T = { b } .`
- M2, statements, labeled or expression, both starting with `i`: `S = { T } . T = L | X . L = i k X . X = i Y s . Y = { p i } .`
- M3, two readings sharing one expression `E`: `S = { T } . T = P | Q . P = E x . Q = E y . E = i { p i } .`
- M4, two readings that both survive to the end of each statement: `S = { T } . T = A | B . A = i { p i } s . B = i { p i } s .`

Characters read count repeated work:

| Grammar | Length | Descriptors general → lazy | Characters read general → lazy |
|---|---|---|---|
| M1 | 301 | 307 → **4** | 302 → 302 |
| M2 | 240 | 398 → **121** | 270 → 270 |
| M3 | 240 | 392 → **121** | 240 → **450** |
| M4 | 240 | 482 → **121** | 480 → 480 |

M3 shows the repeated fast work of section 3: `E` is parsed by both readings instead of shared.

**The ApusApus test grammars.** `tools/tinygll/check.sh` translates the test grammars of
`CoreGrammarTests`, `LL1DetectionTests` and `OracleDisambiguationTests` to tinyGLL
(`translate.py`: single-character terminals; cases with annotations, regexes or multi-character
terminals are skipped), adds the hand-made grammars above, and parses each on its pass and fail
inputs plus every input up to length 4 to 7 with `LazyCNP`, with `CNP`, and with a frozen
general-mode reference (`tools/tinygll/reference`, CNP as of 2026-11-21, older prediction code).
On 185 grammars and 29,133 inputs all three agree in
acceptance, derivations and every yield, and both meet ApusApus's pass/fail expectations;
descriptors 36,311 against 75,456, clusters 34,156 against 60,068. The repeated fast work of
section 3 is about 3% (characters read). Starting the last recorded loop round in place saves
2.4% of the descriptors here: rounds are a small part of the work in these grammars. The
corpus found an old tinyGLL bug: a nonterminal defined twice kept only its last production
(`S = a | b . S = c .`); it now gets the alternates of both, as in ApusApus.

**Baseline for the redesign (2026-11-22).** `tools/tinygll/bench.sh` parses fixed long inputs:
the grammars above at 100, 1,000 and 10,000 characters, the ambiguous ones at sizes they bear,
and a small programming language (statements, blocks, `if`/`else` with the dangling else,
`while`, labels against expression statements, calls against variables, expressions with
precedence) on programs generated with a fixed seed. Per case: descriptors, clusters, return
edges, yields and the median of five parse times (release build). `ENGINE=cnp` and
`ENGINE=lazy` are saved as `tools/tinygll/baseline-2026-11-22-cnp.tsv` and `-lazy.tsv`; both
have the same yields on every case. The two engines share everything but fast mode (same
reader, same per-node FIRST/FOLLOW, same `viable`), so the difference is lazy CNP's alone.
A selection (times stable within about 3% over three runs):

| Case | Length | Descriptors CNP → lazy | Clusters | ms |
|---|---|---|---|---|
| L1 expressions (LL(1)) | 9,999 | 40,001 → 1 | 20,001 → 1 | 38.3 → 21.2 |
| L3 a loop | 10,000 | 10,002 → 1 | 10,001 → 1 | 15.2 → 9.2 |
| M2 labels against expressions | 10,000 | 16,502 → 3,752 | 10,001 → 2,501 | 17.2 → 13.0 |
| M3 two readings share E | 10,000 | 16,252 → 3,752 | 10,001 → 2,501 | 17.5 → 18.6 |
| M4 two readings survive | 10,000 | 20,002 → 3,752 | 12,501 → 2,501 | 24.7 → 18.0 |
| L7 S S S (ambiguous) | 30 | 2,207 → 2,207 | 30 → 30 | 5.0 → 5.0 |
| P small language | 10,009 | 27,459 → 13,825 | 13,166 → 9,906 | 30.8 → 28.2 |

On the deterministic grammars lazy CNP is 1.4 to 1.8 times faster. Where readings share work
(M3) it is slightly slower: the repeated fast work costs more than the clusters it saves. On the
small language, the realistic case, it halves the descriptors but saves only about 8% of the
time. The earlier comparison against the frozen reference (`baseline-2026-11-22-live.tsv`,
`-reference.tsv`: 34.8 → 23.1 ms there) mixed in the faster per-node prediction, which both
engines now have.

**Reusing the prediction at a split (2026-11-22).** A call that cannot go fast used to predict
its alternates twice: once to find it has more than one, and again to seed them. It now seeds
the list it already has. Over three runs: P 28.2 → 26.7 ms (CNP 30.8), M3 18.6 → 17.4 ms
(CNP 17.5), M4 18.0 → 17.5 ms; the deterministic cases are unchanged. Counts and yields are
unchanged. The baseline files keep the numbers from before this change.

**Clusters as objects (2026-11-22; section 9, order step 1).** A cluster is now the call node
itself (`ParseCluster` knows X and k); a descriptor and a return edge hold the cluster object, so
a return reaches its return edges without the crf dictionary, in both engines. In lazy CNP the
frame stack is gone: a fast call is a cluster that is not registered, with its one return edge
in `only`; a split registers the open path (`registerPath`).

*Withdrawn: registering only the innermost call.* The numbers below for lazy CNP (P 24.0 ms) were
measured with a shortcut that registered only the innermost open call at a split. It passed the
corpus, the benchmark and three stress grammars once, but it is wrong: a call left unregistered
gets descriptors through the returns of a registered callee, completes on several paths without
recording pops, and when a later split registers it, callers that join it miss those returns.
Found after 2B, on `S = { { x } } .` with "xxxxx", in 11 of 40 runs: the result depended on the
order of descriptors, which changes with Swift's per-process hash seed. Derivations still came
out right, because the tree builder finds an occurrence's ends by pivot alone and another yield
covered the missing one. Since then `check.sh` runs lazy CNP five times (five hash seeds) and
requires every yield to equal CNP's each time. With the whole open path registered, P is 27.1 ms
before 2B. Measured with the shortcut, saved as `clusters-as-objects-2026-11-22-{cnp,lazy}.tsv`:

| Case | CNP ms | Lazy ms before → now | Lazy descriptors | Lazy clusters |
|---|---|---|---|---|
| L1 expressions (LL(1)) | 38.3 → 40.0 | 21.2 → 23.1 | 1 | 1 |
| L3 a loop | 15.2 → 15.1 | 9.2 → 9.8 | 1 | 1 |
| M2 labels against expressions | 17.2 → 17.4 | 13.0 → 13.0 | 3,752 | 2,501 |
| M3 two readings share E | 17.5 → 17.9 | 17.4 → 18.7 | 3,752 | 2,501 |
| P small language | 30.8 → 31.1 | 26.7 → 24.0 | 13,825 → 9,741 | 9,906 → 5,093 |

On P lazy CNP is now about 23% faster than CNP, with half its clusters. Deterministic stretches
pay 0.5 to 2 ms for one object per call. CNP gains nothing: the lookup it saves at a return is
eaten by reference counting on the objects.

**2B: brackets as plain nonterminals (2026-11-22; section 9, order step 2).** The reader adds the
definitions of `Bend/EBNF.bend` towards LL(1) (`[ ]` H = ε | G¹, `{ }` H = ε | G¹ H, `< >`
H = G⁰ | G¹ K, K = ε | G¹ K; needs on occurrences, with `Need.nothing` for G⁰); the engines know
calls, terminals and ε only; the tree builder folds the shapes back into rounds. Correct (trees
equal to the reference's on the whole corpus), and simpler (LazyCNP 221 → 174 lines: no `ways`,
rounds, `inPlace`, `fallthrough`, `startRounds`), but slow: a loop round is now two nested calls
and its returns unwind one by one. Median of three runs, both columns with the whole open path
registered. **Reverted** the same day: the speed matters more than the lines saved (the 2B
version is kept outside the repository, `/tmp/tinygll-2B`, for reference only).

| Case | CNP ms before → after 2B | Lazy ms before → after 2B |
|---|---|---|
| L1 expressions (no brackets) | 40.2 → 40.6 | 23.4 → 23.4 |
| L3 `{ a }` | 14.9 → 36.1 | 9.9 → 20.0 |
| L5 `{ [ a ] b }` | 18.3 → 46.1 | 12.3 → 26.1 |
| M3 two readings share E | 18.0 → 33.5 | 18.2 → 32.7 |
| P small language | 30.5 → 49.0 | 27.1 → 39.7 |

**The bound (2026-11-22).** Lazy CNP can be asymptotically worse than CNP. In
`S = a S | Z . Z = W E . W = a W | ε . E = c { d } .` on aⁿ c dⁿ, n clusters Z(i) call E at the
same position. CNP runs E once and shares it; lazy CNP never registers E (it never splits), so
each caller runs it again in fast mode: CNP linear, lazy CNP quadratic (n = 800: 7.8 ms against
833 ms before 2B). Not new: the frames design had it too. Without a remedy the only bound is
O(descriptors × path length) = O(n³), with up to a factor n over CNP.

*Remedy: a fast frontier.* `frontier` is the highest position at which a call ran in fast mode;
a path may go fast only beyond its value when the path started. Then no call (X, j) runs fast on
two paths: each position is covered in fast mode at most once, O(n) fast work in all. Every
other step is a CNP step on registered clusters, at most one per (X, j), so within CNP's work,
plus at most one general rerun of a call first run fast. So lazy CNP ≤ about 2 × CNP + O(n):
cubic, and never asymptotically worse than CNP (an argument, not yet a Bend proof). Measured
(pre-2B, median of three): the stress grammar linear again (n = 800: CNP 9.1, lazy 10.5 ms);
P 27.1 → 27.5 ms; M2 13.0 → 15.0; M3 18.2 → 16.6; M4 18.2 → 23.4; deterministic cases unchanged.
Lazy identical to CNP in five runs. **In the tree** since 2026-11-22 (after reverting 2B), with
the stress grammar added to the benchmark as case B.

**Baseline after the bound (2026-11-22),** median of three runs, saved as
`tools/tinygll/baseline-2026-11-22-bounded-{cnp,lazy}.tsv`; lazy identical to CNP in five runs:

| Case | Length | Descriptors CNP → lazy | Clusters | ms |
|---|---|---|---|---|
| L1 expressions (LL(1)) | 9,999 | 40,001 → 1 | 20,001 → 1 | 40.7 → 22.9 |
| L3 a loop | 10,000 | 10,002 → 1 | 10,001 → 1 | 15.3 → 10.0 |
| M2 labels against expressions | 10,000 | 16,502 → 7,502 | 10,001 → 5,001 | 17.9 → 15.3 |
| M3 two readings share E | 10,000 | 16,252 → 10,002 | 10,001 → 6,251 | 18.2 → 16.3 |
| M4 two readings survive | 10,000 | 20,002 → 13,752 | 12,501 → 8,751 | 25.4 → 23.0 |
| L7 S S S (ambiguous) | 30 | 2,207 → 2,207 | 30 → 30 | 5.2 → 5.2 |
| B shared E (the bound) | 1,601 | 8,008 → 8,002 | 3,204 → 3,202 | 7.6 → 9.2 |
| P small language | 10,009 | 27,459 → 14,409 | 13,166 → 9,906 | 32.1 → 27.6 |

Lazy CNP is never asymptotically worse than CNP now; on P it saves about 14%, on deterministic
stretches 35 to 45%; where readings share work (M2 to M4) the frontier sends the second branch
general, so the gain there is small. Left factoring (section 9, item 9) attacks those splits.

**Left factoring as a cover (2026-11-22; section 9, item 9, first version).** `Factor.swift`
builds the copy both engines run on: per definition with more than one alternate, leading
nonterminals are inlined (only where that lets alternates merge, at most 32 alternates, never a
nonterminal already being inlined), and alternates that begin alike share their beginning up to
a FORK. Yields go to `origins`, the nodes as written, so `Derivation.swift` is unchanged. Checks:
lazy identical to CNP in every yield in five runs; CNP's derivation trees identical to the
reference's on the whole corpus; yields differ from the reference only in dead wood (e.g. in
`S = x | x S` on "xx", the reference records the completion S[0,1], which no tree uses; the
factored grammar predicts it away). Median of three runs against the bounded baseline, saved as
`baseline-2026-11-22-factored-{cnp,lazy}.tsv`:

| Case | CNP descriptors | CNP ms | Lazy descriptors | Lazy ms |
|---|---|---|---|---|
| L1 expressions (LL(1)) | 40,001 → 40,001 | 40.7 → 42.8 | 1 → 1 | 22.9 → 24.4 |
| M2 labels against expressions | 16,502 → 11,502 | 17.9 → 15.5 | 7,502 → **1** | 15.3 → 10.6 |
| M3 two readings share E | 16,252 → 8,752 | 18.2 → 13.7 | 10,002 → **1** | 16.3 → 9.8 |
| M4 two readings survive | 20,002 → 16,252 | 25.4 → 22.6 | 13,752 → 8,752 | 23.0 → 20.9 |
| L7 S S S (ambiguous) | 2,207 → 2,148 | 5.2 → 4.4 | 2,207 → 2,148 | 5.2 → 4.5 |
| B shared E (the bound) | 8,008 → 7,203 | 7.6 → 7.2 | 8,002 → 7,199 | 9.2 → 9.2 |
| P small language | 27,459 → 22,665 | 32.1 → 28.3 | 14,409 → **126** | 27.6 → **19.4** |

On the small language lazy CNP now needs 126 descriptors for 10,000 characters (about 1%, the
goal of section 1) and is 40% faster than CNP was; CNP itself gains 12%. M2 and M3 become fully
deterministic. M4 gains less: its two readings have two different `{ p i }` brackets, and
brackets merge only with copies of themselves (structural merging is not done). Deterministic
grammars pay up to 2 ms for the loop over origins in `addYield`.

**Merging brackets written alike, joining nonterminals at forks (2026-11-22).** Two additions to
`Factor.swift`. (1) Brackets merge when written alike (same kind, same body as written); the merged
bracket calls one merged body whose nodes stand for every body it merged. DONEs at the same point
all merge (each origin writes its own occurrence and definition). (2) After a shared beginning no
register holds where a nonterminal starts, so a FORK whose branches begin with different
nonterminals whose alternates begin alike becomes a *hidden call with ports*: a hidden definition
H whose alternates are those nonterminals' alternates, inlined and merged, each ending at an END
with the port of its nonterminal; the call goes on at that port's branch, and a return yields on
that port's occurrences. H is an ordinary shared cluster, so the bound holds (the alternative, an
extra register for where the nonterminal starts, would re-parse it for every outer cluster that
reaches the fork). The engines gain one concept: an END has a port, a pop is (end, port), and a
return goes on at the port's continuation. H depends only on the nonterminals it joins, so it is
made once per set of them; a fork inside H that joins the same ones calls H again (Binsbergen G2
recursed without end before that). Checks as before, all identical. New case M5 (M2 after a shared
`a`, so only a hidden call helps). Median of three runs, saved as
`baseline-2026-11-22-merged-{cnp,lazy}.tsv`:

| Case | Lazy descriptors before → after | Lazy ms | CNP ms |
|---|---|---|---|
| M4 two readings survive | 8,752 → **1** | 20.9 → 11.3 | 22.6 → 16.1 |
| M5 M2 after a shared `a` (9,000) | 6,502 → **1** | 14.6 → 10.4 | 18.2 → 16.0 |
| B shared E (the bound, 1,601) | 7,199 → 4,003 | 9.3 → 5.5 | 7.2 → 6.1 |
| P small language | 126 → 126 | 19.4 → 20.0 | 28.3 → 29.3 |

M4 now writes both derivations from one path. Other cases within noise (±1 ms).

**The cost of origins (2026-11-22).** Measured in one session against the engine before factoring
(median of five): the loop over `origins` in `addYield` cost 0.5 to 0.8 ms on the loop grammars
and 2 ms on L1. Iterating an array of class references retains each node; `addYield` now reads
precomputed node numbers (`originNumbers`), with a direct path for the common node with one
origin (`onlyOrigin`). L2 to L5 and M1 are back to their times before factoring (within noise);
L1, the grammar with the most calls and returns, keeps about 0.9 ms (4%); M2 to M4 and P gain
another 0.4 ms. Tried and not worth it: a separate return path for calls without ports (no
measurable gain), and the single-origin test without precomputed numbers (half the gain).

**Brackets as FORK graphs; one descriptor loop (2026-11-23).** The engines no longer know brackets.
The factored copy makes a bracket calls of its body G and FORKs in its caller's cluster: `( X )`
call G; `[ X ]` FORK(call G¹ | skip); `{ X }` FORK(call G¹ → LOOP | skip), LOOP: FORK(call G¹ →
LOOP | on); `< X >` FORK(call G⁰ | call G¹ → LOOP). A loop is a slot in its caller's cluster, a round
one call; in grammar terms an in-cluster FORK is a hidden nonterminal in tail position and LOOP its
tail recursion, so what the engines run is BNF (DONE and ports keep yields exact). Gone from the
engines: `nextRounds`, `startRounds`, `inPlace`, the `[ ]`/`{ }` switch with its `fallthrough`,
round-again in `ways`, the `cI = j` hack. Prediction is a fixpoint over all nodes (a loop is a
cycle). Three simplifications found on the way:
- at a FORK the path goes on in place with the first branch that fits (no array), the others are
  descriptors (claimed in `unique` when there is a split, so no other path repeats it);
- `goesOn` checks only the need: the node a return goes on at tests the next character itself;
- the descriptor loop and `resume` are the same in both engines, so they live in `Parser.swift`;
  an engine is `enter`, `leave` and two hooks (`startPath`, `willSplit`): CNP.swift 54 lines,
  LazyCNP.swift 140 (was 128 and 250), and their diff is exactly lazy CNP.
Checks as before, all identical. Median of five, one session, saved as
`baseline-2026-11-23-forks-{cnp,lazy}.tsv`:

| Case | CNP ms native → FORK | Lazy ms native → FORK |
|---|---|---|
| L1 expressions (no brackets) | 42.5 → 40.1 | 25.0 → 22.0 |
| L3 `{ a }` | 16.2 → 20.3 | 10.3 → 11.7 |
| L5 `{ [ a ] b }` | 20.2 → 22.2 | 13.0 → 14.1 |
| M2 / M3 / M5 | 16.0 / 14.1 / 16.4 → 17.0 / 15.7 / 16.5 | 10.4 / 9.6 / 10.1 → 10.6 / 10.1 / 9.9 |
| B shared E (the bound, 1,601) | 5.9 → 6.2 | 5.5 → 6.6 |
| P small language | 29.4 → 30.4 | 19.6 → 20.3 |

Loops cost 10 to 14% in lazy CNP (the extra FORK step per round), 20% in CNP (one more descriptor
per round: the return goes on at the LOOP slot); calls gain (L1: 12%). Lazy CNP's descriptors on P
grow from 126 to about 380: not lost determinism but the frontier's insurance (section 6, the
bound). Where a second path runs through a stretch an earlier path parsed in fast mode, it redoes it
in general mode; the old engine met that less here only because at a `[ ]`/`{ }` entry with both
choices open it sent the pick straight to general mode, registered, and the FORK version runs the
first branch fast.

**Left recursion (2026-12-01).** A pair of benchmark cases measures what left recursion costs:
the small language with postfix expressions as real languages have them (calls and member
access on any postfix expression, `f(x)(y)`, `a.b(c).d`), once written with loops,
`P = Q { o [ E { a E } ] c | x i }`, and once left-recursive, `P = Q | P o [ E { a E } ] c | P x i`.
Same programs (`program(…, postfix: true)`), median of five, saved as
`baseline-2026-12-01-postfix-{cnp,lazy}.tsv`:

| Case (10,029 characters) | CNP descriptors | CNP ms | Lazy descriptors | Lazy ms |
|---|---|---|---|---|
| Q postfix, loops | 29,022 | 33.0 | 274 | 21.7 |
| Q postfix, left-recursive | 37,702 | 39.3 | 29,714 | 38.5 |

Lazy CNP gains nothing on left recursion: a left-recursive call is open at its own position, so
it never goes fast (`recursiveWithoutConsuming`), and it does about CNP's work. Written as loops,
the same language runs 1.8 times faster. That is what a transformation of left recursion into
loops would win here (implemented the next day, section 10: the left-recursive form now runs
like the loop form): every node of a left-recursive
chain starts at `cU`, so a loop round can write its yields as DONE does.

The correctness baseline is `tools/tinygll/check.sh` (185 grammars, 29,133 inputs, the three
engines identical, lazy CNP in five runs with five hash seeds; descriptors 40,289 against 75,456).

## 7. Where the ideas come from

- **GLL and CNP.** GLL is due to Elizabeth Scott and Adrian Johnstone (*GLL parsing*, 2010). The
  form used here (clusters (X, k) instead of a graph-structured stack, descriptors (L, k, i),
  `call`/`rtn`/`ntAdd`, and the BSR set of yields instead of an SPPF) is Clustered Nonterminal
  Parsing from *Derivation representation using binary subtree sets* (Scott, Johnstone, van
  Binsbergen, 2019) and *A reference GLL implementation* (2023). Our `enter`/`leave` are the
  papers' `call`/`rtn`. The pops set, so that a late waiter still gets earlier endings, is GLL's
  contingent return set P; the same need appears in Earley's algorithm, as *Structuring the GLL
  parsing algorithm for performance* points out.
- **resume** is our own: the two copies of "deliver an ending to a waiter" in `call` and `rtn`,
  made one function once delivery had more to do.
- **Prediction** is classic LL(1): FIRST, FOLLOW and select sets as in the compiler textbooks
  (Aho, Sethi, Ullman); the GLL papers apply them through `testSelect`. Per-slot FIRST with ε as
  a member and the `viable` test follow ApusApus; the rules are those of Bend
  (`Bend/core/TABLES.bend`): the least sets closed under a few rules.
- **EBNF loops** as one shared call rather than a recursion per round follow *GLL Syntax
  Analysers for EBNF Grammars* (Scott, Johnstone). That a group at the end of an alternate needs
  no return point is the observation behind FGLL in *Structuring the GLL parsing algorithm for
  performance*; here it appears as the next round being a tail call with the same edge.
- **Need** comes from this project: the rule on empty brackets in FormalGrammar.md §5, and Bend's
  needs on occurrences (`G¹`, `G⁰`, `Core.Need`) in the EBNF-to-BNF translation. It is related to
  the classic ε-free variants of nonterminals used in ε-removal, but kept at run time on the
  caller instead of in the grammar. Putting it on the return edge follows one principle: a demand
  that depends on the caller is a filter on the edge, never part of the shared cluster, and what
  a cluster starts is the union of what its edges asked for.
- **Lazy CNP** is inspired by Elkhound (McPeak and Necula, *Elkhound: A Fast, Practical GLR
  Parser Generator*, 2004), which runs plain LR while there is one stack top and one action, and
  GLR only where the parse splits. Its condition does not carry over to depth-first GLL (section
  3); here each path goes fast on its own, and a split turns its open calls into clusters.
  ANTLR's ALL(*) (Parr, Harwell, Fisher, 2014) is related in spirit: cheap deterministic
  prediction first, the full analysis only on conflict. The Bend laws `tables_ll1_at` and
  `seeds_one_at` (at an LL(1) choice point at most one production is seeded) are the formal
  ground for taking the fast path.

**Prior art.** In the papers: the original GLL paper and *GLL parse-tree generation* (§4.6) give
LL(1) nonterminals a template that jumps to the one alternate instead of creating its
descriptor, decided statically per nonterminal; calls still create stack nodes, edges and pops.
*A reference GLL implementation* (2023) adds a FIFO short circuit for the last descriptor of a
call, and says the conditions for suppressing descriptor creation "are yet to be fully studied".
*GLL Syntax Analysers for EBNF Grammars* calls deterministic behaviour on LL(1) parts
"straightforward" but does not describe it. In code (GitHub `AJohnstone2007` and
`iguana-parser`): ART v2 (C++) declares an option `artExploitDeterminism`, "use deterministic
parsing on LL(1) deterministic parts of the grammar", that is never used; ART v3's "pop short
circuit" is the duplicate-pop guard; current ART (`GLLModal`) and the reference implementation
create a stack node per call, their lookahead tests commented out or absent; Iguana has an
LL(1) sub-grammar detection that is commented out. Not found in the papers and code we
checked: calls without any cluster or edge, materialised only at a split; the per-position,
need-aware decision; fast mode per path.

**Prior art for the cover (left factoring, section 9 item 9; checked 2026-11-22 in the papers and
in the ART checkout `~/ART/referenceImplementation`).**
- *FGLL* (Scott and Johnstone, *Structuring the GLL parsing algorithm for performance*, §3.5-3.6):
  ART's GLL parser generator loads each nonterminal's productions into a trie and writes it out
  as FBNF, BNF with groups such as `S = a a ( B c d | c ( d | e ) | )`, and generates a parser on
  that; derivations are given in the original grammar through a map from the factored grammar's
  end-of-alternate slots to the original productions, applied when a derivation is extracted from
  the SPPF after the parse. That is our merge step, and an FBNF group is our FORK: a choice inside
  the alternate, no new nonterminal (factoring with extra nonterminals, they measure, costs stack
  activity that FGLL avoids). They conclude that most of GLL's efficiency gain comes from left
  factoring. Differences: FGLL factors within one definition only (their "nonterminal factored"
  grammar is written by hand), and maps only end-of-alternate slots after the parse; our
  `origins` are on every node and write the BSR yields on the user's slots during the parse, so
  ApusApus's Oracle would keep working on its own grammar. The factorisation code is not in the
  checkout; ART v3 only recognises a grammar written in FBNF style (`ARTModeGrammarKind.FBNF`).
- *EBNF to BNF*: ART's v4 directive grammar declares grammar transformations for the developer —
  `cfgFBNF` (remove closures and optionals), `cfgBNF` (also parentheses), `cfgTerminalise`,
  `cfgRemoveEpsilon`, `cfgRemoveUnit`, `cfgTwoForm`, `cfgCNF`, `cfgClone` — which yield a new
  grammar to work with, with no map back that we found; the checkout has the declarations but no
  implementations, and the current ART script language has none of them. *GLL Syntax Analysers
  for EBNF Grammars* parses brackets directly, as tinyGLL does.
- *Fold annotations*: ART's GIFT annotations on grammar items, `^` fold under, `^^` fold over and
  `^^-` tear (`GIFTKind`), shape the derivation term after parsing (`GLLBaseLine.
  derivationAsTermRec`: under drops the node and hands its children to the parent; over also gives
  the parent its label). Our *abstract* primitive reads back with exactly a fold under, but
  applied to nonterminals the transformation made, so the user's tree comes back unchanged;
  ART's folds are written by the user to change the tree into the AST they want. ART's `choose`
  rules are disambiguation, like `@prefer`/`@longest`.
- *The transformations themselves are classic.* Left factoring and the elimination of left
  recursion are textbook material (Aho, Lam, Sethi, Ullman, *Compilers: Principles, Techniques,
  and Tools*, §4.3.3–4.3.4), as is substituting a leading nonterminal by its alternates, the step
  towards Greibach normal form (Nijholt, *Context-Free Grammars: Covers, Normal Forms, and
  Parsing*, LNCS 93, 1980, §5.2.1). Doing them while keeping the original trees is what covers
  are for: defined by Gray and Harrison (JACM 19(4), 1972), developed by Nijholt (the book above,
  and *From LL-regular to LL(1) grammars: transformations, covers and parsing*, RAIRO
  Informatique théorique 16(4), 1982). Bilyk, *Semantics-Preserving Transformation of
  Context-Free Grammars into LL(1) Form* (Onward! 2025), eliminates left recursion and common
  prefixes while building the original grammar's parse trees through continuation-passing
  parsing actions; it excludes empty derivations. Our covers are of the same kind, applied
  inside a general (GLL) parser.
- Not found in ART or in the papers above (which does not mean nobody did it): inlining leading
  nonterminals with DONE, hidden calls with ports (multi-exit calls joining different
  nonterminals at a fork), merging brackets written alike, yields written on the user's slots
  during the parse.

## 8. In Bend

**What Bend has.** The GLL engine (`GLL.bend`) is not trusted: its final state passes a
closedness check (`CHECK.bend`, `closedWith`), and the completeness proof uses that check alone.
The central lemma, `tree_steps_with` (`PROOF_GLL.bend`), says that *any* state that is closed and
holds the start symbol's cluster contains every step of every parse tree, whichever engine made
it. Bend already keeps needs on occurrences (`Core.Nonterminal{x, need}`) and checks them on
resume through the edge, the design of section 4. Prediction is a parameter (`Pred`), with its
own laws. The engine runs on the BNF core: EBNF is translated first, so there are no loops in it.

**A GLL state is a view of its steps.** Apart from the steps and the root, everything in it can
be read off the steps (the point of the BSR paper: the step set is the result, the rest is
scaffolding):

| Fact | Read off the steps |
|---|---|
| descriptor `(q, d, k, j)`, d ≥ 1 | a step `Bsr{q, d, k, _, j}` |
| descriptor `(q, 0, i, i)` | cluster `(lhs q, i)`, and prediction admits `q` |
| cluster `(x, i)` | the root, or a descriptor at `i` whose next item is `x` |
| return edge `(x, i) ← (q, d, k)` | descriptor `(q, d, k, i)` whose next item is `x` |
| pop `(x, k, j)` | a descriptor at the end of a production of `x`, from `k` to `j` |

Clusters and start descriptors depend on each other (Earley's prediction closure at each
position), so the view is grown untrusted and then checked, Bend's usual way. Fast mode is a
strategy that records fewer of these derived facts, but every step.

**Proposal: check steps, not states.**

1. `viewOf(pred, grammar, start, input, steps) → GState`: the state rebuilt from the steps.
2. `stepsClosed(…, steps) := closedWith(pred, grammar, input, viewOf(…))`: every step the GLL
   rules would add, given the steps' own view, is already there. What remains to check is what
   cannot be derived: the step after a matching token, the step of an empty production, the step
   after a return.
3. Law `closed_steps_every_parse_step`: a step set that passes `stepsClosed` contains every step
   of every parse tree, however it was computed. Proof: `tree_steps_with` applied to the view,
   whose root cluster is there by construction.

**The lazy engine** (untrusted) then needs no correctness proof of its own: one extra case in
`step`, where a nonterminal with exactly one admitted production and no cluster is run by a single
recursive function with fuel (Bend has no mutual recursion), recording only steps and returning
`Done(j)` or `Split(open calls)`; a split adds the open calls as clusters and edges, and GLL goes
on. `lazySteps` hands out its steps when they pass `stepsClosed`, else falls back to
`checkedSteps`; then "the lazy parser misses nothing" follows from the new law and "the lazy parser always
answers" from `checked_always_answers`.

**Done** (gate and `--verdict` pass, examples pass):

1. `VIEW.bend`: `viewOf`, the step check; law `steps_every_parse_step`, proved by PROOF_GLL's
   walk on the view (`PROOF_VIEW.bend`, one line).
2. `LAZY.bend`: the engine (one recursive function `inline` driven by a value `Next`, since Bend
   has no mutual recursion; a split turns the open calls into clusters and lets GLL call),
   `checkedLazy`, and `lazySteps` with fallback to the predicting parser; laws
   `lazy_every_parse_step` and `lazy_answers` (`PROOF_LAZY.bend`, from PROOF_PREDICT's walk
   and the predicting parser's answer law). **Withdrawn 2026-12-04:** with the fallback,
   `lazy_answers` held whether or not lazy CNP was right, so the fallback and that law were
   removed; `lazy_every_parse_step` stays, conditional on the step check (item 4 below).
3. `LAZY_EX.bend`: the step check accepts the plain engine's steps and refuses them with one
   missing; on eight grammars (a list, ambiguous left recursion, an optional, a cyclic nullable
   grammar, and EBNF translations of `{ }`, `< >`, `[ ]`) the lazy parser hands out the predicting
   engine's steps without falling back.

| Grammar | Descriptors predicting GLL → lazy | Clusters |
|---|---|---|
| list `L`: `a L` or ε, 8 tokens (LL(1)) | 27 → **1** | 10 → **1** |
| `{ c }` towards LL(1), 4 rounds | 23 → **1** | 10 → **1** |
| `[ a ] b` towards LL(1) | 7 → **1** | 3 → **1** |
| `S = A b`, `A`: `a` or ε | 5 → **1** | 2 → **1** |
| `{ c }` towards Swift (left-recursive) | 25 → 13 | 7 → 3 |
| `< d >` towards LL(1), 3 rounds | 30 → 17 | 11 → 7 |
| `E`: `E + E` or `n` (ambiguous, left-recursive) | 21 → 15 | 3 → 3 |
| `A`: `A`, `a` or ε (cyclic) | 4 → 3 | 1 → 1 |

The `< >` row shows the next gain: Bend's predict sets ignore the need `G⁰` (must read
nothing), so both alternates of the loop's head are admitted where one applies.

5. Done: `lazy_saves_work` (`PROOF_LAZY.bend`): when plain GLL ends in a closed state and the
   lazy parser in a supported one, every fact of the lazy parser's state is in the plain one. The
   proof is PROOF_SUPPORT's for prediction with the lazy parser's run; `LAZY_EX` shows the lazy
   parser's states are supported and within the plain ones.

**Still open.**

4. The lazy parser's steps are always closed (no fallback needed): a real theorem about the engine,
   as large as `engine_closed`. **False as first stated (2026-12-04):** without tinyGLL's
   frontier and an empty stamp, `S = A1 A1 . A1 = A2 A2 . … = ε` makes the inline runs
   exponential in the grammar, so with fuel polynomial in |G| and n it falls back (k = 3
   already). **The frontier and the empty stamp are now in `LAZY.bend`** (as in `LazyCNP.swift`;
   section 6, the bound), and `LAZY_EX.chain_no_fallback` holds where the old engine fails. On
   `< ( d | ε ) >` the frontier costs lazy 19 descriptors and 10 clusters instead of 13 and 7 (the
   predicting engine: 27 and 11). With fuel 4·|univ| + tableSize the lazy parser answers without
   the fallback on all 338 grammars exported by the Swift suite and on the chain up to k = 12.
   **Proven so far (2026-12-04, `Bend/PROOF_BUDGET.bend`):** one inline run is never cut.
   `item_ends`: with fuel at least the potential Φ = 3 + 3 per item left in the current
   production and the open callers (+ 4 per open caller) + (3R + 3) per (production, position)
   pair not yet covered (open, stamped, or behind the position), `inline` never runs out: a token
   or a stamped call uses up an item, a call made in place covers a pair, a return covers its pair
   again by the stamp or the position. `run_inline_ends`: every descriptor's run ends with
   `depthBound` = 3 + 3R + (3R + 3)·|G|·(n + 1) fuel, linear in n. Only the stamp is needed for
   this; without it the chain is the counterexample. **`lazy_finishes` (law, proven
   2026-12-04):** with fuel at least 1 + |univ| and `depthBound` (BUDGET.bend), `parseWith` ends in
   `GDone`, for every predictor: every run keeps descriptors, edges and pops within bounds and
   never raises the measure (`inline_good`, a bounds-only invariant, since fast runs do not keep
   PROOF_RUN's full one), so the loop ends within 1 + |univ| rounds (`run_done`). Lazy CNP's work
   is thus at most |univ| = O(|G|·n²) descriptors, each run in place for O(|G|·R·n) steps.
   **Closed 2026-12-05** (stage 3 below): the step check is gone; the finished run is proven
   complete from the run itself.
   **Since 2026-12-04 there is no fallback** (Bend/README.md, "No fallbacks"): `lazySteps` is
   the checked lazy parser alone, and its answer law is this item. Plan: a check tailored to
   lazy CNP (a caller served by a fast run needs its step only at that run's end), a tree walk
   proving that check complete (uniqueness of a fast run's end by induction on the tree), and a
   run invariant proving lazy CNP always passes it.
   **Stage 1 done (2026-12-04, `Bend/LAZY_LOG.bend`):** the engine with a ghost log (every item
   visited, with the open calls above it; every stamp, with its run's open calls), and the
   walk's six assumptions as checks (P1–P6, listed in the file). All six hold on the 338
   exported grammars (139 with stamps, 45 with clusters made at a split). They have teeth:
   registering only the innermost open call (the 2026-11-22 bug) fails P6 on 10 grammars, a
   stamp hit that skips the caller's step fails P1 on 4. P6 was missing from the first design
   and was found by that mutant. Designing the walk added P7 (inside a stamped run no call goes
   by GLL) and P8 (a stamp's run began with the one admitted production), and made P6 and P7
   use the stamp case in full; all eight hold on the 338 grammars.
   **Stage 2 done (2026-12-05, `Bend/PROOF_LAZY_WALK.bend`, 1,582 lines, `--verdict` passes):**
   `lazy_walk_complete`: a finished run whose log passes the eight checks and that has the start
   symbol's cluster holds every step of every parse tree the predictor admits. The walk follows
   the tree through the visited items: a token or a stamped call moves on in place, a call made
   in place is walked under one more open call and returns to its caller where the tree says (a
   run in place follows the tree, its production being the one admitted), a call made by GLL
   (from its cluster's seed, or from the run cut at a split, which never ended on its own: P4)
   ends in a real pop that the caller's real return edge meets, and after a split the rest of
   the node goes on with no open call, its path registered (P6). A stamped call is walked inside
   the stamped run, where everything is at the stamp's position (P5, P7), so the tree's node
   there reads nothing.
   **Stage 3 done (2026-12-05; `Bend/PROOF_LAZY_RUN.bend`, `PROOF_LAZY_STATE.bend`,
   `PROOF_LAZY_INV.bend`, about 4,700 lines, `--verdict` passes):** the logged run is LAZY.bend's
   run step for step (`run_sim`), and whenever it finishes its log passes the eight checks with
   the start symbol a cluster (`run_ok`, `lazy_checks`). The invariant at each visited item: the
   rules of all earlier visits hold against the log with this visit added; every descriptor ever
   made is still to do or was visited with no open call; PROOF_RUN's state invariant without its
   two closure parts, plus "every return edge's key is a cluster"; and for every call open on
   the stack (`OccT`): it started with its one production, has not ended, read only between its
   start and here, called nothing by GLL, and has no cluster. Ghost ids, fresh per call made in
   place, make a stack name one run: a new visit is under no stamped run's stack, and a fresh
   call has nothing in the log yet. Each step of the engine keeps the invariant (a token, a
   stamped call, a call in place, the end of a call in place with or without its need, a call by
   GLL that registers the open path, the end of the descriptor's node). With the walk this gives
   **`lazy_complete`**: whenever lazy CNP finishes, its state holds every step of every parse
   tree the predictor admits. So `lazySteps` now hands out the finished run's steps with no step
   check; `lazy_every_parse_step` and `lazy_cover_every_parse_step` are no longer conditional, and
   **`lazy_parser_answers`** (fuel ≥ 1 + |univ|, ≥ `depthBound`, ≥ 1 + tableSize) follows from
   `lazy_finishes` and the tables closing (PROOF_GROW).
   **The theorem to prove:** that fuel always suffices, stated relative to CNP (each descriptor and
   each inline step at most once: lazy work ≤ about 2 × CNP's). Cubic time is then inherited:
   GLL is worst-case cubic (Johnstone, SLE 2023; Afroozeh and Izmaylova, "Faster, Practical GLL
   Parsing").
6. Need-aware prediction, the `< >` row above, in two parts. The example is `< ( d | ε ) >`,
   whose body can read nothing.
   - 6a, need-aware FIRST in the tables: an occurrence that must read nothing (`G⁰`) begins
     with no token, so `H = G⁰` is no longer a candidate. One case in `firstOfItems`; proofs in
     PROOF_TABLES (FIRST soundness) and PROOF_GROW (counting). Tried in a scratch copy: lazy
     17 → 13 descriptors, predicting GLL 30 → 27. **Done 2026-12-03** (`LAZY_EX.positive_work`:
     predicting 27 descriptors / 11 clusters, lazy 13 / 7).
   - 6b, need-aware seeding at the call: the rounds call the body with need `Something`, but
     its production `G = E` (reads nothing) is still started, because its predict set comes
     from FOLLOW; whether it can apply depends on the caller's need, so no table can say it.
     tinyGLL's rule (a caller that needs something gets only alternates that begin with the
     next token; seeds are the union of what callers asked). **Done 2026-12-03** as a check,
     not a rewrite of the predicting engine: `NEED.bend` (predictor by need, the check
     `closedByNeed` that seeds every return edge by its need and resumes only where the
     continuation is admitted, as ApusApus's `continuationViable`; the view by need; GLL seeding
     by need, untrusted) and `PROOF_NEED.bend`, law `need_every_parse_step`: a set of steps
     passing `checkByTables` misses no step of any parse tree. `NEED_EX`: 18 descriptors against
     27.
7. ApusApus's own steps, mapped to the core, checked. **Done 2026-12-03**, by the check by need
   of 6b rather than `steps_every_parse_step` (Swift seeds by need and resumes with lookahead,
   so the plain check would refuse its steps). `STEPCHECK.bend` maps Swift's steps back to the
   core, completes, untrusted, the steps Swift cannot record (the shapes' productions and a
   round's non-link dots), and reports Closed or Open with the missing steps in Swift's slots;
   `BendCheck.stepsPassTheCheck` runs it on every test case. The completion is untrusted only
   in what it adds for unrecorded productions: a missing recordable step is never added, so
   Closed means Swift recorded every recordable step of every parse tree.

## 9. Retrospective (2026-11-22)

The engine grew by patches: prediction, EBNF, needs, fast mode, recorded loop rounds. Each was
checked, none redesigned the whole. Where it can do better, and the plan (not started; after the
review):

1. **Two stacks.** General calls live in `crf` clusters, fast calls on `frames`; `materialize`
   copies frames into clusters at a split and throws the stack away. Better: **one stack of CNP
   clusters as objects.** A call node is a cluster (definition X, start j, return edges, pops);
   a descriptor holds a reference to its cluster instead of the integer k; fast mode is a cluster
   not yet entered in the `crf` dictionary, with one return edge; a split enters the open
   clusters of the current path in the dictionary, copying nothing. Not the original GLL's GSS:
   its nodes are per return slot, which would give each caller of X at j its own copy of X's work.
2. **Recorded loop rounds** (`nextRounds`, `startRounds`) patch a choice from the EBNF step: the
   next round is a tail call started by `resume`, so it has no slot to resume at. Option A: give
   "after a round" a slot (the occurrence of `{ }`; a hidden `{ }` twin for `< >`). Option B:
   no native loops; the reader translates brackets into plain nonterminals as `EBNF.bend` does
   (G, H, K with needs on occurrences), the engine knows terminals, nonterminals and ε only, and
   the tree builder hides the generated nonterminals. B is preferred, after measuring its cost:
   the lazy parser makes no clusters in LL(1) loops either way, and tinyGLL and the Bend core would
   share one grammar form.
3. **`ways(after:)`** exists because there are two ways to return (fast and general); with 1
   there is one, with 2B no round again: it disappears.
4. **`fallthrough`** in the `[ ]`/`{ }` choice disappears with 2B (an ordinary choice between
   H's alternates); without 2B, plain code: `if pick && enter(..., inPlace: !skip) { continue }`.
5. **`inPlace`** exists only for the split pick and the recorded rounds; gone with 2B.
6. **Comments** tell the history; one line per function on what it does, the why here.
7. **Need-aware seeding** (`seeded`): keep it, or drop it for parity with Bend and add it back
   with item 6b of section 8.

**CNP's advantages under the one-stack layout.**

| CNP advantage | One stack of CNP clusters |
|---|---|
| one cluster per (X, j), shared by all callers | kept once registered; before that not shared: the repeated fast work of section 3 (about 3%) |
| small descriptors `(L, k, i)` | one object reference instead of the integer k; hashing by identity |
| seeding once (`ntAdd` on a new cluster) | kept |
| BSR yields, no SPPF | kept, unchanged |
| (new) | a return reaches its cluster through the descriptor, without the dictionary lookup CNP does at every return |

8. **Splits are the cost.** In the small language P most calls still become clusters (13,166 →
   9,906): splits are frequent, and each one makes clusters of every call since its descriptor
   started. A rough split of P's time (section 6): about 16.6 ms of work both engines do (yields,
   prediction), about 14 ms of bookkeeping in CNP and about 11.5 ms in lazy CNP, of which some
   5 ms is lazy CNP's own overhead. Four remedies, two kinds: make splits cheaper, or rarer.
   - (a) *Reuse the prediction at a failed fast attempt*: done (section 6), about 1.5 ms.
   - (b) *Left factoring*, item 9: splits become rarer. The main lever.
   - (c) *One stack of clusters as objects*, item 1: splits become cheaper.
   - (d) *Mark split positions* (calls at a split's position go general, so siblings share them):
     only if (b) leaves repeated work worth it.
   Not worth it: LL(2) prediction (heavier, mostly covered by (b)), tuning the frame scan or the
   watermark. The largest single cost left is the shared one, yield inserts into
   `Set<BinarySpan>`; a separate question, after the redesign.
9. **Left factoring as a cover** (first version done in tinyGLL, section 6). The parser runs on a
   factored copy of the grammar;
   every node of the copy knows which of the user's nodes it stands for, and writes its yields to
   those. The user's grammar stays as it is, and so does `Derivation.swift`.

   *The framework.* A cover (defined by Gray and Harrison, *On the covering and reduction problems
   for context-free grammars*, JACM 19(4), 1972; the theory in Nijholt, *Context-Free Grammars:
   Covers, Normal Forms, and Parsing*, LNCS 93, Springer, 1980):
   every user tree corresponds to exactly one tree of the factored grammar, and from each factored
   tree the user trees it stands for can be listed (more than one where identical alternates
   merged). Not Nijholt's left/right parses: BSR records whole trees, so only the trees must
   correspond. Two primitives and one bookkeeping device give everything:
   - *abstract*: replace a stretch of symbols by a new hidden nonterminal; read back by folding
     it away;
   - *inline*: replace an occurrence by its definition's alternates, marking its end (`DONE`);
     read back by rebuilding the node from its start to `DONE`;
   - *origins*: a merged node remembers every user node it stands for.

   Recipes: (a) left factoring `X = α β | α γ` ⇒ `X = α N, N = β | γ` is abstraction of the
   differing suffixes (N in tail position runs in its parent's cluster: the FORK below); (b)
   common prefixes through nonterminals is inline, then (a); (c) EBNF to BNF is abstraction with
   recursion for loops (Bend/EBNF.bend; 2B, section 6) — tinyGLL's native brackets are that cover
   run natively. Covers compose, so a law per primitive covers every recipe. Where it touches the
   engine: abstraction in tail position and inlining at the start of an alternate keep the left
   extent, so yields go back point by point through origins; abstraction as a real call (a
   bracket) does not, and is read back at tree level by folding.

   *ApusApus's annotations* (checked 2026-11-22 against `documentation/apus.md`, `Oracle.swift`,
   `MessageParser.swift`). Everything that chooses between readings runs after the parse on yields
   keyed by user slots, which origins reproduce: `@prefer`/`@avoid` (same-span pass),
   `@longest`/`@shortest` (extent phase), the filters of `@left`/`@right` and `>?>`/`>!>`. Flavors
   are compiled away at load into copies `X⟨m⟩` with an `origin` link: already a cover, the
   precedent. Lexical things (`@literalMunch`, `@preempt`, `@builder`, layout tokens, structured
   terminals) never see the grammar's shape. What acts during the parse, or reads the raw forest,
   gives four rules:
   1. *Merge only equal slots*: same symbol and same parse-time attributes (exclusion set
      `---( )`, trivia flag, layout boundary or lookaround payload). Probes (`slotProbes`) may
      differ: the merged slot takes their union, which only probes where a target is probed anyway.
   2. *Never inline an observed nonterminal*: predicate targets, nonterminals named by `@left`/
      `@right` and owners of a bare one, `@preempt` deciders, structured terminals and trivia
      (first version: also any `@longest`/`@shortest` node). The predicate and `@left`/`@right`
      rules read the raw forest as "N derives this text", which is complete only where N is
      called; keeping them calls keeps it as today.
   3. *Factor after flavor specialization*; origins compose (factored → `X⟨m⟩` → `X`).
   4. *Actions are merge barriers*, or the parser generator keeps the user's grammar: a generated
      parser runs actions in order, and inside a merged prefix one would run before the choice
      (Nijholt's left-cover problem; the interpreter ignores actions).
   Visible but not wrong: expected-token messages come from factored slots (a FORK expects the
   union of its branches); engine counters and CRF dumps describe the factored grammar.

   In tinyGLL, two steps per definition: *inline* leading nonterminals (`T = L | X` with `L = i k X`,
   `X = i Y s` becomes `T = i k X | i Y s`), then *merge* equal leading symbols into a trie
   (`T = i ( k X | Y s )`). What the parser walks, origins in braces:

   ```
   T:  ALT → i{L.i, X.i} → FORK ─┬─ k{L.k} → X{L.X} → DONE(L) → END(T)
                                 └─ Y{X.Y} → s{X.s} → DONE(X) → END(T)
   ```

   | Piece | What |
   |---|---|
   | the user's grammar | untouched; `Derivation.swift` and the diagrams use it as now |
   | the factored grammar | new `GrammarNode`s, a trie per definition, built once after `parseGrammar()`; its occurrences point to factored definitions, so the engine sees only the factored graph |
   | `origins: [GrammarNode]` | per factored node, the user's nodes it stands for: one for most, several where alternates merged; one user node may appear in several places, since inlining copies |
   | `.FORK` | a branch point inside an alternate; its `alt` chain lists the branches, shaped like a definition's alternates, so `fittingAlternates(of:)` works on it unchanged. One fitting branch: go on. Several: descriptors `(branch, cU, cI)` in the same cluster, no call, no new cluster (FGLL's factored alternates, *Faster, Practical GLL Parsing*) |
   | `.DONE` | the end of an inlined nonterminal; its `origins` are the user's occurrences, enough to write the two yields a real call would have written: the completion `(P, cU, cU, cI)` and the occurrence `T = P·` at `(cU, cU, cI)` |
   | `addYield` | writes once per origin |
   | prediction | the same right-to-left rules on the factored nodes; FORK is the union of its branches, DONE passes through like ε |

   *Only leading positions.* A yield needs its alternate's left extent, and the registers know
   only `cU`. A nonterminal inlined at the start of an alternate starts at `cU`, so its yields
   are exact; in the middle it would need a start no register holds. (Later: a fork whose
   branches start with nonterminals worth inlining can become a bracket body, a call, which
   gives them a fresh leading position.)

   *Rules.* Never inline a nonterminal already on the inlining path (left recursion); cap the
   growth of a definition; merge brackets only when structurally equal, and then merge their
   bodies with origins too. An inlined P has no cluster, so two callers that both inline it at
   one position parse it twice: a constant factor, since the grammar grows by a bounded factor.

   *Expected effect.* Both engines gain (CNP saves the descriptors too). M2 and M3 become
   deterministic (`T = E ( x | y )` parses E once); M4's two identical readings become one path
   writing yields to both origins, two derivations at no cost. In P, labels against expressions
   and calls against variables stop splitting; the dangling else, true ambiguity, still splits.

   *Checking.* Derivations stay identical, but dead wood may differ: a merged node predicts with
   the union of its origins' sets, an inlined one with FOLLOW in its context, so prefix yields of
   alternates that die later can appear or vanish. `check.sh` then compares acceptance,
   derivations and the yields reachable from the root. (Identical yields would need each origin's
   own viability tested before writing to it: exact, but more code.)

   *Bend.* Steps mapped back through the origins can be checked on the user's grammar by
   `View.checkWith`, which would give completeness almost for free; but that check is closed
   under the global predictor, so where local prediction drops dead wood it keeps, it refuses
   and the fallback answers. Either the check takes the factored predictor, or the open rewrite
   cover law. Not in the first version.

   *First version.* tinyGLL only; inlining and merging together (merging alone helps few
   grammars; M2, M3 and P need inlining); leading positions only; no fork-to-bracket; brackets
   merged only when identical. Then measure P with both engines.

**Order** (proposed 2026-11-22, after the review). Each step checked against the recorded
baseline (`tools/tinygll`), each in both engines where it is shared.
1. ~~**One stack of clusters as objects**~~: done (section 6), with registration at a split
   registering the open path (registering only the innermost call was tried and withdrawn:
   section 6). (The plan as first written:) First, because it changes no
   yields, so `check.sh` can still demand every yield identical while the engine is restructured.
   Shared: CNP's descriptors also carry their cluster, so a return needs no dictionary lookup;
   the dictionary is left only for sharing, and the diff between the engines becomes "when a
   cluster is registered". It also makes item 9's FORK cheaper: branch descriptors carry the
   current cluster, registered or not.
2. ~~**2B** (item 2)~~: tried and reverted (section 6): correct and simpler, 1.5 to 2.4 times
   slower on brackets. Native loops stay; item 2's option A (a slot after a round) is still open
   if `nextRounds`/`startRounds` must go.
3. ~~**Left factoring** (item 9)~~: done (section 6), with brackets merged when written alike
   and hidden calls with ports at forks; the cost of `origins` mostly won back (section 6).
   Brackets are FORK graphs in the factored copy since 2026-11-23 (section 6).
   Bend, stage 1 done (2026-11-23): `COVER.bend` defines a cover (every parse tree of G has one
   of F whose steps, carried back by a `StepMap`, include its steps; rules Same, AtStart,
   Through, Joined), and the two primitives on the BNF core as grammar functions with their
   maps: `inline` (a leading nonterminal) and `abstract` (left factoring into a new
   nonterminal); a removed production keeps its number with a dead left side. Proven in the gate
   (`PROOF_COVER.bend`): the map is monotone, `covers_chain` (covers compose),
   `cover_every_parse_step` (a set with every parse step of F, carried back, has every parse
   step of G) and `lazy_cover_every_parse_step` (the same for the lazy parser run on F). Checked
   on examples (`COVER_EX.bend`): each primitive, the M2 chain and the M4 merge. FORK, DONE and
   ports are not modelled: they are the engines' way of running hidden nonterminals in tail
   position and keeping yields exact. Stage 2, inline done (2026-11-23): `inline_covers`
   (`PROOF_INLINE.bend`) proves `inline` a cover: a node of p with its first child a node of Y's
   production q becomes one node of |G| + q, the mapped tree reads the same input in F, and every
   G step is among the mapped tree's steps carried back. Abstract done the same day:
   `abstract_covers` (`PROOF_ABSTRACT.bend`): a node of an abstracted production becomes X = α N
   with a node of N holding the children after α; the Joined rules find the step of α's last
   item, which ends where N starts. Neither N nor dead need be fresh. `inline_is` and
   `abstract_is` tie both laws to the functions the examples run. With `covers_chain`, any
   chain of the two primitives is a cover.
4. Comments (item 6); decide need-aware seeding (item 7).

## 10. Covering the common left-recursive case (implemented 2026-12-02)

*Status.* Implemented in Factor.swift as proposed below (10.2–10.4), with one addition: a
left-recursive definition is also inlined in its loop form (a list item `leftLoop(X)` that
`path` turns into the loop, exiting to what follows the inlined X). Without that, a definition
that inlines X, as `T = … | E s | i e E s` inlines E down to the postfix P, still met P's
left-recursive alternatives as written and split on every statement: the first version gained
only 38.5 → 29.6 ms. Checks: check.sh with eleven new hand-made grammars (two operators,
ambiguity, rounds sharing a prefix, a nullable base, a loop not at position 0, inlined, inside a
bracket, two loops joined by a hidden call, postfix chains, two that must stay as written), lazy
identical to CNP in five runs, CNP's derivations identical to the reference's, on 32,179 inputs;
check-generated.sh on 184 grammars; a sabotaged DONE (no origins) fails check.sh. Results, median
of five, `baseline-2026-12-02-leftrec-{cnp,lazy}.tsv`:

| Case (10,029 characters) | Lazy descriptors | Lazy ms | CNP ms |
|---|---|---|---|
| Q postfix, loops | 274 | 21.7 | 32.6 |
| Q postfix, left-recursive, before | 29,714 | 38.5 | 39.3 |
| Q postfix, left-recursive, now | 266 | 20.9 | 31.8 |

The left-recursive form now runs like the loop form; CNP gains too. The other cases are unchanged
(within noise). The small language in BNF with `+` and `*` left-recursive (`bench-generated.sh`,
10,009 characters): interpreted LazyCNP 37.9 → 17.9 ms, generated LazyCNP 22.3 → 9.7 ms.

*Indirect left recursion (2026-12-02).* Swift.apus's `postfixExpression` is left-recursive
mostly indirectly: `functionCallExpression`, `explicitMemberExpression`, `subscriptExpression`,
`forcedValueExpression` and `optionalChainingExpression` each begin with `postfixExpression`.
So before splitting a definition X into bases and rounds, Factor.swift substitutes the leading
nonterminals of X's alternatives that lead back to X, with a DONE where each ends (the
substitution step Nijholt, §5.1, takes before removing direct left recursion); only when that
yields left recursion. For `X = Q | F`, `F = X o c` a round is `DONE(X·) o c DONE(F)`: the DONE
of F writes F's yields from `cU`, right because F starts where X starts.

Doing it showed a second, unrelated problem: prediction computed FIRST and FOLLOW over every
definition of the factored copy, including those left without callers. After the substitution
`F = X o c` is such a definition, and its call of X put `o` into FOLLOW(X), so X's loop saw both
"another round" and "exit" at every `o` and split. Prediction now starts from the start symbol and
follows calls (Prediction.swift, `reachable`). This changes nothing where every definition is
reachable; elsewhere it removes dead wood.

Checks: four more hand-made grammars (the Swift shape, a binary operator through a helper, a
two-step cycle, and a unit cycle that must stay as written), check.sh on 34,004 inputs (lazy
identical to CNP in five runs, derivations identical to the reference's), check-generated.sh on
188 grammars; dropping the substitution's DONE fails check.sh. A third postfix case in the
benchmark writes the language as Swift.apus does. Median of five,
`baseline-2026-12-02-indirect-{cnp,lazy}.tsv`:

| Case (10,029 characters) | Lazy descriptors | Lazy ms | CNP ms |
|---|---|---|---|
| Q postfix, loops | 274 | 19.9 | 33.3 |
| Q postfix, left-recursive | 266 | 19.5 | 32.7 |
| Q postfix, indirect, before the reachability fix | 10,783 | 25.2 | — |
| Q postfix, indirect | 266 | 20.1 | 33.1 |

The proposal, as written before the implementation:

`recursiveWithoutConsuming` protects fast mode from entering the same definition again at the
same input position. A direct recursive-descent reading of

```
E = E "+" T | T .
```

would call `E(0)` from `E(0)` forever, so LazyCNP sends such a call to general mode. The check is
correct and stays necessary for the full grammar language, but ordinary expression grammars hit
it far more often than their complexity warrants. Measured (section 6, *Left recursion*): the same
language with postfix expressions takes 38.5 ms left-recursive and 21.7 ms written with loops,
and on the left-recursive form lazy CNP does about CNP's work.

The goal is not to remove every zero-consumption cycle. It is to cover the common, direct and
productive form, so that most expression parsing stays on the fast path, and to keep
`recursiveWithoutConsuming` as the fallback for everything else.

### 10.1 Prior work

None of the parts is new; the combination is what this proposal adds.

- **Removing left recursion for top-down parsing** is classic: Kurki-Suonio, *On top-to-bottom
  recognition and left recursion* (CACM 9, 1966); Foster's *A syntax improving program* (The
  Computer Journal 11(1), 1968), which rewrites a grammar so that a simple top-down parser can use
  it; and the textbook transformation `A = A α | β` ⇒ `A = β A'`, `A' = α A' | ε` (Aho, Lam,
  Sethi, Ullman, *Compilers: Principles, Techniques, and Tools*, §4.3.3).
- **The transformation changes the trees**, and keeping them is what covers are for. Covers were
  defined by Gray and Harrison, *On the covering and reduction problems for context-free grammars*
  (JACM 19(4), 1972). Nijholt, *Context-Free Grammars: Covers, Normal Forms, and Parsing* (LNCS
  93, Springer, 1980), develops the theory: §5.1 takes proper grammars to non-left-recursive ones
  as a cover, §12.3 surveys transformations to LL(k), §3.2 gives the history. Nijholt, *From
  LL-regular to LL(1) grammars: transformations, covers and parsing* (RAIRO Informatique
  théorique 16(4), 1982) continues it.
- **Keeping the original trees in practice**: Bilyk, *Semantics-Preserving Transformation of
  Context-Free Grammars into LL(1) Form* (Onward! 2025), eliminates left recursion and common
  prefixes and builds, through continuation-passing parsing actions, the parse trees of the
  original grammar; it excludes empty derivations.
- **A base, then rounds that grow it**, is how packrat parsers support left recursion at run time:
  Warth, Douglass, Millstein, *Packrat parsers can support left recursion* (PEPM 2008) grow a
  seed result by re-running the rule until it stops growing. The loop below has the same shape,
  decided by prediction instead of by re-running.

What this proposal adds: the rounds run inside the caller's cluster, so the yields of the grammar
as written come out exact during the parse, written by the DONE node the factored copy already
has (section 9, item 9), with no new node kinds and no read-back afterwards.

### 10.2 The covered shape

```
E = T | E "+" T | E "-" T .
```

runs as a base followed by zero or more rounds, all in E's cluster:

```
E    = T LOOP
LOOP = FORK( END                              -- exit
           | DONE(E·) ( "+" T | "-" T ) LOOP )  -- one round
```

`DONE(E·)` is an ordinary DONE whose origins are the leading E occurrences of the recursive
alternatives. At the start of a round the grammar as written has just completed an inner E at
`cI`, and CNP on that grammar would write two yields there: E's completion `(cU, cU, cI)` and, for
each recursive alternative, the occurrence `E · "+" T` at `(cU, cU, cI)`. That is exactly what a
DONE writes. The last completion comes from the END at the exit. A separate marker per original
alternative is not needed: tinyGLL keys a completion by its nonterminal (an END stands for its
definition), and the alternative is told by the yields of its own slots.

It all works because every node of a left-recursive chain starts where E starts, which is `cU`;
the terminals and calls of a round get the left extent the grammar as written gives them. The
loop must therefore be a FORK cycle in E's cluster. A right-recursive helper nonterminal, as in
the textbook form, would get a cluster of its own, starting at the end of the base, and lose
that start.

Ambiguous grammars stay covered: for `E = E "+" E | n`, a round's tail calls E as a whole, and
the two trees of `n+n+n` are two rounds, or one round whose E reads `n+n`.

### 10.3 A deliberately conservative first version

Transform a definition only when:

1. it has at least one alternative that does not begin with itself (a base);
2. every recursive alternative begins immediately with a call of the definition itself; and
3. after that call, every recursive alternative begins with a terminal.

Condition 3 is not only a convenient proof of progress; something like it is required. A round
runs in place: one that could read nothing would come back to the same FORK at the same
position and spin forever in fast mode (bracket rounds are G¹ for the same reason). And where a
round can read nothing, as in `E = E A | b` with nullable `A`, the grammar is a cycle with
infinitely many trees, which belongs to general mode anyway. Later, FIRST with ε gives the
general test, `!tail.first.contains(ε)`, once FIRST sets exist at that point of the pipeline:
today factoring runs before prediction.

All recursive alternatives of a definition take part, or none: if one does not qualify, the
definition is left as written rather than half transformed.

### 10.4 In Factor.swift

1. Before inline and abstract, split the alternatives of an eligible definition into the bases
   and the tails of the recursive ones (what follows the leading self-call).
2. The trie builds every list to an END. Here the bases must end at LOOP instead, and every
   tail must go on at LOOP again, which makes a cycle. That needs one new kind of list item,
   "go on at this node", just as a port item ends a list in a hidden definition today.
3. LOOP is a FORK with two branches: the exit, an END of the definition, and the round, a DONE
   whose origins are the leading occurrences, followed by the trie of the tails. The bracket
   loops in `entry()` show how to build the cycle, but their rounds are calls; these must be
   inline.
4. Inlining E elsewhere still works: it happens only at leading positions, where `cU` is E's
   start. Prediction already handles cycles (it is a fixpoint).

### 10.5 What remains protected by the runtime check

Direct left recursion is not the whole problem. Indirect recursion can also return to the same
definition without consuming:

```
A = B .
B = A | "b" .
```

So can a recursive call behind a nullable prefix:

```
A = C B .
C = ε .
B = A | "b" .
```

Hidden definitions, brackets, inlined paths and FORKs can create equivalent cycles in the final
graph, so `recursiveWithoutConsuming` stays; the cover only makes it cold for the common case.
Indirect left recursion can be brought to the direct form by substitution first (Nijholt §5.1
does this for proper grammars); [done 2026-12-02, see the status above.] A static flag, `mayRecurseWithoutConsuming`, per definition of the final graph could let
definitions outside a cyclic nullable left-corner component skip the scan; it is independent of
the cover and should be measured separately.

### 10.6 Relation to cover theory and Bend

Nijholt's strongest results assume proper grammars: reduced, ε-free and cycle-free. tinyGLL
accepts more, including ε, cycles, brackets and hidden definitions, so the literature is
guidance here, not a proof. For the restricted direct case the claim is concrete: every run of
the base-and-loop graph writes the yields of the grammar as written, with the same extents, and
every tree of the grammar as written has such a run. In Bend's BNF core the loop must be a
nonterminal (`E = T N`, `N = "+" T N | ε`), which loses the start, but that is what the Joined
rules of the abstract cover already handle: they recover a step's start through another step
(`COVER.bend`). The proof should be able to reuse that machinery, beside `inline_covers` and
`abstract_covers`.

### 10.7 Validation

1. **The gain is measured already:** the postfix pair in the benchmark (section 6), 38.5 against
   21.7 ms. The cover should bring the left-recursive form close to the loop form.
2. **Exactness.** Derivations must stay identical to the reference's. Yields will differ, in dead
   wood only: the transformed parser writes the occurrence yields only when a round follows,
   CNP on the grammar as written whenever an inner E completes. So, as for the rest of the
   factoring, check.sh compares derivations with the reference, and lazy CNP with CNP exactly
   (both run on the factored copy); check-generated.sh keeps the generated parser in step.
3. **Cases:** a base only; one and several rounds; several operators sharing a prefix;
   ambiguity (`E = E "+" E | n`); failure after a partial round; E inlined into another
   definition; E inside brackets; a definition that does not qualify.
4. **Keep it only if it pays:** less promotion and less total work, without moving costs
   elsewhere.

In ApusApus, left-recursive nonterminals often carry `@left`/`@right` or precedence
annotations, which read the forest per nonterminal. They are observed nonterminals in the sense
of section 9, item 9, rule 2, and need the same care before this cover touches them.

*Proven in Bend (2026-12-03).* The loop is a cover, in three proven primitives: group the bases
(X = B), abstract the leading X of the others (X = X R), and loop (X = B L, L = R L | ε), the
last with a new map rule that finds the start of the X node a round extends through the roots
(Bend/COVER.bend, PROOF_GROUP.bend, PROOF_LOOP.bend). And the oracles may run on a factoring's
steps carried back instead of G's own (`oracle_with`, `extent_with`): every verdict depends on
G, the marks and the input, never on the set, and dead wood is dropped, so for every combination
of @left, @right, >?>, >!>, @prefer, @avoid, @longest and @shortest the chosen and selected trees
are the same. Annotated nonterminals need not be excluded from the cover for the oracles' sake;
what remains for ApusApus is that its Swift oracle reads the yields DONE writes as the Bend
oracle reads steps (a differential check, `COMPARE.bend`), and that predicate targets are still
parsed where they are probed.

## 11. Next steps

1. ~~Measure repeated fast work and loops stuck in general mode~~: done on the ApusApus test
   grammars (section 6); real-scale numbers need multi-character tokens in tinyGLL or lazy CNP
   in ApusApus.
2. Bend, section 8, items 4, 6 and 7 (6a first), after the review.
3. Only then, and agreed first, ApusApus.
