# LazyCNP in tinyGLL

<style>
@media print {
  @page { size: A4; margin: 15mm 17mm 16mm; }
  body { font-size: 9.5pt; line-height: 1.28; }
  h1 { font-size: 20pt; margin: 0 0 10pt; }
  h2 { font-size: 13pt; margin: 12pt 0 5pt; break-after: avoid-page; }
  p, li { orphans: 3; widows: 3; }
  pre, table, blockquote { break-inside: avoid-page; }
  pre { font-size: 8.25pt; line-height: 1.2; }
  code { overflow-wrap: anywhere; }
  pre code { overflow-wrap: normal; }
  .print-page-break { break-before: page; page-break-before: always; }
}
</style>

LazyCNP is a GLL-style parsing algorithm that behaves like recursive descent while the parse is deterministic and turns into full general parsing only when sharing or branching becomes necessary.

That sentence contains the whole idea. The rest of this tutorial builds it one piece at a time.

LazyCNP stands on earlier work. It is a variant of CNP, the clustered form of GLL parsing by Scott, Johnstone and van Binsbergen (*Derivation representation using binary subtree sets*, 2019), which builds on GLL itself (Scott and Johnstone, *GLL parsing*, 2010). The idea of running deterministic stretches as plain, cheap parsing and the general machinery only where the parse splits comes from GLR, in the Elkhound parser generator (McPeak and Necula, 2004). The grammar transformations are classic as well. LazyCNP.md, section 7, says what comes from where.

We assume a grammar written as productions such as:

```
S = A "!" .
A = "a" A | "b" .
```

A **slot** is a position in a production, written with a dot:

```
A = "a" · A
```

Input positions are numbered between characters. For `aab!`, position 0 is before the first `a`, position 3 is before `!`, and position 4 is the end.

## 1. The baseline: paths, descriptors, and clusters

A recursive-descent parser has one current instruction, one call stack, and one input position. That works well when each decision has one answer. A general parser must keep several possible computations alive.

GLL represents a suspended computation with a **descriptor**:

```
(slot, cluster, input position)
```

The slot says what to do next. The input position says where. The cluster represents the current nonterminal call and replaces the relevant part of an ordinary call stack.

In tinyGLL, a cluster is identified by:

```
(nonterminal definition, start position)
```

Thus every attempt to parse `A` starting at position 0 belongs to the same cluster `(A, 0)`, even if several callers reach it.

A cluster stores two kinds of links:

- a **return edge** for each caller waiting for the result;
- a **pop** for each result already found, consisting of an end position and a return port.

When a new result appears, it is sent to all existing return edges. When a new return edge appears, all existing pops are sent to it. This symmetric rule is crucial: caller and result may arrive in either order.

Consider:

```
S = A "x" | A "y" .
A = "a" .
```

on input `ay`. Both alternatives call `A` at position 0. General CNP creates one cluster `(A, 0)`, attaches both return edges, parses `A` once, records the pop at position 1, and resumes both callers. The `"x"` path dies; the `"y"` path succeeds.

This is the source of GLL's power: computations are shared, recursion terminates through memoization, and ambiguity is preserved. It also has a cost. Plain CNP creates a registered cluster at every call and normally starts alternatives with descriptors, even along a completely deterministic parse.

<div class="print-page-break"></div>

## 2. First improvement: predict before branching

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
Value = "t" "r" "u" "e"
      | "f" "a" "l" "s" "e" .
```

With next input `t`, only the first alternative is viable. There is no reason to schedule both alternatives and discover the failure afterward.

Prediction removes dead work, but plain CNP still creates `(Value, j)`, registers it globally, creates its return edge, and schedules a descriptor. LazyCNP asks a stronger question:

> If exactly one alternative fits, and nobody can share this call, why not run it immediately?

## 3. Fast mode: an unregistered one-caller cluster

Suppose the parser reaches a call of `Value` at position `j`, and prediction finds exactly one viable alternative. LazyCNP makes a cluster, but does **not** put it in the global cluster table. It stores only its one return edge, the **private edge**, and continues with the selected alternative in the current loop.

Conceptually:

```
ordinary CNP:
    register (Value, j)
    add caller edge
    enqueue descriptor for the viable alternative
    later dequeue it

LazyCNP fast mode:
    make private (Value, j) with its private edge = caller edge
    jump directly to the viable alternative
```

When the private cluster finishes, it needs no pop table. No other computation can refer to it, so the result returns directly through its private edge, and the caller continues in place.

For:

```
S = A "!" .
A = "a" A | "b" .
```

on `aab!`, lookahead chooses `"a" A` twice and then `"b"`. The execution resembles ordinary recursive descent:

```
S(0) → A(0) → A(1) → A(2) → return → return → return → "!"
```

Yet the private clusters retain enough structure to become general GLL clusters if a split is discovered below them.

The invariant is:

> An unregistered cluster belongs to the current path alone.

That invariant justifies direct calls and returns. Preserving it is the heart of LazyCNP.

<div class="print-page-break"></div>

## 4. A split promotes the open path

A deterministic stretch may lead to a genuine choice:

```
S = A "!" .
A = "a" B .
B = "x" | "x" "y" .
```

On input `axy!`, both alternatives of `B` initially fit: one-character lookahead sees `x` for both. The parser must create two paths.

Before it does so, LazyCNP **registers the entire chain of open private clusters**: `B`, `A`, and any other unregistered callers up to the first already-registered cluster. Each private edge becomes an ordinary return edge. The clusters are inserted into the global table. Branches can now be represented by descriptors exactly as in CNP.

Why promote the whole path rather than only `B`? One branch may return through `A` before the other. Later callers must be able to find both results. That requires `A` to record pops and share them, too.

After promotion, nothing special remains about those clusters. The ordinary rules apply:

1. A descriptor starts a path.
2. A call finds or creates the cluster `(X, j)`.
3. Its return edge is inserted once.
4. Existing pops immediately resume the new edge.
5. Viable alternatives are scheduled once.
6. A return records its pop once and resumes every edge.

A split inside a production is represented by a `FORK`. The current path may take one viable branch immediately; the others become descriptors in the same cluster. The promotion happens before those additional paths exist, so the private-cluster invariant is never broken.

## 5. Calls that must use general mode

Fast mode is allowed only if all of these conditions hold:

1. Exactly one alternative is viable.
2. No registered cluster already exists for `(X, j)`.
3. The same call is not already open at the same position.
4. The call lies beyond the path's prior frontier, explained shortly.

If a registered `(X, j)` exists, using it is essential: its callers and results are the sharing mechanism.

The open-call check handles left recursion:

```
E = E "+" N | N .
N = "n" .
```

Trying `E` at position 0 leads back to `E` at position 0 before consuming input. Recursive descent would recurse forever. LazyCNP notices that `(E, 0)` is already open, promotes the path, and lets the descriptor/cluster machinery reach the fixed point.

In practice this grammar never gets that far: factoring (section 6) first rewrites direct left recursion as a loop, the classic removal of left recursion kept as a cover, so `E` runs as `N` followed by rounds of `"+" N`, all in `E`'s cluster, and stays in fast mode. The open-call check remains for the cases the rewrite does not cover, such as indirect left recursion.

Nullable calls need similar care. tinyGLL attaches a **need** to a call:

- **anything**: it may consume zero or more characters;
- **something**: it must consume at least one;
- **nothing**: it must consume zero.

These needs make EBNF loops safe. A repeated body is called with “something,” preventing an empty body from producing infinitely many empty rounds. A return is resumed only if its consumed span satisfies the edge's need.

<div class="print-page-break"></div>

## 6. Factoring lets deterministic work stay deterministic

One-character prediction cannot distinguish alternatives with the same prefix:

```
Command = "i" "f" Expr
        | "i" "d" Expr .
```

Without factoring, both alternatives fit on `i`, so the parser splits too early. tinyGLL therefore runs the engines on a **factored cover** of the grammar:

```
Command = "i" FORK(
              "f" Expr
            | "d" Expr
          ) .
```

The shared `i` is consumed once. At the `FORK`, the next character selects one branch, so LazyCNP can remain in fast mode.

The cover is built using two grammar-preserving ideas:

- **inline** a leading nonterminal when that exposes a shared prefix;
- **abstract** shared beginnings into a common path ending in a `FORK`.

A `DONE(X)` marker records where an inlined nonterminal finishes, so the parser can still produce the yields of the grammar as written. Every factored node carries its original nodes. Factoring is therefore an execution optimization, not a change to the user's grammar or resulting derivations. Both steps are textbook grammar transformations, left factoring and the substitution of leading nonterminals; keeping the original trees through such transformations is the classic notion of a grammar *cover* (Gray and Harrison, 1972; Nijholt, 1980). LazyCNP.md, section 7, gives the references.

EBNF brackets are also expressed in the cover with calls and forks. Schematically:

```
[ G ]   → FORK(G¹ | skip)
{ G }   → FORK(G¹ then loop | skip)
< G >   → FORK(G⁰ | G¹ then loop)
```

Here `G¹` means “G must consume something” and `G⁰` means “G must consume nothing.” The engine consequently needs only terminals, empty steps, calls, `FORK`, `DONE`, and definition ends.

Factoring and LazyCNP reinforce each other: factoring postpones a split until the inputs truly differ; LazyCNP makes the shared prefix run like recursive descent.

## 7. The frontier prevents repeated private work

Delayed registration has a danger. Suppose one path privately parses a long call `E` at position `j`. A later path reaches the same `(E, j)). Because the first cluster was never registered, the second path cannot find it and might parse all of `E` again.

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

The **watermark** is a smaller optimization. It is the greatest start position of any registered cluster. Beyond it, no registered cluster can exist, so the parser skips the global-table lookup. The watermark improves constants; unlike the frontier, it is not needed for the complexity bound.

<div class="print-page-break"></div>

## 8. The complete algorithm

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
