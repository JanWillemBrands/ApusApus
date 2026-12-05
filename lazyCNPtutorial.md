# LazyCNP in tinyGLL

LazyCNP is a GLL-style parsing algorithm that behaves like recursive descent while the parse is deterministic and turns into full general parsing only when sharing or branching becomes necessary.

That sentence contains the whole idea. The rest of this tutorial builds it one piece at a time.

LazyCNP stands on earlier work. It is a variant of CNP, the clustered form of GLL parsing by Scott, Johnstone and van Binsbergen (*Derivation representation using binary subtree sets*, 2019), which builds on GLL itself (Scott and Johnstone, *GLL parsing*, 2010). The idea of running deterministic stretches as plain, cheap parsing and the general machinery only where the parse splits comes from GLR, in the Elkhound parser generator (McPeak and Necula, 2004). The grammar transformations are classic as well. LazyCNP.md, section 7, says what comes from where.

We assume the CNP model: descriptors suspend paths; a cluster `(X, j)` shares every call of definition `X` at input position `j`; return edges represent waiting callers; and pops represent results already found. LazyCNP preserves those rules whenever a computation is shared. Its innovations concern how long a path can remain private before that machinery is needed.

## 1. Predict before branching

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

## 2. Fast mode: an unregistered one-caller cluster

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


## 3. A split promotes the open path

A deterministic stretch may lead to a genuine choice:

```
S = a B .
B = x | x y .
```

On input `axy`, both alternatives of `B` initially fit: one-character lookahead sees `x` for both. The parser must create two paths.

Before it splits, LazyCNP registers `B` and any private callers above it, stopping at the first already-registered cluster. In this example, `S` is already registered, so only `B` is promoted. Its private edge becomes an ordinary return edge and `B` is inserted into the global table. Branches can now be represented by descriptors exactly as in CNP.

Why promote private callers too in a deeper chain? One branch may return through a caller before another branch does. Later paths must be able to find both results, so every private caller above the split must be able to record and share its pops.

A split inside a production is represented by a `FORK`. The current path may take one viable branch immediately; the others become descriptors in the same cluster. The promotion happens before those additional paths exist, so the private-cluster invariant is never broken.

## 4. When fast mode is unsafe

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


## 5. Factoring lets deterministic work stay deterministic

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

### Why this is a cover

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

### Inlining needs an end marker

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

Inlining and left factoring are standard grammar transformations. Attaching `origins` and `DONE` turns them into a cover that preserves the user's derivations (Gray and Harrison, 1972; Nijholt, 1980). `LazyCNP.md`, section 7, gives the references.

### Removing left recursion, then covering the original grammar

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

### What `LOOP` means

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

### The complete `GrammarNode` vocabulary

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

### Hidden calls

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

### Ports

The hidden definition has several possible meanings when it finishes. Completing `x` means that the original call was `A` and parsing must continue at `c`; completing `y` means `B` and continuation `d`; completing `q` means `C` and continuation `e`.

A **port** records that result. Each exit is an ordinary `END` node carrying a small port number:

```
END 0  → return as A, continue at c
END 1  → return as B, continue at d
END 2  → return as C, continue at e
```

On return, the port selects both the correct continuation and the original call occurrence that receives the yield. Ports therefore let one shared hidden definition stand for several original calls without merging their meanings. A port is metadata on `END` and on the calling `N`; it is not a separate `GrammarNode` kind and contributes no node to the reconstructed derivation.

### Metadata and labels

Finally, three names describe relationships rather than node kinds:

- `origins` maps an executable node to the nodes in the grammar as written that receive its yields;
- a port maps one hidden-call exit to its original call and continuation;
- `LOOP` names a back edge to an existing `FORK`.

The distinction is useful: `FORK` and `DONE` are real execution nodes; hidden calls use ordinary `N` and `END`; `origins`, ports, and `LOOP` only explain how those nodes relate to the original grammar or to each other.

Factoring and LazyCNP reinforce each other: factoring postpones a split until the inputs truly differ; LazyCNP makes the shared prefix run like recursive descent.

## 6. The frontier prevents repeated private work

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


## 7. The complete algorithm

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
