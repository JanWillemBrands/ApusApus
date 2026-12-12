import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./RUN.bend as Run
import ./PRUNE.bend as Prune
import ./EXACT.bend as Exact
import ./GUARD.bend as Guard
import ./PREFER.bend as Prefer
import ./ORACLE.bend as Oracle
import ./EXTENT.bend as Extent
import ./SETS.bend as Sets
import ./LL1.bend as LL
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./SUPPORT.bend as Sup
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./BUDGET.bend as Bg
import ./COVER.bend as C
import ./NEED.bend as Nd
import ./PROOF_RUN.bend as R
import ./PROOF_NEEDS.bend as N
import ./PROOF_GROW.bend as GW
import ./PROOF_RULE.bend as Rule

# THE LAWS: every claim, and nothing else. `bend PROOF.bend` checks that each one is proven.
#
# HOW TO READ A LAW. `law name:` is followed by lines `for x: T`, one per input or assumption,
# and ends with the conclusion. Read it as: "for every x of type T, ..., the conclusion holds".
# An assumption is an input too: `for got: {f(...) == Some{set} : ...}` means "suppose f handed
# out the answer `set`". `{a == b : T}` says that a equals b; `{c == True{} : Bool}` says that
# the check c holds. A conclusion `Empty` means the assumptions cannot all hold at once.
#
# THE WORDS. A grammar is a list of productions on the BNF core (CORE.bend); a grammar as
# written means its translation to the core (EBNF.bend). A parse tree reads the whole input
# from the start symbol. A step (`Bsr`) is one link of a tree: "production q, after its first
# d items, reads the input from i to j, its last item from k". The exact set of an input is
# the set of steps of all its parse trees. Fuel bounds how long an algorithm may run; the
# descriptor universe (`Run.univ`) is every parser task the grammar and input allow, so its
# size is a bound that never runs out. The parsers and oracles themselves are not trusted:
# what they hand out has passed a check.
#
# WHAT A LAW PROMISES. Most laws say what an answer means ("whenever `exactSteps` hands out a
# set, ..."); the answer laws (below) say that an answer always comes, with the fuel given.
# Both are about the algorithm itself: no algorithm falls back on another, and an answer law
# is proven from the algorithm's own run, never from a check. A meaning law alone says nothing
# when the check fails; an algorithm whose answer law is not proven yet says so in its heading
# (CONDITIONAL), and the law names the runtime check it rests on.
# Four statements use a small predicate from a proof file: `R.isAnswer` and `N.isSteps` (an
# answer came), `GW.tableSize` (the size of the LL(1) tables) and `Rule.FullAt` (a node over
# all the tokens).

# ======== THE EXACT SET ========

# THE CHECKED PARSER MISSES NOTHING. Whenever the checked GLL parser hands out a set of steps,
# every step of every parse tree of the input is in it.
law gll_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Check.checkedSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# PRUNING KEEPS EVERY TREE STEP. Whenever the pruned parser hands out a set of steps, every
# step of every parse tree of the input is in it.
law prune_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Prune.prunedSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# THE EXACT PARSER IS EXACT. Whenever `exactSteps` hands out a set, it holds the steps of the
# parse trees of the input, and nothing else.
law gll_bsr_exact:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Exact.exactSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.IsExact(grammar, start, input, set)

# TREES FROM THE EXACT SET SPELL THE INPUT. A tree that fits the start symbol, uses only steps
# of the exact set and has as many leaves as the input has tokens, has exactly the input as
# its leaves. So whatever tree an oracle picks from the set is a parse tree.
law exact_trees_spell:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Exact.exactSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  for +tree: Core.Tree
  for +fitting: {Core.fits([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}]) == True{} : Bool}
  for +inSet: {Core.allIn(Core.steps([tree], 0n), set) == True{} : Bool}
  for +long: {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat}
  {Core.leaves([tree]) == input : +List<Nat>}

# ======== THE PHASES ========

# THE ORACLE KEEPS EXACTLY THE CHOSEN TREES (phases 1 and 2). Whenever the oracle hands out a
# set, a parse tree uses only steps of that set exactly when it is chosen: every one of its
# steps keeps the lookahead, @left and @right rules it decides (GUARD.bend), and none
# completes a node beaten by @prefer or @avoid (PREFER.bend).
law oracle_exact:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Oracle.oracleSteps(fuel, grammar, gmarks, rmarks, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Oracle.EmbedsChosen(grammar, gmarks, rmarks, start, input, set)

# THE MARKS SELECT EXACTLY THE SELECTED TREES (phase 3). Whenever the selecting oracle hands
# out a set, a parse tree uses only steps of that set exactly when it is chosen and no step
# of it loses to a longer (@longest) or shorter (@shortest) reading (EXTENT.bend).
law extent_exact:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +emarks: +List<Extent.ExtentMark>
  for +start: Nat
  for +input: +List<Nat>
  for +set3: +List<Core.Bsr>
  for +got: {Extent.selectedSteps(fuel, grammar, gmarks, rmarks, emarks, start, input) == Some{set3} : Maybe<&2, +List<Core.Bsr>>}
  Extent.EmbedsSelected(grammar, gmarks, rmarks, emarks, start, input, set3)

# NO RIVAL COMES BACK TO ITS OWN CHOICE. On a grammar without a preference cycle
# (PREFER.bend, `noPreferenceCycle`): when production m outranks production q, children for
# m never hold a node of m's own nonterminal over all their tokens. So a rival can never be
# "the same choice again".
law no_self_rival:
  for +grammar: +List<Core.Production>
  for +marks: +List<Prefer.RankMark>
  for +q: Nat
  for +m: Nat
  for +ch: +List<Core.Tree>
  for +real: {Core.lhsIs(grammar, q, Gll.lhsOf(grammar, q)) == True{} : Bool}
  for +o: {Prefer.outranking(grammar, marks, q, m) == True{} : Bool}
  for +wf: {Prefer.noPreferenceCycle(grammar, marks) == True{} : Bool}
  for +fit: {Core.fits(ch, grammar, Core.rhsOf(grammar, m)) == True{} : Bool}
  for full: Rule.FullAt(grammar, ch, List.length(&2, Nat, Core.leaves(ch)), Gll.lhsOf(grammar, m))
  Empty

# ======== THE WORK ========

# THE ENGINE WRITES EVERY STEP ONCE. GLL.bend adds a step without looking for it, and no run,
# with any predictor and any fuel, writes a step twice: each step is written while its
# source descriptor is processed, or once per new pop and return edge (PROOF_ONCE.bend).
law gll_writes_once:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {Core.once(Check.stepsOf(Gll.stateOf(Gll.parseWith(fuel, pred, grammar, start, input)))) == True{} : Bool}

# ======== THE TWIN ANSWERS ========

# THE CHECKED PARSER ALWAYS ANSWERS. With fuel 1 + the size of the descriptor universe, the
# checked parser (with or without prediction) hands out its steps.
law checked_always_answers:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Check.runCheckedWith(pred, Gll.parseWith(1n+List.length(&2, Gll.Desc, Run.univ(grammar, input)), pred, grammar, start, input), grammar, start, input)) == True{} : Bool}

# THE EXACT PARSER ALWAYS ANSWERS. With fuel 1 + twice the size of the descriptor universe,
# `exactSteps` hands out its steps.
law exact_parser_answers:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {N.isSteps(Exact.exactSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), grammar, start, input)) == True{} : Bool}

# THE PREDICTING PARSER ALWAYS ANSWERS. With fuel 1 + the size of the descriptor universe +
# the size of the LL(1) tables, `predictedSteps` hands out its steps.
law predicted_parser_answers:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Pr.predictedSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), GW.tableSize(grammar, start)), grammar, start, input)) == True{} : Bool}

# THE ORACLE ALWAYS ANSWERS. With fuel 1 + twice the size of the descriptor universe,
# `oracleSteps` hands out its set, whatever the grammar, marks and input.
law oracle_answers:
  for +grammar: +List<Core.Production>
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Oracle.oracleSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), grammar, gmarks, rmarks, start, input)) == True{} : Bool}

# THE CHOSEN SET ALWAYS COMES. With the same fuel, `chosenSteps` (the oracle's set without
# dead wood) hands out its set.
law chosen_answers:
  for +grammar: +List<Core.Production>
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Extent.chosenSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), grammar, gmarks, rmarks, start, input)) == True{} : Bool}

# THE SELECTING ORACLE ALWAYS ANSWERS. With the same fuel, `selectedSteps` hands out its set.
law extent_answers:
  for +grammar: +List<Core.Production>
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +emarks: +List<Extent.ExtentMark>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Extent.selectedSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), grammar, gmarks, rmarks, emarks, start, input)) == True{} : Bool}

# ======== LL(1) AND PREDICTION ========

# PREDICTION MISSES NOTHING. Whenever the predicting parser (it starts only the productions
# the next token allows) hands out a set of steps, every step of every parse tree is in it.
law predict_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Pr.predictedSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# PREDICTION ONLY SAVES WORK (CONDITIONAL). When the plain parser ends in a closed state and a
# parser with any prediction ends in a supported state (every fact in it is needed,
# SUPPORT.bend), every fact of the second run is also in the first: prediction adds no task,
# step or edge. Rests on the runtime support check `Sup.supportedState`: that the predicting
# run is always supported is not proven.
law predict_saves_work:
  for fuelPlain: Nat
  for fuelOther: Nat
  for +pr: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +plain: Gll.GState
  for +other: Gll.GState
  for +gotPlain: {Sup.closedState(fuelPlain, grammar, start, input) == Some{plain} : Maybe<&2, Gll.GState>}
  for +gotOther: {Sup.supportedState(fuelOther, pr, grammar, start, input) == Some{other} : Maybe<&2, Gll.GState>}
  {Sup.factsWithin(Sup.factsOf(other), plain) == True{} : Bool}

# AN LL(1) GRAMMAR LEAVES NO DEAD WOOD (CONDITIONAL). When the input has a parse tree and the
# LL(1) parser (PREDICT.bend, `ll1Steps`) hands out a set of steps, that set is exact: the steps
# of the parse trees and nothing else. Rests on `ll1Steps`' runtime support check: that it
# always answers on an LL(1) grammar is not proven.
law ll1_no_dead_wood:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +tree: Core.Tree
  for pt: Core.ParseTree(grammar, start, input, tree)
  for +got: {Pr.ll1Steps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.IsExact(grammar, start, input, set)

# THE LL(1) CHECK IS SOUND. When the check on the FIRST/FOLLOW tables finds no conflict, the
# grammar is LL(1): no two productions of one nonterminal can begin with the same next token.
law tables_ll1_sound:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +ok: {T.ll1ByTables(fuel, grammar, start) == True{} : Bool}
  LL.LL1(grammar, start)

# AN LL(1) GRAMMAR IS UNAMBIGUOUS. Two parse trees of the same input are the same tree.
law ll1_unambiguous:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +tree1: Core.Tree
  for +tree2: Core.Tree
  for ll1: LL.LL1(grammar, start)
  for +rr1: {Core.reads([tree1], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +rl1: {List.length(&2, Nat, Core.leaves([tree1])) == List.length(&2, Nat, input) : Nat}
  for +rr2: {Core.reads([tree2], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +rl2: {List.length(&2, Nat, Core.leaves([tree2])) == List.length(&2, Nat, input) : Nat}
  {tree1 == tree2 : Core.Tree}

# LL(1) AT ONE NONTERMINAL DECIDES IT. Where the grammar is LL(1) at x, two parse trees (of
# any inputs) with a node of x at the same position and the same next token use the same
# production of x there. So a parser may decide x by one token, even where the rest of the
# grammar is not LL(1).
law ll1_at:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input1: +List<Nat>
  for +input2: +List<Nat>
  for +tree1: Core.Tree
  for +tree2: Core.Tree
  for +x: Nat
  for +q1: Nat
  for +q2: Nat
  for +k: Nat
  for ll1: LL.LL1At(grammar, start, x)
  for +rr1: {Core.reads([tree1], grammar, [Core.Nonterminal{start, Core.Anything{}}], input1, 0n) == True{} : Bool}
  for +rl1: {List.length(&2, Nat, Core.leaves([tree1])) == List.length(&2, Nat, input1) : Nat}
  for +rr2: {Core.reads([tree2], grammar, [Core.Nonterminal{start, Core.Anything{}}], input2, 0n) == True{} : Bool}
  for +rl2: {List.length(&2, Nat, Core.leaves([tree2])) == List.length(&2, Nat, input2) : Nat}
  for +l1: {Core.lhsIs(grammar, q1, x) == True{} : Bool}
  for +l2: {Core.lhsIs(grammar, q2, x) == True{} : Bool}
  for n1: LL.NodeAt(grammar, input1, tree1, q1, k)
  for n2: LL.NodeAt(grammar, input2, tree2, q2, k)
  for +same: {Core.tokAt(input1, k) == Core.tokAt(input2, k) : Maybe<&2, Nat>}
  {q1 == q2 : Nat}

# THE LL(1) CHECK AT ONE NONTERMINAL IS SOUND. When the check finds no conflict among x's
# productions, the grammar is LL(1) at x, whatever the rest of the grammar does.
law tables_ll1_at:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +ok: {T.ll1AtByTables(fuel, grammar, start, x) == True{} : Bool}
  LL.LL1At(grammar, start, x)

# PREDICTION STARTS AT MOST ONE PRODUCTION OF x. When x passes that check, the predicting
# parser admits no two different productions of x for the same next token.
law seeds_one_at:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +q1: Nat
  for +q2: Nat
  for +tok: Maybe<&2, Nat>
  for +ok: {T.ll1AtByTables(fuel, grammar, start, x) == True{} : Bool}
  for +neq: {Nat.is_eq(q1, q2) == False{} : Bool}
  for +l1: {Core.lhsIs(grammar, q1, x) == True{} : Bool}
  for +l2: {Core.lhsIs(grammar, q2, x) == True{} : Bool}
  for +a1: {Gll.admits(Gll.Allowed{Pr.predictSets(grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), T.growFollows(fuel, grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), Sets.growNulls(fuel, grammar, []), [T.FollowFact{start, None{}}]), Sets.growNulls(fuel, grammar, []))}, q1, tok) == True{} : Bool}
  for +a2: {Gll.admits(Gll.Allowed{Pr.predictSets(grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), T.growFollows(fuel, grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), Sets.growNulls(fuel, grammar, []), [T.FollowFact{start, None{}}]), Sets.growNulls(fuel, grammar, []))}, q2, tok) == True{} : Bool}
  Empty

# ======== STEPS AND THE LAZY PARSER ========

# A CLOSED SET OF STEPS MISSES NOTHING. The steps imply a GLL state (VIEW.bend): descriptors,
# clusters, return edges and pops read off the steps. Whenever that state passes the
# closedness check, every step of every parse tree is in the steps, whichever algorithm
# computed them.
law steps_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {View.checkedSteps(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# THE LAZY PARSER IS COMPLETE. Whenever lazy CNP (LAZY.bend: GLL with a predictor, run in
# place where the grammar is deterministic) finishes, every step of every parse tree the
# predictor admits is in its state. Proven from the run itself (a ghost log of the run, LAZY_LOG.bend,
# keeps an invariant; PROOF_LAZY_INV.bend): no step check, no fallback.
law lazy_complete:
  for tree: Core.Tree
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +t: Gll.GState
  for +e: {Lz.parseWith(fuel, pred, g, start, input) == Gll.GDone{t} : Gll.GRun}
  for +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool}
  {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(t)) == True{} : Bool}

# THE LAZY PARSER MISSES NOTHING. Whenever the lazy parser (the LL(1) tables, then lazy CNP with
# them) hands out a set of steps, every step of every parse tree is in it. No step check: the
# set is the finished run's steps, and `lazy_complete` covers them.
law lazy_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Lz.lazySteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# THE LAZY PARSER ALWAYS FINISHES, within a budget polynomial in the grammar and the input: with
# fuel 1 + |univ| for the loop (each descriptor once) and `depthBound` for every run in place
# (3 + 3R + (3R + 3)·|G|·(n + 1) steps, R the longest right side), it is never cut short and
# never runs out. The empty stamp makes this hold; without it a chain of nullable calls runs in
# place exponentially often.
law lazy_finishes:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hu: {Nat.is_le(1n+List.length(&2, Gll.Desc, Run.univ(g, input)), fuel) == True{} : Bool}
  for +hd: {Nat.is_le(Bg.depthBound(g, input), fuel) == True{} : Bool}
  {Bg.isDone(Lz.parseWith(fuel, pred, g, start, input)) == True{} : Bool}

# THE LAZY PARSER ALWAYS ANSWERS. With fuel for the loop (1 + |univ|), for every run in place
# (`depthBound`) and for the LL(1) tables (1 + their size), `lazySteps` hands out its steps.
law lazy_parser_answers:
  for +fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hu: {Nat.is_le(1n+List.length(&2, Gll.Desc, Run.univ(grammar, input)), fuel) == True{} : Bool}
  for +hd: {Nat.is_le(Bg.depthBound(grammar, input), fuel) == True{} : Bool}
  for +ht: {Nat.is_le(1n+GW.tableSize(grammar, start), fuel) == True{} : Bool}
  {R.isAnswer(Lz.lazySteps(fuel, grammar, start, input)) == True{} : Bool}

# THE LAZY PARSER SAVES WORK (CONDITIONAL). When the plain engine ends in a closed state and the
# lazy parser, with any predictor, ends in a supported state (every fact in it is needed,
# SUPPORT.bend), every fact of the lazy parser's state is in the plain one: the lazy parser adds
# no task, cluster, edge, pop or step. Rests on the runtime support check `Lz.supportedState`:
# that the lazy run is always supported is not proven.
law lazy_saves_work:
  for fuelPlain: Nat
  for fuelOther: Nat
  for +pr: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +plain: Gll.GState
  for +other: Gll.GState
  for +gotPlain: {Sup.closedState(fuelPlain, grammar, start, input) == Some{plain} : Maybe<&2, Gll.GState>}
  for +gotOther: {Lz.supportedState(fuelOther, pr, grammar, start, input) == Some{other} : Maybe<&2, Gll.GState>}
  {Sup.factsWithin(Sup.factsOf(other), plain) == True{} : Bool}

# ======== COVERS ========

# COVERS COMPOSE. F₁ covers G through chain c₁ and F₂ covers F₁ through c₂ (COVER.bend: every
# parse tree of the first grammar has a parse tree of the second whose steps, carried back,
# include its steps): then F₂ covers G through c₁ followed by c₂.
law covers_chain:
  for +g: +List<Core.Production>
  for +start: Nat
  for +f1: +List<Core.Production>
  for +s1: Nat
  for +f2: +List<Core.Production>
  for +s2: Nat
  for +c1: +List<C.StepMap>
  for +c2: +List<C.StepMap>
  for cov1: C.Covers(g, start, f1, s1, c1)
  for cov2: C.Covers(f1, s1, f2, s2, c2)
  C.Covers(g, start, f2, s2, List.append(&2, C.StepMap, c1, c2))

# A COVER CARRIES EVERY PARSE STEP BACK. When a set has every step of every parse tree of F, and
# F covers G, the set carried back has every step of every parse tree of G.
law cover_every_parse_step:
  for +g: +List<Core.Production>
  for +start: Nat
  for +f: +List<Core.Production>
  for +startF: Nat
  for +chain: +List<C.StepMap>
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for cover: C.Covers(g, start, f, startF, chain)
  for every: C.EveryTreeIn(f, startF, input, set)
  Core.EveryParseStep(g, start, input, C.liftChain(chain, set))

# THE LAZY PARSER ON A COVER MISSES NOTHING OF THE GRAMMAR AS WRITTEN. Run on F, which covers
# G, its steps carried back have every step of every parse tree of G.
law lazy_cover_every_parse_step:
  for fuel: Nat
  for +g: +List<Core.Production>
  for +start: Nat
  for +f: +List<Core.Production>
  for +startF: Nat
  for +chain: +List<C.StepMap>
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for cover: C.Covers(g, start, f, startF, chain)
  for +got: {Lz.lazySteps(fuel, f, startF, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(g, start, input, C.liftChain(chain, set))

# INLINE IS A COVER. For production p, X = Y γ (Y read with need Anything, Y ≠ X), and a dead
# nonterminal that is neither X nor Y, the grammar `inline` makes (p killed, then one new
# production X = β γ for each production Y = β) covers G through the inline's map.
law inline_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  for +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool}
  for +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool}
  for +ndy: {Nat.is_eq(dead, y) == False{} : Bool}
  C.Covers(g, start, C.inlined(g, p, y, gamma, dead), start,
    [C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}])

# INLINE RETURNS THAT GRAMMAR AND MAP, when production p is X = Y γ.
law inline_is:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  {C.inline(g, p, dead) == (C.inlined(g, p, y, gamma, dead),
     C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}) : +List<Core.Production> & C.StepMap}

# ABSTRACT IS A COVER. For productions p0 rest of X whose first 1 + a0 items are those of p0 (α),
# the grammar `abstract` makes (p0 rest killed, X = α N at |G|, N = γ for the t-th of them at
# |G| + 1 + t) covers G through the abstract's map: steps over α by Same, steps over γ by
# Joined. N and dead need not be fresh.
law abstract_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a0: Nat
  for +n: Nat
  for +dead: Nat
  for +hs: {C.shares(p0 <> rest, g, x, 1n+a0, C.takeN(1n+a0, Core.rhsOf(g, p0))) == True{} : Bool}
  for +hal: {List.length(&2, Core.Sym, C.takeN(1n+a0, Core.rhsOf(g, p0))) == 1n+a0 : Nat}
  C.Covers(g, start, C.abstracted(g, x, p0, rest, 1n+a0, n, dead), start,
    [C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, 1n+a0, List.length(&2, Core.Production, g), 0n)}])

# ABSTRACT RETURNS THAT GRAMMAR AND MAP.
law abstract_is:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  {C.abstract(g, x, p0 <> rest, a, n, dead) == (C.abstracted(g, x, p0, rest, a, n, dead),
     C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, a, List.length(&2, Core.Production, g), 0n)}) : +List<Core.Production> & C.StepMap}


# GROUP IS A COVER. For productions p0 rest of X, the grammar `group` makes (X = B, B = the
# right sides) covers G through the group's map. B and dead need not be fresh.
law group_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +b: Nat
  for +dead: Nat
  for +hs: {C.shares(p0 <> rest, g, x, 0n, []) == True{} : Bool}
  C.Covers(g, start, C.abstracted(g, x, p0, rest, 0n, b, dead), start, [C.StepMap{List.length(&2, Core.Production, g), C.groupRules(p0 <> rest, g, List.length(&2, Core.Production, g), 0n)}])

# LOOP IS A COVER. For X = B and X = X R, X's only productions, with every production of R
# starting with a terminal, the grammar `loop` makes (X = B L, L = R L | ε) covers G through the
# loop's map: a round's steps find the start of the X node it extends through the roots.
law loop_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}
  C.Covers(g, start, C.grammarPart(C.loop(g, x, pb, pr, l, dead)), start, [C.mapPart(C.loop(g, x, pb, pr, l, dead))])

# A FACTORING IS A COVER. The primitives of a factoring (COVER.bend, `Prim`), each admitted by
# its check on the grammar it is applied to (`okPrims`), make a grammar that covers G through
# their maps.
law factor_covers:
  for prims: +List<C.Prim>
  for +g: +List<Core.Production>
  for +start: Nat
  for +ok: {C.okPrims(prims, g) == True{} : Bool}
  C.Covers(g, start, C.grammarOf(prims, g), start, C.chainOf(prims, g))

# ======== THE PHASES THROUGH A FACTORING ========
#
# The oracles of G may filter the steps of a factoring of G, carried back, instead of G's own
# (ORACLE.bend, `Source`). The set carried back may hold steps no parse tree of G uses; a verdict
# depends on G, the marks and the input, never on the set, and dead wood is dropped, so they
# keep and select exactly the same trees, for every combination of marks.

# THE ORACLE ON ANY SOURCE KEEPS EXACTLY THE CHOSEN TREES (phases 1 and 2), by the marks as
# written on G.
law oracle_with:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +source: Oracle.Source
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Oracle.oracleWith(fuel, grammar, source, gmarks, rmarks, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Oracle.EmbedsChosen(grammar, gmarks, rmarks, start, input, set)

# THE MARKS SELECT EXACTLY THE SELECTED TREES FROM ANY SOURCE (phase 3).
law extent_with:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +source: Oracle.Source
  for +gmarks: +List<Guard.GuardMark>
  for +rmarks: +List<Prefer.RankMark>
  for +emarks: +List<Extent.ExtentMark>
  for +start: Nat
  for +input: +List<Nat>
  for +set3: +List<Core.Bsr>
  for +got: {Extent.selectedWith(fuel, grammar, source, gmarks, rmarks, emarks, start, input) == Some{set3} : Maybe<&2, +List<Core.Bsr>>}
  Extent.EmbedsSelected(grammar, gmarks, rmarks, emarks, start, input, set3)

# ======== SEEDING BY NEED ========

# A SET OF STEPS THAT PASSES THE CHECK BY NEED HAS EVERY STEP OF EVERY PARSE TREE. The check asks
# each call's seeds by its caller's need (NEED.bend): a caller that must read something only the
# productions whose FIRST holds the next token. However the steps were computed (tinyGLL,
# ApusApus, the engine seeding by need), when they pass it, no step of a parse tree is missing.
law need_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {Nd.checkByTables(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# TWO TOKENS OF LOOKAHEAD, AS APUSAPUS PREDICTS. The same with the LL(2) predictor of
# TABLES2.bend: a production is started only when the next two tokens can begin it, and a caller
# is resumed only when the two tokens after the callee can continue it. With closed LL(1) and
# LL(2) tables, a set of steps that passes it misses no step of a parse tree.
law need2_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {Nd.checkByTables2(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)
