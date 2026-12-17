import Base
import ../CORE.bend as Core
import ../GLL.bend as Gll
import ../CHECK.bend as Check
import ../RUN.bend as Run
import ../SUPPORT.bend as Sup
import ../LAZY.bend as Lz
import ../BUDGET.bend as Bg
import ../COVER.bend as C
import ../PROOF_RUN.bend as R
import ../PROOF_GROW.bend as GW

# THE LAWS OF LAZY CNP WITH THE FRONTIER: LAZY.bend (tinyGLL's lazy CNP). Read them as
# ../LAWS.bend says; that file holds the laws every parser shares (the exact set, the oracles,
# LL(1) grammars, the checks and the covers). Predicates from proof files: `R.isAnswer` (an
# answer came), `GW.tableSize` (the size of the LL(1) tables).

# ======== STEPS AND THE LAZY PARSER ========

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
