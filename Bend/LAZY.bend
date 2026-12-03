import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./SUPPORT.bend as Sup

# THE LAZY PARSER (LazyCNP.md): the GLL engine with prediction, where a descriptor runs in
# place, as plain recursive descent, for as long as the grammar is deterministic: tokens are
# read without descriptors, and a nonterminal with exactly one admitted production and no
# cluster yet is called without cluster or return edge, on a list of open calls. Where two
# productions are admitted (or the call already has a cluster, or the same call is open at
# this position: left recursion), the open calls become clusters with one return edge each,
# and GLL calls the nonterminal as usual: a split.
#
# The engine is not trusted, and needs no proof of its own: what it hands out are its steps,
# checked closed by VIEW.bend. When they do not pass (an inline run that ran out of fuel, or a
# fault), the predicting parser answers instead.

# A call made in place: nonterminal x called at `start` for the caller `edge`.
type Open is Data:
  Open{x: Nat, start: Nat, edge: Gll.Edge}

# What an inline run does next. Bend has no mutual recursion, so the run is one function, and
# a decision computed at one step is handed to the next as a value.
type Next is Data:
  Item{item: Maybe<&2, Core.Sym>}           # look at the item after the dot
  Token{ok: Bool}                           # the item is a token: does it match the input?
  Call{x: Nat, only: Maybe<&2, Nat>}        # call x: in place with production p, or by GLL
  Return{ok: Bool, kc: Nat}                 # back in the caller: does the occurrence's need hold?

# ======== THE DECISION AT A CALL ========

def openAt(+x: Nat, +i: Nat, opens: +List<Open>) -> Bool:
  match opens:
    case Nil{}:
      False{}
    case Con{Open{+y, +j, e}, rest}:
      Bool.or(Bool.and(Nat.is_eq(x, y), Nat.is_eq(i, j)), openAt(x, i, rest))

def onlyOne(ds: +List<Gll.Desc>) -> Maybe<&2, Nat>:
  match ds:
    case Con{Gll.Desc{+p, d, k, i}, Nil{}}:
      Some{p}
    case _:
      None{}

def onlyIf(blocked: Bool, +ds: +List<Gll.Desc>) -> Maybe<&2, Nat>:
  match blocked:
    case True{}:
      None{}
    case False{}:
      onlyOne(ds)

# The production to run x with in place, if the call may go fast.
def only(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +i: Nat, +opens: +List<Open>, +s: Gll.GState) -> Maybe<&2, Nat>:
  onlyIf(Bool.or(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), openAt(x, i, opens)), Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i))

# ======== A SPLIT ========

def addRet(+key: Gll.CKey, +edge: Gll.Edge, s: Gll.GState) -> Gll.GState:
  match s:
    case Gll.GState{seen, todo, +cs, rs, ps, ys}:
      Gll.GState{seen, todo, View.addKey(Gll.keyIn(key, cs), key, cs), Gll.Ret{key, edge} <> rs, ps, ys}

# The open calls become what GLL would have made: a cluster with one return edge each.
def openUp(opens: +List<Open>, s: Gll.GState) -> Gll.GState:
  match opens:
    case Nil{}:
      s
    case Con{Open{+x, +start, +edge}, rest}:
      openUp(rest, addRet(Gll.CKey{x, start}, edge, s))

# ======== THE INLINE RUN ========

# Run production q from item d, inside a node that started at k, at position i. Out of fuel,
# the run stops: its steps are then incomplete, and the check refuses them.
def inline(fuel: Nat, next: Next, opens: +List<Open>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> Gll.GState:
  match fuel next opens:
    case 0n _ _:
      s
    case 1n+f Item{Some{Core.Terminal{+t}}} _:
      inline(f, Token{Core.tokIs(Core.tokAt(input, i), t)}, opens, pred, grammar, input, q, d, k, i, s)
    case 1n+f Item{Some{Core.Nonterminal{+x, need}}} +os:
      inline(f, Call{x, only(pred, grammar, input, x, i, os, s)}, os, pred, grammar, input, q, d, k, i, s)
    case 1n+f Item{None{}} Nil{}:
      Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Gll.emptyIf(d, q, k, i, s))
    case 1n+f Item{None{}} Con{Open{+x, +start, Gll.Edge{+cq, +cd, +ck}}, rest}:
      inline(f, Return{Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i), start}, rest, pred, grammar, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s))
    case 1n+f Token{True{}} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s))
    case 1n+f Token{False{}} _:
      s
    case 1n+f Call{+x, Some{+p}} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, p), 0n)}, Open{x, i, Gll.Edge{q, d, k}} <> opens, pred, grammar, input, p, 0n, i, i, s)
    case 1n+f Call{+x, None{}} _:
      Gll.call(pred, grammar, input, x, i, Gll.Edge{q, d, k}, openUp(opens, s))
    case 1n+f Return{True{}, +kc} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s))
    case 1n+f Return{False{}, kc} _:
      s

# ======== THE LOOP ========

# GLL's worklist loop, each descriptor run in place (with `depth` fuel per run).
def run(fuel: Nat, +depth: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, s: Gll.GState) -> Gll.GRun:
  match fuel s:
    case 0n _:
      Gll.OutOfFuel{s}
    case 1n+f Gll.GState{seen, Nil{}, cs, rs, ps, ys}:
      Gll.GDone{Gll.GState{seen, [], cs, rs, ps, ys}}
    case 1n+f Gll.GState{seen, Con{Gll.Desc{+q, +d, +k, +i}, rest}, cs, rs, ps, ys}:
      run(f, depth, pred, grammar, input, inline(depth, Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], pred, grammar, input, q, d, k, i, Gll.GState{seen, rest, cs, rs, ps, ys}))

def parseWith(+fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Gll.GRun:
  run(fuel, fuel, pred, grammar, input, Gll.withDescs(Gll.productionsOf(grammar, pred, Core.tokAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}))

def runSteps(r: Gll.GRun) -> +List<Core.Bsr>:
  match r:
    case Gll.GDone{s}:
      Check.stepsOf(s)
    case Gll.OutOfFuel{s}:
      Check.stepsOf(s)

# ======== THE CHECKED LAZY PARSER ========

def lazyPick(ok: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +sets: +List<+List<Maybe<&2, Nat>>>) -> Maybe<&2, +List<Core.Bsr>>:
  match ok:
    case True{}:
      View.checkWith(fuel, Gll.Allowed{sets}, grammar, start, input, runSteps(parseWith(fuel, Gll.Allowed{sets}, grammar, start, input)))
    case False{}:
      None{}

def lazyWith(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>) -> Maybe<&2, +List<Core.Bsr>>:
  lazyPick(Pr.tablesClosed(grammar, start, nulls, firsts, follows), fuel, grammar, start, input, Pr.predictSets(grammar, firsts, follows, nulls))

# The lazy parser's steps, handed out only when the tables are closed and the steps pass the check.
def checkedLazy(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  lazyWith(f, grammar, start, input, nulls, firsts, T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}]))

def orPredicted(m: Maybe<&2, +List<Core.Bsr>>, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  match m:
    case Some{+set}:
      Some{set}
    case None{}:
      Pr.predictedSteps(fuel, grammar, start, input)

# THE LAZY PARSER: the checked lazy parser, or else the predicting parser.
def lazySteps(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  +f = fuel
  orPredicted(checkedLazy(f, grammar, start, input), f, grammar, start, input)

# ======== THE WORK IT DOES ========

# The lazy parser's final state with a predictor, when it is supported (SUPPORT.bend): every fact of
# it, descriptor, cluster, return edge, pop or step, can be derived by the GLL rules.
def supportedState(fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, Gll.GState>:
  +f = fuel
  Sup.supportedPick(parseWith(f, pred, grammar, start, input), f, pred, grammar, start, input)
