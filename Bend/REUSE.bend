import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./SUPPORT.bend as Sup

# LAZY CNP WITH THE GATE AND REUSE (ApusApus's engine, LazyCNP.md): the GLL engine with
# prediction, where a descriptor runs in place, as plain recursive descent, for as long as the
# grammar is deterministic: tokens are read without descriptors, and a nonterminal with exactly
# one admitted production is called without cluster or return edge, on a list of open calls.
# Where two productions are admitted (or the call has a cluster, or the same call is open at
# this position: left recursion), the open calls become clusters with one return edge each, and
# GLL calls the nonterminal as usual: a split.
#
# The gate and reuse: every call run in place leaves a stamp with its outcome, where it returned
# or that it died. A later call there, on any path, goes on where the stamp says (or ends), and
# nothing is parsed again: the run was deterministic and its prediction did not depend on the
# caller. Paths run one after another, so when a path starts, each call an earlier path ran in
# place is stamped or has become a cluster; this is ApusApus's per-call gate (`fastOwner`) and
# `reuse`, without tinyGLL's frontier.
#
# The claim: a path that returns in place into a registered caller claims the descriptor it
# continues with, and a path that finds it claimed ends, as GLL's descriptor set would end it.
# Without it, two paths that return from different calls to the same slot and position parse
# the rest of the caller twice (3 of BendCheck's 344 cases wrote a step twice).

# A call made in place: nonterminal x called at `start` for the caller `edge`.
type Open is Data:
  Open{x: Nat, start: Nat, edge: Gll.Edge}

# What an inline run does next. Bend has no mutual recursion, so the run is one function, and
# a decision computed at one step is handed to the next as a value.
type Next is Data:
  Item{item: Maybe<&2, Core.Sym>}           # look at the item after the dot
  Token{ok: Bool}                           # the item is a token: does it match the input?
  Call{x: Nat, only: Maybe<&2, Nat>, hit: Maybe<&2, Maybe<&2, Nat>>}  # call x: as stamped, in place with production p, or by GLL
  Return{ok: Bool, kc: Nat}                 # back in the caller: does the occurrence's need hold?
  Claimed{known: Bool}                      # back in a registered caller: is its descriptor already claimed?

# A call of x at `at` that ran in place: it returned at `end`, or (None) it died.
type Stamp is Data:
  Stamp{x: Nat, at: Nat, end: Maybe<&2, Nat>}

# The state of a run: the stamps and the GLL state; or Cut, an inline run out of fuel.
type Lazy is Data:
  Lazy{stamps: +List<Stamp>, state: Gll.GState}
  Cut{state: Gll.GState}

# ======== THE DECISION AT A CALL ========

def stampPick(hit: Bool, +e: Maybe<&2, Nat>, rest: Maybe<&2, Maybe<&2, Nat>>) -> Maybe<&2, Maybe<&2, Nat>>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      rest

# How a call of x at i ran in place before, if it did.
def stamped(+x: Nat, +i: Nat, ss: +List<Stamp>) -> Maybe<&2, Maybe<&2, Nat>>:
  match ss:
    case Nil{}:
      None{}
    case Con{Stamp{+y, +j, +e}, rest}:
      stampPick(Bool.and(Nat.is_eq(x, y), Nat.is_eq(i, j)), e, stamped(x, i, rest))

# A run that dies: every call still open in it died.
def died(opens: +List<Open>, ss: +List<Stamp>) -> +List<Stamp>:
  match opens:
    case Nil{}:
      ss
    case Con{Open{+x, +start, e}, rest}:
      died(rest, Stamp{x, start, None{}} <> ss)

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

# The production to run x with in place, if the call may go fast: no cluster, not open.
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

# A descriptor reached in place in a registered caller is claimed: a second path that reaches it
# ends there, as GLL's descriptor set would end it.
def claim(+d: Gll.Desc, s: Gll.GState) -> Gll.GState:
  match s:
    case Gll.GState{seen, todo, cs, rs, ps, ys}:
      Gll.GState{d <> seen, todo, cs, rs, ps, ys}

# ======== THE INLINE RUN ========

# Run production q from item d, inside a node that started at k, at position i. Out of fuel,
# the run is cut, and the whole parse with it (`run`).
def inline(fuel: Nat, next: Next, opens: +List<Open>, +ss: +List<Stamp>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> Lazy:
  match fuel next opens:
    case 0n _ _:
      Cut{s}
    case 1n+f Item{Some{Core.Terminal{+t}}} _:
      inline(f, Token{Core.tokIs(Core.tokAt(input, i), t)}, opens, ss, pred, grammar, input, q, d, k, i, s)
    case 1n+f Item{Some{Core.Nonterminal{+x, need}}} +os:
      inline(f, Call{x, only(pred, grammar, input, x, i, os, s), stamped(x, i, ss)}, os, ss, pred, grammar, input, q, d, k, i, s)
    case 1n+f Item{None{}} Nil{}:
      Lazy{ss, Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Gll.emptyIf(d, q, k, i, s))}
    case 1n+f Item{None{}} Con{Open{+x, +start, Gll.Edge{+cq, +cd, +ck}}, rest}:
      +ok = {Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i) : Bool}
      inline(f, Return{ok, start}, rest, Stamp{x, start, Some{i}} <> ss, pred, grammar, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s))
    case 1n+f Token{True{}} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, ss, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s))
    case 1n+f Token{False{}} +os:
      Lazy{died(os, ss), s}
    case 1n+f Call{+x, only, Some{Some{+j}}} _:
      inline(f, Return{Gll.needHolds(Gll.needAt(grammar, q, d), i, j), i}, opens, ss, pred, grammar, input, q, d, k, j, s)
    case 1n+f Call{+x, only, Some{None{}}} +os:
      Lazy{died(os, ss), s}
    case 1n+f Call{+x, Some{+p}, None{}} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, p), 0n)}, Open{x, i, Gll.Edge{q, d, k}} <> opens, ss, pred, grammar, input, p, 0n, i, i, s)
    case 1n+f Call{+x, None{}, None{}} _:
      Lazy{ss, Gll.call(pred, grammar, input, x, i, Gll.Edge{q, d, k}, openUp(opens, s))}
    case 1n+f Return{True{}, +kc} Nil{}:
      +s2 = Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s)
      inline(f, Claimed{Gll.descIn(Gll.Desc{q, 1n+d, k, i}, Check.seenOf(s2))}, [], ss, pred, grammar, input, q, d, k, i, s2)
    case 1n+f Return{True{}, +kc} Con{+o, +rest}:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, o <> rest, ss, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s))
    case 1n+f Claimed{True{}} _:
      Lazy{ss, s}
    case 1n+f Claimed{False{}} _:
      inline(f, Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, ss, pred, grammar, input, q, 1n+d, k, i, claim(Gll.Desc{q, 1n+d, k, i}, s))
    case 1n+f Return{False{}, kc} +os:
      Lazy{died(os, ss), s}

# ======== THE LOOP ========

# GLL's worklist loop, each descriptor run in place (with `depth` fuel per run); a descriptor
# starts a path.
def run(fuel: Nat, +depth: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, r: Lazy) -> Gll.GRun:
  match fuel r:
    case 0n Lazy{ss, s}:
      Gll.OutOfFuel{s}
    case _ Cut{s}:
      Gll.OutOfFuel{s}
    case 1n+f Lazy{ss, Gll.GState{seen, Nil{}, cs, rs, ps, ys}}:
      Gll.GDone{Gll.GState{seen, [], cs, rs, ps, ys}}
    case 1n+f Lazy{ss, Gll.GState{seen, Con{Gll.Desc{+q, +d, +k, +i}, rest}, cs, rs, ps, ys}}:
      run(f, depth, pred, grammar, input, inline(depth, Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], ss, pred, grammar, input, q, d, k, i, Gll.GState{seen, rest, cs, rs, ps, ys}))

def parseWith(+fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Gll.GRun:
  run(fuel, fuel, pred, grammar, input, Lazy{[], Gll.withDescs(Gll.productionsOf(grammar, pred, Core.tokAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []})})

def runSteps(r: Gll.GRun) -> +List<Core.Bsr>:
  match r:
    case Gll.GDone{s}:
      Check.stepsOf(s)
    case Gll.OutOfFuel{s}:
      Check.stepsOf(s)

# ======== THE LAZY PARSER ========

# The steps of a finished run; a run out of fuel gives none.
def lazyDone(r: Gll.GRun) -> Maybe<&2, +List<Core.Bsr>>:
  match r:
    case Gll.GDone{+s}:
      Some{Check.stepsOf(s)}
    case Gll.OutOfFuel{s}:
      None{}

def lazyPick(ok: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +sets: +List<+List<Maybe<&2, Nat>>>) -> Maybe<&2, +List<Core.Bsr>>:
  match ok:
    case True{}:
      lazyDone(parseWith(fuel, Gll.Allowed{sets}, grammar, start, input))
    case False{}:
      None{}

def lazyWith(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>) -> Maybe<&2, +List<Core.Bsr>>:
  lazyPick(Pr.tablesClosed(grammar, start, nulls, firsts, follows), fuel, grammar, start, input, Pr.predictSets(grammar, firsts, follows, nulls))

# THE REUSING PARSER: the LL(1) tables, then lazy CNP with the gate and reuse, and the steps it
# finishes with. No step check and no fallback; its laws are to come in apus/.
def reuseSteps(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  lazyWith(f, grammar, start, input, nulls, firsts, T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}]))

# ======== THE WORK IT DOES ========

# The lazy parser's final state with a predictor, when it is supported (SUPPORT.bend): every fact of
# it, descriptor, cluster, return edge, pop or step, can be derived by the GLL rules.
def supportedState(fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Maybe<&2, Gll.GState>:
  +f = fuel
  Sup.supportedPick(parseWith(f, pred, grammar, start, input), f, pred, grammar, start, input)
