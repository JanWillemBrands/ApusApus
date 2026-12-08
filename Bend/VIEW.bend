import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check

# A GLL STATE IS A VIEW OF ITS STEPS. Apart from the steps and the root, every fact of a GLL
# state can be read off the steps (LazyCNP.md, section 5):
#
#   descriptor (q, d, k, j), d ≥ 1     a step Bsr{q, d, k, _, j}
#   descriptor (q, 0, i, i)            cluster (lhs q, i), and the predictor admits q there
#   cluster (x, i)                     the root, or a descriptor at i whose next item is x
#   return edge (x, i) ← (q, d, k)     descriptor (q, d, k, i) whose next item is x
#   pop (x, k, j)                      a descriptor at the end of a production of x, k to j
#
# Clusters and start descriptors depend on each other (prediction at one position), so the
# clusters are grown round by round, not trusted: the check below fails when they are not
# closed. A set of steps is CLOSED when its view passes the closedness check of CHECK.bend;
# then it holds every step of every parse tree, whichever algorithm computed it
# (`steps_every_parse_step`). What is left to check is what the view cannot derive: the step
# after a matching token, the step of an empty production, the step after a return.

# ======== THE DESCRIPTORS OF THE STEPS ========

def stepDesc(+e: Core.Bsr, ds: +List<Gll.Desc>) -> +List<Gll.Desc>:
  match e:
    case Core.Bsr{+q, 0n, +k, +i, +j}:
      ds
    case Core.Bsr{+q, 1n+(+d), +k, +i, +j}:
      Gll.Desc{q, 1n+d, k, j} <> ds

def stepDescs(ys: +List<Core.Bsr>) -> +List<Gll.Desc>:
  match ys:
    case Nil{}:
      []
    case Con{+e, rest}:
      stepDesc(e, stepDescs(rest))

# The descriptors that start the productions of every cluster.
def seedsOf(cs: +List<Gll.CKey>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>) -> +List<Gll.Desc>:
  match cs:
    case Nil{}:
      []
    case Con{Gll.CKey{+x, +i}, rest}:
      List.append(&2, Gll.Desc, Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i), seedsOf(rest, pred, grammar, input))

# ======== CLUSTERS, GROWN ========

def addKey(known: Bool, +key: Gll.CKey, cs: +List<Gll.CKey>) -> +List<Gll.CKey>:
  match known:
    case True{}:
      cs
    case False{}:
      key <> cs

def callAt(item: Maybe<&2, Core.Sym>, +i: Nat, +cs: +List<Gll.CKey>) -> +List<Gll.CKey>:
  match item:
    case Some{Core.Nonterminal{+x, need}}:
      addKey(Gll.keyIn(Gll.CKey{x, i}, cs), Gll.CKey{x, i}, cs)
    case _:
      cs

# The clusters the descriptors call, added to cs.
def callsOf(ds: +List<Gll.Desc>, +grammar: +List<Core.Production>, +cs: +List<Gll.CKey>) -> +List<Gll.CKey>:
  match ds:
    case Nil{}:
      cs
    case Con{Gll.Desc{+q, +d, +k, +i}, rest}:
      callsOf(rest, grammar, callAt(Gll.nthSym(Core.rhsOf(grammar, q), d), i, cs))

# One round: the clusters called by the steps' descriptors and by the seeds of the clusters so far.
def growClusters(fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +base: +List<Gll.Desc>, +cs: +List<Gll.CKey>) -> +List<Gll.CKey>:
  match fuel:
    case 0n:
      cs
    case 1n+f:
      growClusters(f, pred, grammar, input, base, callsOf(List.append(&2, Gll.Desc, base, seedsOf(cs, pred, grammar, input)), grammar, cs))

# ======== RETURN EDGES AND POPS ========

def retAt(item: Maybe<&2, Core.Sym>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, rs: +List<Gll.Ret>) -> +List<Gll.Ret>:
  match item:
    case Some{Core.Nonterminal{+x, need}}:
      Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, d, k}} <> rs
    case _:
      rs

def returnsOf(ds: +List<Gll.Desc>, +grammar: +List<Core.Production>) -> +List<Gll.Ret>:
  match ds:
    case Nil{}:
      []
    case Con{Gll.Desc{+q, +d, +k, +i}, rest}:
      retAt(Gll.nthSym(Core.rhsOf(grammar, q), d), q, d, k, i, returnsOf(rest, grammar))

def popAt(item: Maybe<&2, Core.Sym>, +grammar: +List<Core.Production>, +q: Nat, +k: Nat, +i: Nat, ps: +List<Gll.Pop>) -> +List<Gll.Pop>:
  match item:
    case None{}:
      Gll.Pop{Gll.CKey{Gll.lhsOf(grammar, q), k}, i} <> ps
    case _:
      ps

def popsOf(ds: +List<Gll.Desc>, +grammar: +List<Core.Production>) -> +List<Gll.Pop>:
  match ds:
    case Nil{}:
      []
    case Con{Gll.Desc{+q, +d, +k, +i}, rest}:
      popAt(Gll.nthSym(Core.rhsOf(grammar, q), d), grammar, q, k, i, popsOf(rest, grammar))

# ======== THE VIEW ========

def viewWith(+cs: +List<Gll.CKey>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Gll.GState:
  +ds = List.append(&2, Gll.Desc, stepDescs(steps), seedsOf(cs, pred, grammar, input))
  Gll.GState{ds, [], cs, returnsOf(ds, grammar), popsOf(ds, grammar), steps}

# The state the steps imply, with the clusters grown for `fuel` rounds from the root.
def viewOf(fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Gll.GState:
  viewWith(growClusters(fuel, pred, grammar, input, stepDescs(steps), [Gll.CKey{start, 0n}]), pred, grammar, input, steps)

# ======== THE CHECK ========

# Hand out the steps when their view is closed for the descriptors the predictor admits.
def checkWith(fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  Check.runCheckedWith(pred, Gll.GDone{viewOf(fuel, pred, grammar, start, input, steps)}, grammar, start, input)

# Without prediction.
def checkedSteps(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  Check.runChecked(Gll.GDone{viewOf(fuel, Gll.NoPred{}, grammar, start, input, steps)}, grammar, start, input)
