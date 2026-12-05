import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./EXACT.bend as Exact
import ./EBNF.bend as E
import ./EBNF_EX.bend as X
import ./NEED.bend as N

# NEED-AWARE SEEDING ON EXAMPLES. S = < ( d | ε ) > towards LL(1), on d d d: the rounds must read
# something, so a round's call of the body starts only its production that begins with d.

def g() -> +List<Core.Production>:
  E.coreOf(E.translate(X.positive(), False{}))

def nulls() -> +List<Nat>:
  Sets.growNulls(50n, g(), [])

def firsts() -> +List<T.FirstFact>:
  T.growFirsts(50n, g(), nulls(), [])

def follows() -> +List<T.FollowFact>:
  T.growFollows(50n, g(), firsts(), nulls(), [T.FollowFact{0n, None{}}])

def np() -> N.NPred:
  N.byNeedOf(g(), firsts(), follows(), nulls())

def blind() -> Gll.Pred:
  Gll.Allowed{Pr.predictSets(g(), firsts(), follows(), nulls())}

def input() -> +List<Nat>:
  [4n, 4n, 4n]

def descs(r: Gll.GRun) -> Nat:
  match r:
    case Gll.GDone{Gll.GState{seen, todo, cs, rs, ps, ys}}:
      List.length(&2, Gll.Desc, seen)
    case Gll.OutOfFuel{s}:
      0n

def stepsOfRun(r: Gll.GRun) -> +List<Core.Bsr>:
  match r:
    case Gll.GDone{+s}:
      Check.stepsOf(s)
    case Gll.OutOfFuel{s}:
      []

def isSome(m: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  match m:
    case Some{s}:
      True{}
    case None{}:
      False{}

def setOr(m: Maybe<&2, +List<Core.Bsr>>) -> +List<Core.Bsr>:
  match m:
    case Some{+s}:
      s
    case None{}:
      [Core.Bsr{99n, 0n, 0n, 0n, 0n}]

def bySteps() -> +List<Core.Bsr>:
  stepsOfRun(N.parseBy(400n, np(), g(), 0n, input()))

# Seeding by need: 18 descriptors where the predicting engine makes 27.
law by_need_work:
  {Bool.and(Nat.is_eq(descs(N.parseBy(400n, np(), g(), 0n, input())), 18n), Nat.is_eq(descs(Gll.parseWith(400n, blind(), g(), 0n, input())), 27n)) == True{} : Bool}

def by_need_work():
  {==}

# The engine's steps pass the check by need, from its final state and from the steps alone, and
# hold the exact steps (every step of every parse tree).
law by_need_checks:
  {Bool.and(isSome(N.checkByTables(50n, g(), 0n, input(), bySteps())),
     Core.allIn(setOr(Exact.exactSteps(100n, g(), 0n, input())), bySteps())) == True{} : Bool}

def by_need_checks():
  {==}

# The check that ignores needs refuses the same steps: it asks the body's empty production of
# every round, which a round that must read something never starts.
law blind_check_refuses:
  {isSome(View.checkWith(50n, blind(), g(), 0n, input(), bySteps())) == False{} : Bool}

def blind_check_refuses():
  {==}
