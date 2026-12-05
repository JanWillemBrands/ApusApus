import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./RUN_EX.bend as RX
import ./EBNF.bend as E
import ./EBNF_EX.bend as X
import ./SUPPORT.bend as Sup

# THE STEP CHECK AND THE LAZY PARSER ON EXAMPLES. The step check accepts the plain engine's
# steps and refuses them with one step missing; the lazy parser hands out the same steps as the
# predicting engine, passes the check without falling back, and makes fewer descriptors and
# clusters.

def t(+k: Nat) -> Core.Sym:
  Core.Terminal{k}

def n(+x: Nat) -> Core.Sym:
  Core.Nonterminal{x, Core.Anything{}}

# S = L, L = a L | ε: a right-recursive list, LL(1).
def list() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n)]}, Core.Production{1n, [t(1n), n(1n)]}, Core.Production{1n, []}]

def isSome(m: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  match m:
    case Some{s}:
      True{}
    case None{}:
      False{}

def tailOf(ys: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match ys:
    case Nil{}:
      []
    case Con{y, rest}:
      rest

def plainSteps(+g: +List<Core.Production>, +input: +List<Nat>) -> +List<Core.Bsr>:
  Lz.runSteps(Gll.parse(200n, g, 0n, input))

# ======== THE STEP CHECK ========

law view_accepts_plain:
  {Bool.and(isSome(View.checkedSteps(50n, list(), 0n, [1n, 1n, 1n], plainSteps(list(), [1n, 1n, 1n]))),
    Bool.and(isSome(View.checkedSteps(50n, RX.expr(), 0n, [1n, 2n, 1n, 2n, 1n], plainSteps(RX.expr(), [1n, 2n, 1n, 2n, 1n]))),
      isSome(View.checkedSteps(50n, RX.cyc(), 0n, [1n], plainSteps(RX.cyc(), [1n]))))) == True{} : Bool}

def view_accepts_plain():
  {==}

law view_refuses_missing:
  {isSome(View.checkedSteps(50n, list(), 0n, [1n, 1n, 1n], tailOf(plainSteps(list(), [1n, 1n, 1n])))) == False{} : Bool}

def view_refuses_missing():
  {==}

# ======== THE LAZY PARSER AGAINST THE PREDICTING ENGINE ========

def predictor(+g: +List<Core.Production>) -> Gll.Pred:
  +nulls = Sets.growNulls(50n, g, [])
  +firsts = T.growFirsts(50n, g, nulls, [])
  Gll.Allowed{Pr.predictSets(g, firsts, T.growFollows(50n, g, firsts, nulls, [T.FollowFact{0n, None{}}]), nulls)}

def same(+a: +List<Core.Bsr>, +b: +List<Core.Bsr>) -> Bool:
  Bool.and(Core.allIn(a, b), Core.allIn(b, a))

# The same steps as the predicting engine, and the checked lazy parser answers without falling back.
def agrees(+g: +List<Core.Production>, +input: +List<Nat>) -> Bool:
  +pr = predictor(g)
  Bool.and(same(Lz.runSteps(Gll.parseWith(400n, pr, g, 0n, input)), Lz.runSteps(Lz.parseWith(400n, pr, g, 0n, input))),
    isSome(Lz.lazySteps(400n, g, 0n, input)))

law lazy_agrees:
  {Bool.and(agrees(list(), [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n]),
    Bool.and(agrees(RX.expr(), [1n, 2n, 1n, 2n, 1n]),
      Bool.and(agrees(RX.opt(), [1n, 2n]),
        Bool.and(agrees(RX.cyc(), [1n]),
          Bool.and(agrees(E.coreOf(E.towardsLL1(X.closure())), [3n, 3n, 3n, 3n]),
            Bool.and(agrees(E.coreOf(E.towardsSwift(X.closure())), [3n, 3n, 3n, 3n]),
              Bool.and(agrees(E.coreOf(E.towardsLL1(X.positive())), [4n, 4n, 4n]),
                agrees(E.coreOf(E.towardsLL1(X.optional())), [1n, 2n])))))))) == True{} : Bool}

def lazy_agrees():
  {==}

# ======== WORK SAVED ========

# Does the run end with this many descriptors and clusters?
def counts(r: Gll.GRun, +descs: Nat, +clusters: Nat) -> Bool:
  match r:
    case Gll.GDone{Gll.GState{seen, todo, cs, rs, ps, ys}}:
      Bool.and(Nat.is_eq(List.length(&2, Gll.Desc, seen), descs), Nat.is_eq(List.length(&2, Gll.CKey, cs), clusters))
    case Gll.OutOfFuel{s}:
      False{}

# On the LL(1) list, 8 tokens: the predicting engine makes 27 descriptors and 10 clusters, the
# the lazy parser only the start descriptor and the root cluster.
law list_work:
  {Bool.and(counts(Gll.parseWith(400n, predictor(list()), list(), 0n, [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n]), 27n, 10n),
    counts(Lz.parseWith(400n, predictor(list()), list(), 0n, [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n]), 1n, 1n)) == True{} : Bool}

def list_work():
  {==}

# S = < ( d | ε ) > towards LL(1), on d d d. The body can read nothing, but the rounds must read
# something: with need-aware FIRST (TABLES.bend, `firstsByNeed`) the loop's head no longer admits
# H = G⁰ on d. The predicting engine makes 27 descriptors (30 without), the lazy parser 19 (13
# before the frontier: a second path that reaches a stretch an earlier path ran fast now goes by
# GLL, the price of the bound).
def positiveLL() -> +List<Core.Production>:
  E.coreOf(E.translate(X.positive(), False{}))

law positive_work:
  {Bool.and(counts(Gll.parseWith(400n, predictor(positiveLL()), positiveLL(), 0n, [4n, 4n, 4n]), 27n, 11n),
    counts(Lz.parseWith(400n, predictor(positiveLL()), positiveLL(), 0n, [4n, 4n, 4n]), 19n, 10n)) == True{} : Bool}

def positive_work():
  {==}

# ======== THE LAZY PARSER'S STATE IS SUPPORTED, AND WITHIN THE PLAIN ONE ========

# The lazy parser's final state passes the support check (so `lazy_saves_work` speaks about it), and
# its facts lie within the plain engine's closed state.
def withinPick(a: Maybe<&2, Gll.GState>, b: Maybe<&2, Gll.GState>) -> Bool:
  match a b:
    case Some{+plain} Some{+other}:
      Sup.factsWithin(Sup.factsOf(other), plain)
    case _ _:
      False{}

def within(+g: +List<Core.Production>, +input: +List<Nat>) -> Bool:
  withinPick(Sup.closedState(400n, g, 0n, input), Lz.supportedState(400n, predictor(g), g, 0n, input))

law lazy_within_plain:
  {Bool.and(within(list(), [1n, 1n, 1n, 1n]),
    Bool.and(within(RX.expr(), [1n, 2n, 1n]),
      Bool.and(within(RX.opt(), [1n, 2n]),
        Bool.and(within(E.coreOf(E.towardsLL1(X.closure())), [3n, 3n, 3n]),
          within(E.coreOf(E.towardsSwift(X.closure())), [3n, 3n, 3n]))))) == True{} : Bool}

def lazy_within_plain():
  {==}

# ======== THE BOUND WITHIN ONE PATH ========

# S = A1 A1 . A1 = A2 A2 . … A7 = ε on the empty input: every call comes back to position 0
# having read nothing. Without the empty stamp the lazy parser ran 2^(k+1) − 2 calls in place and
# fell back to the predicting parser for k ≥ 3 at this fuel; with it, each level runs once.
def chainRhs(+x: Nat) -> +List<Core.Sym>:
  [n(1n+x), n(1n+x)]

def chainFrom(k: Nat, +x: Nat) -> +List<Core.Production>:
  match k:
    case 0n:
      [Core.Production{x, []}]
    case 1n+(+m):
      Core.Production{x, chainRhs(x)} <> chainFrom(m, 1n+x)

law chain_no_fallback:
  {isSome(Lz.lazySteps(200n, chainFrom(8n, 0n), 0n, [])) == True{} : Bool}

def chain_no_fallback():
  {==}
