import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./REUSE.bend as Ru
import ./RUN_EX.bend as RX
import ./SYNTAX.bend as Spec
import ./EBNF.bend as E
import ./EBNF_EX.bend as X
import ./SUPPORT.bend as Sup

# LAZY CNP WITH THE GATE AND REUSE ON EXAMPLES (REUSE.bend). On each, the reusing parser hands
# out the same steps as the predicting engine, writes each step once, passes the step check
# for its predictor, and its state is supported and within the plain engine's. It makes fewer
# descriptors than lazy CNP with the frontier, and on the bound grammar it parses nothing twice.

def t(+k: Nat) -> Core.Sym:
  Core.Terminal{k}

def n(+x: Nat) -> Core.Sym:
  Core.Nonterminal{x, Core.Anything{}}

# S = L, L = a L | ε: a right-recursive list, LL(1).
def list() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n)]}, Core.Production{1n, [t(1n), n(1n)]}, Core.Production{1n, []}]

def predictor(+g: +List<Core.Production>, +start: Nat) -> Gll.Pred:
  +nulls = Sets.growNulls(60n, g, [])
  +firsts = T.growFirsts(60n, g, nulls, [])
  Gll.Allowed{Pr.predictSets(g, firsts, T.growFollows(60n, g, firsts, nulls, [T.FollowFact{start, None{}}]), nulls)}

def same(+a: +List<Core.Bsr>, +b: +List<Core.Bsr>) -> Bool:
  Bool.and(Core.allIn(a, b), Core.allIn(b, a))

def isSome(m: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  match m:
    case Some{s}:
      True{}
    case None{}:
      False{}

def done(r: Gll.GRun) -> Bool:
  match r:
    case Gll.GDone{s}:
      True{}
    case Gll.OutOfFuel{s}:
      False{}

def withinPick(a: Maybe<&2, Gll.GState>, b: Maybe<&2, Gll.GState>) -> Bool:
  match a b:
    case Some{+plain} Some{+other}:
      Sup.factsWithin(Sup.factsOf(other), plain)
    case _ _:
      False{}

# Finished, the predicting engine's steps, each once, passing the step check, supported and
# within the plain engine's state.
def agrees(+g: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Bool:
  +pr = predictor(g, start)
  +r = Ru.parseWith(600n, pr, g, start, input)
  +ys = Ru.runSteps(r)
  Bool.and(done(r), Bool.and(same(Lz.runSteps(Gll.parseWith(600n, pr, g, start, input)), ys), Bool.and(Core.once(ys),
    Bool.and(isSome(View.checkWith(80n, pr, g, start, input, ys)), withinPick(Sup.closedState(600n, g, start, input), Ru.supportedState(600n, pr, g, start, input))))))

# S = a S | Z . Z = W E . W = a W | ε . E = c D . D = d D | ε, the grammar of LazyCNP.md's
# bound (a = 1, c = 2, d = 3): many paths reach E at the same position.
def bound() -> +List<Core.Production>:
  [Core.Production{0n, [t(1n), n(0n)]}, Core.Production{0n, [n(1n)]}, Core.Production{1n, [n(2n), n(3n)]},
   Core.Production{2n, [t(1n), n(2n)]}, Core.Production{2n, []}, Core.Production{3n, [t(2n), n(4n)]},
   Core.Production{4n, [t(3n), n(4n)]}, Core.Production{4n, []}]

# S = A1 A1 . A1 = A2 A2 . … : every call comes back to its position having read nothing.
def chainRhs(+x: Nat) -> +List<Core.Sym>:
  [n(1n+x), n(1n+x)]

def chainFrom(k: Nat, +x: Nat) -> +List<Core.Production>:
  match k:
    case 0n:
      [Core.Production{x, []}]
    case 1n+(+m):
      Core.Production{x, chainRhs(x)} <> chainFrom(m, 1n+x)

# A = { ( t ) } . B = { ( t ) } . S = x A B y | A, on x t t y (A = 0, B = 1, S = 2; t = 2, x = 3,
# y = 4): two paths come back from B in place to S after B at 3; the second finds the
# descriptor claimed (BendCheck's corpus).
def twoWays() -> +List<Spec.Production>:
  [Spec.Production{0n, [Spec.Brack{Spec.Closure{}, [[Spec.Brack{Spec.Group{}, [[Spec.Sym{Spec.Terminal{2n}}]]}]]}]},
   Spec.Production{1n, [Spec.Brack{Spec.Closure{}, [[Spec.Brack{Spec.Group{}, [[Spec.Sym{Spec.Terminal{2n}}]]}]]}]},
   Spec.Production{2n, [Spec.Sym{Spec.Terminal{3n}}, Spec.Sym{Spec.Nonterminal{0n}}, Spec.Sym{Spec.Nonterminal{1n}}, Spec.Sym{Spec.Terminal{4n}}]},
   Spec.Production{2n, [Spec.Sym{Spec.Nonterminal{0n}}]}]

law reuse_agrees:
  {Bool.and(agrees(list(), 0n, [1n, 1n, 1n, 1n, 1n]),
    Bool.and(agrees(RX.expr(), 0n, [1n, 2n, 1n, 2n, 1n]),
      Bool.and(agrees(RX.opt(), 0n, [1n, 2n]),
        Bool.and(agrees(RX.cyc(), 0n, [1n]),
          Bool.and(agrees(E.coreOf(E.towardsLL1(X.closure())), 0n, [3n, 3n, 3n, 3n]),
            Bool.and(agrees(E.coreOf(E.towardsSwift(X.closure())), 0n, [3n, 3n, 3n, 3n]),
              Bool.and(agrees(E.coreOf(E.towardsLL1(X.positive())), 0n, [4n, 4n, 4n]),
                Bool.and(agrees(chainFrom(4n, 0n), 0n, []),
                  Bool.and(agrees(bound(), 0n, [1n, 1n, 1n, 2n, 3n, 3n, 3n]),
                    Bool.and(agrees(E.coreOf(E.towardsSwift(twoWays())), 2n, [3n, 2n, 2n, 4n]),
                      agrees(E.coreOf(E.towardsLL1(twoWays())), 2n, [3n, 2n, 2n, 4n]))))))))))) == True{} : Bool}

def reuse_agrees():
  {==}

# ======== WORK SAVED ========

# Does the run end with this many descriptors, clusters and steps written?
def counts(r: Gll.GRun, +descs: Nat, +clusters: Nat, +steps: Nat) -> Bool:
  match r:
    case Gll.GDone{Gll.GState{seen, todo, cs, rs, ps, ys}}:
      Bool.and(Nat.is_eq(List.length(&2, Gll.Desc, seen), descs), Bool.and(Nat.is_eq(List.length(&2, Gll.CKey, cs), clusters), Nat.is_eq(List.length(&2, Core.Bsr, ys), steps)))
    case Gll.OutOfFuel{s}:
      False{}

def boundInput() -> +List<Nat>:
  [1n, 1n, 1n, 1n, 1n, 2n, 3n, 3n, 3n, 3n, 3n]

# On the bound grammar with a⁵ c d⁵: the predicting engine makes 80 descriptors, 25 clusters and
# 52 steps; lazy CNP with the frontier 58, 23 and 74 (22 steps written twice: a path blocked by
# the frontier parses E again); the reusing parser 20 (descriptors it processed or claimed in
# place), 5 and 52, each step once.
law bound_work:
  {Bool.and(counts(Gll.parseWith(800n, predictor(bound(), 0n), bound(), 0n, boundInput()), 80n, 25n, 52n),
    Bool.and(counts(Lz.parseWith(800n, predictor(bound(), 0n), bound(), 0n, boundInput()), 58n, 23n, 74n),
      counts(Ru.parseWith(800n, predictor(bound(), 0n), bound(), 0n, boundInput()), 20n, 5n, 52n))) == True{} : Bool}

def bound_work():
  {==}

# S = < ( d | ε ) > towards LL(1), on d d d: 27 descriptors for the predicting engine, 19 for
# lazy CNP with the frontier, 17 processed or claimed in place for the reusing parser.
def positiveLL() -> +List<Core.Production>:
  E.coreOf(E.translate(X.positive(), False{}))

law positive_work:
  {Bool.and(counts(Gll.parseWith(400n, predictor(positiveLL(), 0n), positiveLL(), 0n, [4n, 4n, 4n]), 27n, 11n, 17n),
    Bool.and(counts(Lz.parseWith(400n, predictor(positiveLL(), 0n), positiveLL(), 0n, [4n, 4n, 4n]), 19n, 10n, 17n),
      counts(Ru.parseWith(400n, predictor(positiveLL(), 0n), positiveLL(), 0n, [4n, 4n, 4n]), 17n, 7n, 17n))) == True{} : Bool}

def positive_work():
  {==}

