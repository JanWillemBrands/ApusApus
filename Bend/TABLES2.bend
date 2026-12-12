import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./TABLES.bend as T

# THE LL(2) TABLES ON THE CORE (not trusted). Two tokens of lookahead, as ApusApus uses them
# (Grammar.populateLL2, LazyCNP.md, section 9): a production is started only when the next two
# tokens can begin it. Besides the LL(1) tables (TABLES.bend) three kinds of fact:
#   pairs:   x derives a string that begins with tokens a b;
#   ones:    x derives exactly the one token a;
#   follow2: the two tokens after a node of x (None: the end of the input, and after it).
# A production (x, rhs) admits the lookahead (t1, t2) when rhs derives a string beginning
# t1 t2, or exactly t1 with t2 in FOLLOW of x, or nothing with (t1, t2) in FOLLOW2 of x.

# The two tokens of lookahead at a position: the next one, and the one after it.
type TokPair is Data:
  TokPair{now: Maybe<&2, Nat>, next: Maybe<&2, Nat>}

def nowOf(p: TokPair) -> Maybe<&2, Nat>:
  match p:
    case TokPair{n, x}:
      n

def laAt(+input: +List<Nat>, +k: Nat) -> TokPair:
  TokPair{Core.tokAt(input, k), Core.tokAt(input, 1n+k)}

def pairEq(a: TokPair, b: TokPair) -> Bool:
  match a b:
    case TokPair{+a1, +a2} TokPair{+b1, +b2}:
      Bool.and(T.maybeEq(a1, b1), T.maybeEq(a2, b2))

def pairIn(+p: TokPair, xs: +List<TokPair>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+y, rest}:
      Bool.or(pairEq(p, y), pairIn(p, rest))

def joinPairs(a: +List<TokPair>, +b: +List<TokPair>) -> +List<TokPair>:
  match a:
    case Nil{}:
      b
    case Con{+x, rest}:
      x <> joinPairs(rest, b)

def pairsIf(b: Bool, +xs: +List<TokPair>) -> +List<TokPair>:
  match b:
    case True{}:
      xs
    case False{}:
      []

# (a, b) for every b.
def withFirst(+a: Nat, bs: +List<Nat>) -> +List<TokPair>:
  match bs:
    case Nil{}:
      []
    case Con{+b, rest}:
      TokPair{Some{a}, Some{b}} <> withFirst(a, rest)

def cross(as: +List<Nat>, +bs: +List<Nat>) -> +List<TokPair>:
  match as:
    case Nil{}:
      []
    case Con{+a, rest}:
      joinPairs(withFirst(a, bs), cross(rest, bs))

def withFirstM(+a: Nat, bs: +List<Maybe<&2, Nat>>) -> +List<TokPair>:
  match bs:
    case Nil{}:
      []
    case Con{+b, rest}:
      TokPair{Some{a}, b} <> withFirstM(a, rest)

def crossM(as: +List<Nat>, +bs: +List<Maybe<&2, Nat>>) -> +List<TokPair>:
  match as:
    case Nil{}:
      []
    case Con{+a, rest}:
      joinPairs(withFirstM(a, bs), crossM(rest, bs))

# ======== THE FACTS ========

type PairFact is Data:
  PairFact{x: Nat, p: TokPair}

def pairIf(b: Bool, +p: TokPair, +rest: +List<TokPair>) -> +List<TokPair>:
  match b:
    case True{}:
      p <> rest
    case False{}:
      rest

def pairsOf(+x: Nat, facts: +List<PairFact>) -> +List<TokPair>:
  match facts:
    case Nil{}:
      []
    case Con{PairFact{+y, +p}, rest}:
      pairIf(Nat.is_eq(y, x), p, pairsOf(x, rest))

# A one-token fact is kept as a FirstFact{x, a}: x derives exactly a.
def onesOf(+x: Nat, facts: +List<T.FirstFact>) -> +List<Nat>:
  T.firstsOf(x, facts)

def pairsByNeed(need: Core.Need, +ps: +List<TokPair>) -> +List<TokPair>:
  match need:
    case Core.Nothing{}:
      []
    case Core.Anything{}:
      ps
    case Core.Something{}:
      ps

# The tokens a ... that the items derive exactly.
def onesOfItems(items: +List<Core.Sym>, +ones: +List<T.FirstFact>, +nulls: +List<Nat>) -> +List<Nat>:
  match items:
    case Nil{}:
      []
    case Con{Core.Terminal{+k}, +rest}:
      T.natsIf(Sets.allNull(rest, nulls), [k])
    case Con{Core.Nonterminal{+y, +need}, +rest}:
      Sets.joinNats(T.natsIf(Sets.allNull(rest, nulls), T.firstsByNeed(need, onesOf(y, ones))),
        T.natsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), onesOfItems(rest, ones, nulls)))

# The pairs a b that strings the items derive begin with.
def pairsOfItems(items: +List<Core.Sym>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>) -> +List<TokPair>:
  match items:
    case Nil{}:
      []
    case Con{Core.Terminal{+k}, +rest}:
      withFirst(k, T.firstOfItems(rest, firsts, nulls))
    case Con{Core.Nonterminal{+y, +need}, +rest}:
      joinPairs(pairsByNeed(need, pairsOf(y, pairs)),
        joinPairs(cross(T.firstsByNeed(need, onesOf(y, ones)), T.firstOfItems(rest, firsts, nulls)),
          pairsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), pairsOfItems(rest, pairs, ones, firsts, nulls))))

# What production (x, rhs) admits for a caller that must read something: by its own tokens, or
# by one token and FOLLOW.
def start2Of(+x: Nat, +rhs: +List<Core.Sym>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>) -> +List<TokPair>:
  joinPairs(pairsOfItems(rhs, pairs, ones, firsts, nulls), crossM(onesOfItems(rhs, ones, nulls), T.followsOf(x, follows)))

# What it admits for any caller: also by FOLLOW2 when it can read nothing.
def predict2Of(+x: Nat, +rhs: +List<Core.Sym>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> +List<TokPair>:
  joinPairs(start2Of(x, rhs, pairs, ones, firsts, follows, nulls), pairsIf(Sets.allNull(rhs, nulls), pairsOf(x, follow2)))

# ======== GROWING THE FACTS (not trusted) ========

def onePick(have: Bool, +x: Nat, +t: Nat, +acc: +List<T.FirstFact>) -> +List<T.FirstFact>:
  match have:
    case True{}:
      acc
    case False{}:
      T.FirstFact{x, t} <> acc

def addOnes(ts: +List<Nat>, +x: Nat, +acc: +List<T.FirstFact>) -> +List<T.FirstFact>:
  match ts:
    case Nil{}:
      acc
    case Con{+t, rest}:
      addOnes(rest, x, onePick(T.firstIn(x, t, acc), x, t, acc))

def onesOnce(prods: +List<Core.Production>, +nulls: +List<Nat>, +acc: +List<T.FirstFact>) -> +List<T.FirstFact>:
  match prods:
    case Nil{}:
      acc
    case Con{Core.Production{+lhs, +rhs}, rest}:
      onesOnce(rest, nulls, addOnes(onesOfItems(rhs, acc, nulls), lhs, acc))

def growOnes(n: Nat, +grammar: +List<Core.Production>, +nulls: +List<Nat>, +acc: +List<T.FirstFact>) -> +List<T.FirstFact>:
  match n:
    case 0n:
      acc
    case 1n+(+p):
      growOnes(p, grammar, nulls, onesOnce(grammar, nulls, acc))

def factPick(have: Bool, +x: Nat, +p: TokPair, +acc: +List<PairFact>) -> +List<PairFact>:
  match have:
    case True{}:
      acc
    case False{}:
      PairFact{x, p} <> acc

def addFacts(ps: +List<TokPair>, +x: Nat, +acc: +List<PairFact>) -> +List<PairFact>:
  match ps:
    case Nil{}:
      acc
    case Con{+p, rest}:
      addFacts(rest, x, factPick(pairIn(p, pairsOf(x, acc)), x, p, acc))

def pairsOnce(prods: +List<Core.Production>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match prods:
    case Nil{}:
      acc
    case Con{Core.Production{+lhs, +rhs}, rest}:
      pairsOnce(rest, ones, firsts, nulls, addFacts(pairsOfItems(rhs, acc, ones, firsts, nulls), lhs, acc))

def growPairs(n: Nat, +grammar: +List<Core.Production>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match n:
    case 0n:
      acc
    case 1n+(+p):
      growPairs(p, grammar, ones, firsts, nulls, pairsOnce(grammar, ones, firsts, nulls, acc))

# FOLLOW2's rule at an item y of a production of x: the pairs of the items after it, their one
# token and FOLLOW of x, and when they can read nothing, FOLLOW2 of x.
def itemFollow2(s: Core.Sym, +rest: +List<Core.Sym>, +x: Nat, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match s:
    case Core.Terminal{k}:
      acc
    case Core.Nonterminal{+y, need}:
      addFacts(joinPairs(pairsOfItems(rest, pairs, ones, firsts, nulls),
        joinPairs(crossM(onesOfItems(rest, ones, nulls), T.followsOf(x, follows)), pairsIf(Sets.allNull(rest, nulls), pairsOf(x, acc)))), y, acc)

def suffixFollow2(items: +List<Core.Sym>, +x: Nat, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match items:
    case Nil{}:
      acc
    case Con{+s, +rest}:
      suffixFollow2(rest, x, pairs, ones, firsts, follows, nulls, itemFollow2(s, rest, x, pairs, ones, firsts, follows, nulls, acc))

def follow2Once(prods: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match prods:
    case Nil{}:
      acc
    case Con{Core.Production{+lhs, +rhs}, rest}:
      follow2Once(rest, pairs, ones, firsts, follows, nulls, suffixFollow2(rhs, lhs, pairs, ones, firsts, follows, nulls, acc))

def growFollow2(n: Nat, +grammar: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +acc: +List<PairFact>) -> +List<PairFact>:
  match n:
    case 0n:
      acc
    case 1n+(+p):
      growFollow2(p, grammar, pairs, ones, firsts, follows, nulls, follow2Once(grammar, pairs, ones, firsts, follows, nulls, acc))

# The admitted pairs of every production, in grammar order: for any caller, and for one that
# must read something.
def predict2Sets(prods: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> +List<+List<TokPair>>:
  match prods:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      predict2Of(lhs, rhs, pairs, ones, firsts, follows, follow2, nulls) <> predict2Sets(rest, pairs, ones, firsts, follows, follow2, nulls)

def start2Sets(prods: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +nulls: +List<Nat>) -> +List<+List<TokPair>>:
  match prods:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      start2Of(lhs, rhs, pairs, ones, firsts, follows, nulls) <> start2Sets(rest, pairs, ones, firsts, follows, nulls)

def setAt2(sets: +List<+List<TokPair>>, n: Nat) -> +List<TokPair>:
  match sets n:
    case Nil{} _:
      []
    case Con{+x, rest} 0n:
      x
    case Con{x, +rest} 1n+(+m):
      setAt2(rest, m)

# ======== THE CHECK ========

def allPairsIn(xs: +List<TokPair>, +ys: +List<TokPair>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(pairIn(x, ys), allPairsIn(rest, ys))

def onesClosed(prods: +List<Core.Production>, +ones: +List<T.FirstFact>, +nulls: +List<Nat>) -> Bool:
  match prods:
    case Nil{}:
      True{}
    case Con{Core.Production{+lhs, +rhs}, rest}:
      Bool.and(Sets.allNatIn(onesOfItems(rhs, ones, nulls), onesOf(lhs, ones)), onesClosed(rest, ones, nulls))

def pairsClosed(prods: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>) -> Bool:
  match prods:
    case Nil{}:
      True{}
    case Con{Core.Production{+lhs, +rhs}, rest}:
      Bool.and(allPairsIn(pairsOfItems(rhs, pairs, ones, firsts, nulls), pairsOf(lhs, pairs)), pairsClosed(rest, pairs, ones, firsts, nulls))

# FOLLOW2's rule at an item of a production of x: what the items after it admit (as a
# production of x would) is in FOLLOW2 of the item.
def item2Ok(s: Core.Sym, +rest: +List<Core.Sym>, +x: Nat, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> Bool:
  match s:
    case Core.Terminal{k}:
      True{}
    case Core.Nonterminal{+y, need}:
      allPairsIn(predict2Of(x, rest, pairs, ones, firsts, follows, follow2, nulls), pairsOf(y, follow2))

def suffix2Ok(items: +List<Core.Sym>, +x: Nat, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case Con{+s, +rest}:
      Bool.and(item2Ok(s, rest, x, pairs, ones, firsts, follows, follow2, nulls), suffix2Ok(rest, x, pairs, ones, firsts, follows, follow2, nulls))

def follows2Closed(prods: +List<Core.Production>, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> Bool:
  match prods:
    case Nil{}:
      True{}
    case Con{Core.Production{+lhs, +rhs}, rest}:
      Bool.and(suffix2Ok(rhs, lhs, pairs, ones, firsts, follows, follow2, nulls), follows2Closed(rest, pairs, ones, firsts, follows, follow2, nulls))

# The LL(2) facts are closed, and the start symbol is followed by the end (twice).
def tables2Closed(+grammar: +List<Core.Production>, +start: Nat, +pairs: +List<PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>,
  +follows: +List<T.FollowFact>, +follow2: +List<PairFact>, +nulls: +List<Nat>) -> Bool:
  Bool.and(onesClosed(grammar, ones, nulls),
    Bool.and(pairsClosed(grammar, pairs, ones, firsts, nulls),
      Bool.and(follows2Closed(grammar, pairs, ones, firsts, follows, follow2, nulls),
        pairIn(TokPair{None{}, None{}}, pairsOf(start, follow2)))))
