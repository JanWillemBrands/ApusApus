import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./NEED.bend as N
import ./PROOF_GLL.bend as G
import ./SETS.bend as Sets
import ./TABLES.bend as T
import ./TABLES2.bend as T2
import ./PREDICT.bend as Pr
import ./PROOF_LL1.bend as L
import ./PROOF_TABLES.bend as PT
import ./PROOF_DECIDE.bend as D
import ./PROOF_RULE.bend as Rule
import ./PROOF_SPELL.bend as Sp
import ./PROOF_NEED.bend as PN

# TWO TOKENS OF LOOKAHEAD MISS NOTHING: `need2_every_parse_step`. The check by need (NEED.bend)
# with the LL(2) predictor of TABLES2.bend, as ApusApus predicts: a set of steps that passes it,
# with closed tables, has every step of every parse tree.
#
# The argument is the one of PROOF_NEED.bend, with a pair of tokens for one: walk a parse tree
# from the root, carrying what follows the forest at hand (the token after it in FOLLOW, the two
# tokens after it in FOLLOW2 of the nonterminal it belongs to). Then the two tokens at the start
# of a forest that reads `items` are admitted by `items` as a production would admit them
# (`cont2_in`): the forest reads two tokens or more (a pair of `items`), one (a one-token string
# of `items`, and FOLLOW), or none (FOLLOW2). That gives a node's own admission, the caller's
# resume after it, and, through FOLLOW2's rule, what follows the node's children.

# ======== PAIRS ========

law pair_eq_refl:
  for p: T2.TokPair
  {T2.pairEq(p, p) == True{} : Bool}

def pair_eq_refl(p):
  match p:
    case T2.TokPair{+a, +b}:
      Lemma.and_true_intro(T.maybeEq(a, a), T.maybeEq(b, b), PT.maybe_eq_refl(a), PT.maybe_eq_refl(b))

law pair_eq_sound:
  for a: T2.TokPair
  for b: T2.TokPair
  for +e: {T2.pairEq(a, b) == True{} : Bool}
  {a == b : T2.TokPair}

def pair_eq_sound(a, b, e):
  match a b:
    case T2.TokPair{+a1, +a2} T2.TokPair{+b1, +b2}:
      +e1 = PT.maybe_eq_sound(a1, b1, Lemma.and_true_left(T.maybeEq(a1, b1), T.maybeEq(a2, b2), e))
      +e2 = PT.maybe_eq_sound(a2, b2, Lemma.and_true_right_side(T.maybeEq(a1, b1), T.maybeEq(a2, b2), e))
      %e1 : {T2.TokPair{a1, a2} == T2.TokPair{_, b2} : T2.TokPair}
      %e2 : {T2.TokPair{a1, a2} == T2.TokPair{a1, _} : T2.TokPair}
      {==}

def pair_head(+p: T2.TokPair, +rest: +List<T2.TokPair>) -> {T2.pairIn(p, p <> rest) == True{} : Bool}:
  Lemma.or_true_left_intro(T2.pairEq(p, p), T2.pairIn(p, rest), pair_eq_refl(p))

def pjoin_pick(+x: T2.TokPair, +rest: +List<T2.TokPair>, +b: +List<T2.TokPair>, +n: T2.TokPair,
  cases: Either<{T2.pairEq(n, x) == True{} : Bool}, {T2.pairIn(n, rest) == True{} : Bool}>,
  later: {T2.pairIn(n, rest) == True{} : Bool} -> {T2.pairIn(n, T2.joinPairs(rest, b)) == True{} : Bool}) -> {T2.pairIn(n, x <> T2.joinPairs(rest, b)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      Lemma.or_true_left_intro(T2.pairEq(n, x), T2.pairIn(n, T2.joinPairs(rest, b)), e)
    case Inr{m}:
      Lemma.or_true_right_intro(T2.pairEq(n, x), T2.pairIn(n, T2.joinPairs(rest, b)), later(m))

law pair_join_left:
  for a: +List<T2.TokPair>
  for +b: +List<T2.TokPair>
  for +n: T2.TokPair
  for +h: {T2.pairIn(n, a) == True{} : Bool}
  {T2.pairIn(n, T2.joinPairs(a, b)) == True{} : Bool}

def pair_join_left(a, b, n, h):
  match a:
    case Nil{}:
      Empty.absurd({T2.pairIn(n, b) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{+x, +rest}:
      pjoin_pick(x, rest, b, n, Lemma.or_true_cases(T2.pairEq(n, x), T2.pairIn(n, rest), h), m => pair_join_left(rest, b, n, m))

law pair_join_right:
  for a: +List<T2.TokPair>
  for +b: +List<T2.TokPair>
  for +n: T2.TokPair
  for +h: {T2.pairIn(n, b) == True{} : Bool}
  {T2.pairIn(n, T2.joinPairs(a, b)) == True{} : Bool}

def pair_join_right(a, b, n, h):
  match a:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Lemma.or_true_right_intro(T2.pairEq(n, x), T2.pairIn(n, T2.joinPairs(rest, b)), pair_join_right(rest, b, n, h))

def pairs_if_true(b: Bool, +xs: +List<T2.TokPair>, +n: T2.TokPair, +hb: {b == True{} : Bool}, +h: {T2.pairIn(n, xs) == True{} : Bool}) -> {T2.pairIn(n, T2.pairsIf(b, xs)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd({T2.pairIn(n, []) == True{} : Bool}, Lemma.false_is_not_true(hb))

def pall_pick(+x: T2.TokPair, +rest: +List<T2.TokPair>, +ys: +List<T2.TokPair>, +n: T2.TokPair, +hx: {T2.pairIn(x, ys) == True{} : Bool},
  cases: Either<{T2.pairEq(n, x) == True{} : Bool}, {T2.pairIn(n, rest) == True{} : Bool}>,
  later: {T2.pairIn(n, rest) == True{} : Bool} -> {T2.pairIn(n, ys) == True{} : Bool}) -> {T2.pairIn(n, ys) == True{} : Bool}:
  match cases:
    case Inl{e}:
      %Equal.sym(T2.TokPair, n, x, pair_eq_sound(n, x, e)) : {T2.pairIn(_, ys) == True{} : Bool}
      hx
    case Inr{m}:
      later(m)

law pair_all_member:
  for xs: +List<T2.TokPair>
  for +ys: +List<T2.TokPair>
  for +n: T2.TokPair
  for +all: {T2.allPairsIn(xs, ys) == True{} : Bool}
  for +m: {T2.pairIn(n, xs) == True{} : Bool}
  {T2.pairIn(n, ys) == True{} : Bool}

def pair_all_member(xs, ys, n, all, m):
  match xs:
    case Nil{}:
      Empty.absurd({T2.pairIn(n, ys) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+x, +rest}:
      pall_pick(x, rest, ys, n, Lemma.and_true_left(T2.pairIn(x, ys), T2.allPairsIn(rest, ys), all), Lemma.or_true_cases(T2.pairEq(n, x), T2.pairIn(n, rest), m),
        m2 => pair_all_member(rest, ys, n, Lemma.and_true_right_side(T2.pairIn(x, ys), T2.allPairsIn(rest, ys), all), m2))

# (a, b) is among the pairs a makes with bs when b is among bs.
def wf_pick(+a: Nat, +y: Nat, +rest: +List<Nat>, +b: Nat,
  cases: Either<{Nat.is_eq(b, y) == True{} : Bool}, {Sets.natIn(b, rest) == True{} : Bool}>,
  later: {Sets.natIn(b, rest) == True{} : Bool} -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.withFirst(a, rest)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.withFirst(a, y <> rest)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      +p = {T2.TokPair{Some{a}, Some{b}} : T2.TokPair}
      Lemma.or_true_left_intro(T2.pairEq(p, T2.TokPair{Some{a}, Some{y}}), T2.pairIn(p, T2.withFirst(a, rest)),
        Lemma.and_true_intro(Nat.is_eq(a, a), Nat.is_eq(b, y), Lemma.nat_eq_refl(a), e))
    case Inr{m}:
      +p = {T2.TokPair{Some{a}, Some{b}} : T2.TokPair}
      Lemma.or_true_right_intro(T2.pairEq(p, T2.TokPair{Some{a}, Some{y}}), T2.pairIn(p, T2.withFirst(a, rest)), later(m))

law with_first_in:
  for +a: Nat
  for bs: +List<Nat>
  for +b: Nat
  for +h: {Sets.natIn(b, bs) == True{} : Bool}
  {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.withFirst(a, bs)) == True{} : Bool}

def with_first_in(a, bs, b, h):
  match bs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{+y, +rest}:
      wf_pick(a, y, rest, b, Lemma.or_true_cases(Nat.is_eq(b, y), Sets.natIn(b, rest), h), m => with_first_in(a, rest, b, m))

def cross_pick(+x: Nat, +rest: +List<Nat>, +bs: +List<Nat>, +a: Nat, +b: Nat, +hb: {Sets.natIn(b, bs) == True{} : Bool},
  cases: Either<{Nat.is_eq(a, x) == True{} : Bool}, {Sets.natIn(a, rest) == True{} : Bool}>,
  later: {Sets.natIn(a, rest) == True{} : Bool} -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.cross(rest, bs)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.cross(x <> rest, bs)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      %Lemma.nat_eq_sound(a, x, e) : {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.joinPairs(T2.withFirst(_, bs), T2.cross(rest, bs))) == True{} : Bool}
      pair_join_left(T2.withFirst(a, bs), T2.cross(rest, bs), T2.TokPair{Some{a}, Some{b}}, with_first_in(a, bs, b, hb))
    case Inr{m}:
      pair_join_right(T2.withFirst(x, bs), T2.cross(rest, bs), T2.TokPair{Some{a}, Some{b}}, later(m))

law cross_in:
  for as: +List<Nat>
  for +bs: +List<Nat>
  for +a: Nat
  for +b: Nat
  for +ha: {Sets.natIn(a, as) == True{} : Bool}
  for +hb: {Sets.natIn(b, bs) == True{} : Bool}
  {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.cross(as, bs)) == True{} : Bool}

def cross_in(as, bs, a, b, ha, hb):
  match as:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(ha))
    case Con{+x, +rest}:
      cross_pick(x, rest, bs, a, b, hb, Lemma.or_true_cases(Nat.is_eq(a, x), Sets.natIn(a, rest), ha), m => cross_in(rest, bs, a, b, m, hb))

def wfm_pick(+a: Nat, +y: Maybe<&2, Nat>, +rest: +List<Maybe<&2, Nat>>, +b: Maybe<&2, Nat>,
  cases: Either<{T.maybeEq(b, y) == True{} : Bool}, {T.maybeIn(b, rest) == True{} : Bool}>,
  later: {T.maybeIn(b, rest) == True{} : Bool} -> {T2.pairIn(T2.TokPair{Some{a}, b}, T2.withFirstM(a, rest)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, b}, T2.withFirstM(a, y <> rest)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      +p = {T2.TokPair{Some{a}, b} : T2.TokPair}
      Lemma.or_true_left_intro(T2.pairEq(p, T2.TokPair{Some{a}, y}), T2.pairIn(p, T2.withFirstM(a, rest)),
        Lemma.and_true_intro(Nat.is_eq(a, a), T.maybeEq(b, y), Lemma.nat_eq_refl(a), e))
    case Inr{m}:
      +p = {T2.TokPair{Some{a}, b} : T2.TokPair}
      Lemma.or_true_right_intro(T2.pairEq(p, T2.TokPair{Some{a}, y}), T2.pairIn(p, T2.withFirstM(a, rest)), later(m))

law with_first_m_in:
  for +a: Nat
  for bs: +List<Maybe<&2, Nat>>
  for +b: Maybe<&2, Nat>
  for +h: {T.maybeIn(b, bs) == True{} : Bool}
  {T2.pairIn(T2.TokPair{Some{a}, b}, T2.withFirstM(a, bs)) == True{} : Bool}

def with_first_m_in(a, bs, b, h):
  match bs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{+y, +rest}:
      wfm_pick(a, y, rest, b, Lemma.or_true_cases(T.maybeEq(b, y), T.maybeIn(b, rest), h), m => with_first_m_in(a, rest, b, m))

def crossm_pick(+x: Nat, +rest: +List<Nat>, +bs: +List<Maybe<&2, Nat>>, +a: Nat, +b: Maybe<&2, Nat>, +hb: {T.maybeIn(b, bs) == True{} : Bool},
  cases: Either<{Nat.is_eq(a, x) == True{} : Bool}, {Sets.natIn(a, rest) == True{} : Bool}>,
  later: {Sets.natIn(a, rest) == True{} : Bool} -> {T2.pairIn(T2.TokPair{Some{a}, b}, T2.crossM(rest, bs)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, b}, T2.crossM(x <> rest, bs)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      %Lemma.nat_eq_sound(a, x, e) : {T2.pairIn(T2.TokPair{Some{a}, b}, T2.joinPairs(T2.withFirstM(_, bs), T2.crossM(rest, bs))) == True{} : Bool}
      pair_join_left(T2.withFirstM(a, bs), T2.crossM(rest, bs), T2.TokPair{Some{a}, b}, with_first_m_in(a, bs, b, hb))
    case Inr{m}:
      pair_join_right(T2.withFirstM(x, bs), T2.crossM(rest, bs), T2.TokPair{Some{a}, b}, later(m))

law cross_m_in:
  for as: +List<Nat>
  for +bs: +List<Maybe<&2, Nat>>
  for +a: Nat
  for +b: Maybe<&2, Nat>
  for +ha: {Sets.natIn(a, as) == True{} : Bool}
  for +hb: {T.maybeIn(b, bs) == True{} : Bool}
  {T2.pairIn(T2.TokPair{Some{a}, b}, T2.crossM(as, bs)) == True{} : Bool}

def cross_m_in(as, bs, a, b, ha, hb):
  match as:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(ha))
    case Con{+x, +rest}:
      crossm_pick(x, rest, bs, a, b, hb, Lemma.or_true_cases(Nat.is_eq(a, x), Sets.natIn(a, rest), ha), m => cross_m_in(rest, bs, a, b, m, hb))

# ======== THE TABLES AT A PRODUCTION ========

law one_closed_at:
  for g: +List<Core.Production>
  for p: Nat
  for +y: Nat
  for +ones: +List<T.FirstFact>
  for +nulls: +List<Nat>
  for +co: {T2.onesClosed(g, ones, nulls) == True{} : Bool}
  for +hl: {Core.lhsIs(g, p, y) == True{} : Bool}
  {Sets.allNatIn(T2.onesOfItems(Core.rhsOf(g, p), ones, nulls), T2.onesOf(y, ones)) == True{} : Bool}

def one_closed_at(g, p, y, ones, nulls, co, hl):
  match g p:
    case Nil{} +p0:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +here = {Sets.allNatIn(T2.onesOfItems(rhs, ones, nulls), T2.onesOf(lhs, ones)) : Bool}
      %Lemma.nat_eq_sound(lhs, y, hl) : {Sets.allNatIn(T2.onesOfItems(rhs, ones, nulls), T2.onesOf(_, ones)) == True{} : Bool}
      Lemma.and_true_left(here, T2.onesClosed(rest, ones, nulls), co)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +here = {Sets.allNatIn(T2.onesOfItems(rhs, ones, nulls), T2.onesOf(lhs, ones)) : Bool}
      one_closed_at(rest, n, y, ones, nulls, Lemma.and_true_right_side(here, T2.onesClosed(rest, ones, nulls), co), hl)

law pair_closed_at:
  for g: +List<Core.Production>
  for p: Nat
  for +y: Nat
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +nulls: +List<Nat>
  for +cp: {T2.pairsClosed(g, pairs, ones, firsts, nulls) == True{} : Bool}
  for +hl: {Core.lhsIs(g, p, y) == True{} : Bool}
  {T2.allPairsIn(T2.pairsOfItems(Core.rhsOf(g, p), pairs, ones, firsts, nulls), T2.pairsOf(y, pairs)) == True{} : Bool}

def pair_closed_at(g, p, y, pairs, ones, firsts, nulls, cp, hl):
  match g p:
    case Nil{} +p0:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +here = {T2.allPairsIn(T2.pairsOfItems(rhs, pairs, ones, firsts, nulls), T2.pairsOf(lhs, pairs)) : Bool}
      %Lemma.nat_eq_sound(lhs, y, hl) : {T2.allPairsIn(T2.pairsOfItems(rhs, pairs, ones, firsts, nulls), T2.pairsOf(_, pairs)) == True{} : Bool}
      Lemma.and_true_left(here, T2.pairsClosed(rest, pairs, ones, firsts, nulls), cp)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +here = {T2.allPairsIn(T2.pairsOfItems(rhs, pairs, ones, firsts, nulls), T2.pairsOf(lhs, pairs)) : Bool}
      pair_closed_at(rest, n, y, pairs, ones, firsts, nulls, Lemma.and_true_right_side(here, T2.pairsClosed(rest, pairs, ones, firsts, nulls), cp), hl)

law follow2_closed_at:
  for g: +List<Core.Production>
  for p: Nat
  for +y: Nat
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  for +c2: {T2.follows2Closed(g, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool}
  for +hl: {Core.lhsIs(g, p, y) == True{} : Bool}
  {T2.suffix2Ok(Core.rhsOf(g, p), y, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool}

def follow2_closed_at(g, p, y, pairs, ones, firsts, follows, f2, nulls, c2, hl):
  match g p:
    case Nil{} +p0:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +here = {T2.suffix2Ok(rhs, lhs, pairs, ones, firsts, follows, f2, nulls) : Bool}
      %Lemma.nat_eq_sound(lhs, y, hl) : {T2.suffix2Ok(rhs, _, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool}
      Lemma.and_true_left(here, T2.follows2Closed(rest, pairs, ones, firsts, follows, f2, nulls), c2)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +here = {T2.suffix2Ok(rhs, lhs, pairs, ones, firsts, follows, f2, nulls) : Bool}
      follow2_closed_at(rest, n, y, pairs, ones, firsts, follows, f2, nulls, Lemma.and_true_right_side(here, T2.follows2Closed(rest, pairs, ones, firsts, follows, f2, nulls), c2), hl)

law set2_at:
  for g: +List<Core.Production>
  for q: Nat
  for +z: Nat
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  for +hl: {Core.lhsIs(g, q, z) == True{} : Bool}
  {T2.setAt2(T2.predict2Sets(g, pairs, ones, firsts, follows, f2, nulls), q) == T2.predict2Of(Gll.lhsOf(g, q), Core.rhsOf(g, q), pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}

def set2_at(g, q, z, pairs, ones, firsts, follows, f2, nulls, hl):
  match g q:
    case Nil{} +q0:
      Empty.absurd({T2.setAt2(T2.predict2Sets([], pairs, ones, firsts, follows, f2, nulls), q0) == T2.predict2Of(Gll.lhsOf([], q0), Core.rhsOf([], q0), pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      set2_at(rest, n, z, pairs, ones, firsts, follows, f2, nulls, hl)

law start2_at:
  for g: +List<Core.Production>
  for q: Nat
  for +z: Nat
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +nulls: +List<Nat>
  for +hl: {Core.lhsIs(g, q, z) == True{} : Bool}
  {T2.setAt2(T2.start2Sets(g, pairs, ones, firsts, follows, nulls), q) == T2.start2Of(Gll.lhsOf(g, q), Core.rhsOf(g, q), pairs, ones, firsts, follows, nulls) : +List<T2.TokPair>}

def start2_at(g, q, z, pairs, ones, firsts, follows, nulls, hl):
  match g q:
    case Nil{} +q0:
      Empty.absurd({T2.setAt2(T2.start2Sets([], pairs, ones, firsts, follows, nulls), q0) == T2.start2Of(Gll.lhsOf([], q0), Core.rhsOf([], q0), pairs, ones, firsts, follows, nulls) : +List<T2.TokPair>}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      start2_at(rest, n, z, pairs, ones, firsts, follows, nulls, hl)

law head_suffix2:
  for +x: Nat
  for items: +List<Core.Sym>
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  {T2.setAt2(N.suffix2Sets(x, items, pairs, ones, firsts, follows, f2, nulls), 0n) == T2.predict2Of(x, items, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}

def head_suffix2(x, items, pairs, ones, firsts, follows, f2, nulls):
  match items:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      {==}

law suffix2_drop:
  for +x: Nat
  for items: +List<Core.Sym>
  for d: Nat
  for +sy: Core.Sym
  for +rest: +List<Core.Sym>
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  for +ie: {G.dropFrom(d, items) == sy <> rest : +List<Core.Sym>}
  {T2.setAt2(N.suffix2Sets(x, items, pairs, ones, firsts, follows, f2, nulls), 1n+d) == T2.predict2Of(x, rest, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}

def suffix2_drop(x, items, d, sy, rest, pairs, ones, firsts, follows, f2, nulls, ie):
  match items d:
    case Nil{} +d0:
      Empty.absurd({T2.setAt2(N.suffix2Sets(x, [], pairs, ones, firsts, follows, f2, nulls), 1n+d0) == T2.predict2Of(x, rest, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>},
        PN.nil_cons_s(sy, rest, Equal.trans(+List<Core.Sym>, [], G.dropFrom(d0, []), sy <> rest, Equal.sym(+List<Core.Sym>, G.dropFrom(d0, []), [], PN.drop_nil(d0)), ie)))
    case Con{+s1, +r1} 0n:
      +et = Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => PN.tailS(v), s1 <> r1, sy <> rest, ie)
      Equal.trans(+List<T2.TokPair>, T2.setAt2(N.suffix2Sets(x, r1, pairs, ones, firsts, follows, f2, nulls), 0n), T2.predict2Of(x, r1, pairs, ones, firsts, follows, f2, nulls), T2.predict2Of(x, rest, pairs, ones, firsts, follows, f2, nulls),
        head_suffix2(x, r1, pairs, ones, firsts, follows, f2, nulls), Equal.cong(+List<Core.Sym>, +List<T2.TokPair>, v => T2.predict2Of(x, v, pairs, ones, firsts, follows, f2, nulls), r1, rest, et))
    case Con{+s1, +r1} 1n+(+m):
      suffix2_drop(x, r1, m, sy, rest, pairs, ones, firsts, follows, f2, nulls, ie)

law conts2_at:
  for g: +List<Core.Production>
  for p: Nat
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  for +d: Nat
  for +sy: Core.Sym
  for +rest: +List<Core.Sym>
  for +ie: {G.dropFrom(d, Core.rhsOf(g, p)) == sy <> rest : +List<Core.Sym>}
  {T2.setAt2(N.conts2At(N.conts2Of(g, pairs, ones, firsts, follows, f2, nulls), p), 1n+d) == T2.predict2Of(Gll.lhsOf(g, p), rest, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}

def conts2_at(g, p, pairs, ones, firsts, follows, f2, nulls, d, sy, rest, ie):
  match g p:
    case Nil{} +p0:
      Empty.absurd({T2.setAt2(N.conts2At([], p0), 1n+d) == T2.predict2Of(Gll.lhsOf([], p0), rest, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>},
        PN.nil_cons_s(sy, rest, Equal.trans(+List<Core.Sym>, [], G.dropFrom(d, []), sy <> rest, Equal.sym(+List<Core.Sym>, G.dropFrom(d, []), [], PN.drop_nil(d)), ie)))
    case Con{Core.Production{+lhs, +rhs}, +rest2} 0n:
      suffix2_drop(lhs, rhs, d, sy, rest, pairs, ones, firsts, follows, f2, nulls, ie)
    case Con{Core.Production{+lhs, +rhs}, +rest2} 1n+(+n):
      conts2_at(rest2, n, pairs, ones, firsts, follows, f2, nulls, d, sy, rest, ie)

# ======== WHAT A FOREST READS FIRST ========

def tailN(xs: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      []
    case Con{x, +rest}:
      rest

def cons_tail(+a: Nat, +t: Nat, +l1: +List<Nat>, +l2: +List<Nat>, +e: {a <> l1 == t <> l2 : +List<Nat>}) -> {l1 == l2 : +List<Nat>}:
  Equal.cong(+List<Nat>, +List<Nat>, v => tailN(v), a <> l1, t <> l2, e)

def eq_is_true(+a: Nat, +k: Nat, +e: {a == k : Nat}) -> {Nat.is_eq(a, k) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  Lemma.nat_eq_refl(a)

def nat_in_by(+t: Nat, +a: Nat, +xs: +List<Nat>, +e: {t == a : Nat}, +h: {Sets.natIn(t, xs) == True{} : Bool}) -> {Sets.natIn(a, xs) == True{} : Bool}:
  %e : {Sets.natIn(_, xs) == True{} : Bool}
  h

# The need of a node that reads at least one token admits what its nonterminal reads.
def need_ok_one(+need: Core.Need, +t2: Nat, +r2: +List<Nat>, +cs: +List<Core.Tree>, +p: Nat,
  +ew: {Core.leaves(cs) == t2 <> r2 : +List<Nat>},
  +nk: {Core.needOk(need, Core.width(Core.Node{p, cs})) == True{} : Bool})
  -> {Core.needOk(need, List.length(&2, Nat, List.append(&2, Nat, t2 <> r2, []))) == True{} : Bool}:
  Equal.trans(Bool, Core.needOk(need, List.length(&2, Nat, List.append(&2, Nat, t2 <> r2, []))), Core.needOk(need, Core.width(Core.Node{p, cs})), True{},
    Equal.cong(+List<Nat>, Bool, v => Core.needOk(need, List.length(&2, Nat, List.append(&2, Nat, v, []))), t2 <> r2, Core.leaves(cs), Equal.sym(+List<Nat>, Core.leaves(cs), t2 <> r2, ew)), nk)

def pairs_by_need(need: Core.Need, +ps: +List<T2.TokPair>, +x: T2.TokPair, +n: Nat,
  +nk: {Core.needOk(need, 1n+n) == True{} : Bool},
  +h: {T2.pairIn(x, ps) == True{} : Bool}) -> {T2.pairIn(x, T2.pairsByNeed(need, ps)) == True{} : Bool}:
  match need:
    case Core.Nothing{}:
      Empty.absurd({T2.pairIn(x, []) == True{} : Bool}, Lemma.false_is_not_true(nk))
    case Core.Anything{}:
      h
    case Core.Something{}:
      h

def item_null(+p: Nat, +cs: +List<Core.Tree>, +y: Nat, +need: Core.Need, +grammar: +List<Core.Production>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +hd: {Bool.and(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p))) == True{} : Bool},
  +ew: {Core.leaves(cs) == [] : +List<Nat>}) -> {Sets.itemNull(Core.Nonterminal{y, need}, nulls) == True{} : Bool}:
  +s = {Core.Nonterminal{y, need} : Core.Sym}
  +zh = Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, []), Core.leaves(cs), [], ew)
  +one = Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p))), True{}, hd, {==})
  Lemma.and_true_left(Sets.itemNull(s, nulls), True{}, Rule.zero_nulls([Core.Node{p, cs}], [s], grammar, nulls, cn, one, zh))

def ts_after_nil(+cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +w: +List<Nat>, +ew: {Core.leaves(cs) == [] : +List<Nat>},
  +e: {List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)) == w : +List<Nat>}) -> {Core.leaves(ts) == w : +List<Nat>}:
  Equal.trans(+List<Nat>, Core.leaves(ts), List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)), w,
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(ts)), [], Core.leaves(cs), Equal.sym(+List<Nat>, Core.leaves(cs), [], ew)), e)

def ts_after_cons(+cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +t2: Nat, +r2: +List<Nat>, +w: +List<Nat>, +ew: {Core.leaves(cs) == t2 <> r2 : +List<Nat>},
  +e: {List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)) == w : +List<Nat>}) -> {t2 <> List.append(&2, Nat, r2, Core.leaves(ts)) == w : +List<Nat>}:
  Equal.trans(+List<Nat>, t2 <> List.append(&2, Nat, r2, Core.leaves(ts)), List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)), w,
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(ts)), t2 <> r2, Core.leaves(cs), Equal.sym(+List<Nat>, Core.leaves(cs), t2 <> r2, ew)), e)

# ---- One token ----

def ones_node2(r2: +List<Nat>, +t2: Nat, +p: Nat, +cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +y: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +grammar: +List<Core.Production>, +ones: +List<T.FirstFact>, +nulls: +List<Nat>, +a: Nat,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, p, y) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{p, cs})) == True{} : Bool},
  +ft: {Core.fits(ts, grammar, rest) == True{} : Bool},
  +ew: {Core.leaves(cs) == t2 <> r2 : +List<Nat>},
  +e: {t2 <> List.append(&2, Nat, r2, Core.leaves(ts)) == [a] : +List<Nat>},
  inCs: {Core.leaves(cs) == [t2] : +List<Nat>} -> {Sets.natIn(t2, T2.onesOfItems(Core.rhsOf(grammar, p), ones, nulls)) == True{} : Bool})
  -> {Sets.natIn(a, T2.onesOfItems(Core.Nonterminal{y, need} <> rest, ones, nulls)) == True{} : Bool}:
  match r2:
    case Nil{}:
      +ta = L.cons_head(t2, a, Core.leaves(ts), [], e)
      +lz = cons_tail(t2, a, Core.leaves(ts), [], e)
      +an = Rule.zero_nulls(ts, rest, grammar, nulls, cn, ft, lz)
      +in2 = PT.nat_all_member(T2.onesOfItems(Core.rhsOf(grammar, p), ones, nulls), T2.onesOf(y, ones), t2, one_closed_at(grammar, p, y, ones, nulls, co, hl), inCs(ew))
      +bn = PT.by_need_in(need, T2.onesOf(y, ones), a, List.length(&2, Nat, List.append(&2, Nat, [], [])), need_ok_one(need, t2, [], cs, p, ew, nk), nat_in_by(t2, a, T2.onesOf(y, ones), ta, in2))
      PT.nat_in_join_left(T.natsIf(Sets.allNull(rest, nulls), T.firstsByNeed(need, T2.onesOf(y, ones))), T.natsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.onesOfItems(rest, ones, nulls)), a,
        PT.nats_if_true(Sets.allNull(rest, nulls), T.firstsByNeed(need, T2.onesOf(y, ones)), a, an, bn))
    case Con{+t3, +r3}:
      Empty.absurd({Sets.natIn(a, T2.onesOfItems(Core.Nonterminal{y, need} <> rest, ones, nulls)) == True{} : Bool},
        L.cons_not_nil(t3, List.append(&2, Nat, r3, Core.leaves(ts)), cons_tail(t2, a, t3 <> List.append(&2, Nat, r3, Core.leaves(ts)), [], e)))

def ones_node(w: +List<Nat>, +p: Nat, +cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +y: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +grammar: +List<Core.Production>, +ones: +List<T.FirstFact>, +nulls: +List<Nat>, +a: Nat,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, p, y) == True{} : Bool},
  +hd: {Bool.and(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p))) == True{} : Bool},
  +ft: {Core.fits(ts, grammar, rest) == True{} : Bool},
  +ew: {Core.leaves(cs) == w : +List<Nat>},
  +e: {List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)) == [a] : +List<Nat>},
  inCs: @t2: Nat -> {Core.leaves(cs) == [t2] : +List<Nat>} -> {Sets.natIn(t2, T2.onesOfItems(Core.rhsOf(grammar, p), ones, nulls)) == True{} : Bool},
  inTs: {Core.leaves(ts) == [a] : +List<Nat>} -> {Sets.natIn(a, T2.onesOfItems(rest, ones, nulls)) == True{} : Bool})
  -> {Sets.natIn(a, T2.onesOfItems(Core.Nonterminal{y, need} <> rest, ones, nulls)) == True{} : Bool}:
  match w:
    case Nil{}:
      +sn = item_null(p, cs, y, need, grammar, nulls, cn, hd, ew)
      PT.nat_in_join_right(T.natsIf(Sets.allNull(rest, nulls), T.firstsByNeed(need, T2.onesOf(y, ones))), T.natsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.onesOfItems(rest, ones, nulls)), a,
        PT.nats_if_true(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.onesOfItems(rest, ones, nulls), a, sn, inTs(ts_after_nil(cs, ts, [a], ew, e))))
    case Con{+t2, +r2}:
      +nk = Lemma.and_true_right_side(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs})),
        Lemma.and_true_left(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p)), hd))
      ones_node2(r2, t2, p, cs, ts, y, need, rest, grammar, ones, nulls, a, cn, co, hl, nk, ft, ew, ts_after_cons(cs, ts, t2, r2, [a], ew, e), inCs(t2))

# A forest that reads exactly one token: it is one of the items' one-token strings.
law ones_in:
  for fs: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +grammar: +List<Core.Production>
  for +ones: +List<T.FirstFact>
  for +nulls: +List<Nat>
  for +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool}
  for +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool}
  for +a: Nat
  for +fit: {Core.fits(fs, grammar, items) == True{} : Bool}
  for +lv: {Core.leaves(fs) == [a] : +List<Nat>}
  {Sets.natIn(a, T2.onesOfItems(items, ones, nulls)) == True{} : Bool}

def ones_in(fs, items, grammar, ones, nulls, cn, co, a, fit, lv):
  match fs items:
    case Nil{} +its:
      Empty.absurd({Sets.natIn(a, T2.onesOfItems(its, ones, nulls)) == True{} : Bool}, L.cons_not_nil(a, [], Equal.sym(+List<Nat>, [], [a], lv)))
    case Con{Core.Leaf{+a2}, +ts} Con{Core.Terminal{+k}, +rest}:
      +ak = Lemma.nat_eq_sound(a2, k, Lemma.and_true_left(Nat.is_eq(a2, k), Core.fits(ts, grammar, rest), fit))
      +ta = L.cons_head(a2, a, Core.leaves(ts), [], lv)
      +lz = cons_tail(a2, a, Core.leaves(ts), [], lv)
      +an = Rule.zero_nulls(ts, rest, grammar, nulls, cn, Lemma.and_true_right_side(Nat.is_eq(a2, k), Core.fits(ts, grammar, rest), fit), lz)
      PT.nats_if_true(Sets.allNull(rest, nulls), [k], a, an,
        Lemma.or_true_left_intro(Nat.is_eq(a, k), False{}, eq_is_true(a, k, Equal.trans(Nat, a, a2, k, Equal.sym(Nat, a2, a, ta), ak))))
    case Con{Core.Leaf{+a2}, +ts} Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Leaf{+a2}, +ts} Con{Core.Nonterminal{+y, +need}, +rest}:
      Empty.absurd({Sets.natIn(a, T2.onesOfItems(Core.Nonterminal{y, need} <> rest, ones, nulls)) == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Con{Core.Terminal{+k}, +rest}:
      Empty.absurd({Sets.natIn(a, T.natsIf(Sets.allNull(rest, nulls), [k])) == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Con{Core.Nonterminal{+y, +need}, +rest}:
      +lh = {Core.lhsIs(grammar, p, y) : Bool}
      +nd = {Core.needOk(need, Core.width(Core.Node{p, cs})) : Bool}
      +fc = {Core.fits(cs, grammar, Core.rhsOf(grammar, p)) : Bool}
      +ft = {Core.fits(ts, grammar, rest) : Bool}
      +hd = Lemma.and_true_left(Bool.and(Bool.and(lh, nd), fc), ft, fit)
      +hl = Lemma.and_true_left(lh, nd, Lemma.and_true_left(Bool.and(lh, nd), fc, hd))
      +hc = Lemma.and_true_right_side(Bool.and(lh, nd), fc, hd)
      +htt = Lemma.and_true_right_side(Bool.and(Bool.and(lh, nd), fc), ft, fit)
      ones_node(Core.leaves(cs), p, cs, ts, y, need, rest, grammar, ones, nulls, a, cn, co, hl, hd, htt, {==}, lv,
        t2 => h => ones_in(cs, Core.rhsOf(grammar, p), grammar, ones, nulls, cn, co, t2, hc, h),
        h => ones_in(ts, rest, grammar, ones, nulls, cn, co, a, htt, h))

# ---- Two tokens ----

def pair_by(+t2: Nat, +t3: Nat, +a: Nat, +b: Nat, +xs: +List<T2.TokPair>, +e1: {t2 == a : Nat}, +e2: {t3 == b : Nat},
  +h: {T2.pairIn(T2.TokPair{Some{t2}, Some{t3}}, xs) == True{} : Bool}) -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, xs) == True{} : Bool}:
  %e1 : {T2.pairIn(T2.TokPair{Some{_}, Some{b}}, xs) == True{} : Bool}
  %e2 : {T2.pairIn(T2.TokPair{Some{t2}, Some{_}}, xs) == True{} : Bool}
  h

def pairs_node2(r2: +List<Nat>, +t2: Nat, +p: Nat, +cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +y: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +grammar: +List<Core.Production>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>, +a: Nat, +b: Nat, +r: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, p, y) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{p, cs})) == True{} : Bool},
  +hc: {Core.fits(cs, grammar, Core.rhsOf(grammar, p)) == True{} : Bool},
  +ft: {Core.fits(ts, grammar, rest) == True{} : Bool},
  +ew: {Core.leaves(cs) == t2 <> r2 : +List<Nat>},
  +e: {t2 <> List.append(&2, Nat, r2, Core.leaves(ts)) == a <> (b <> r) : +List<Nat>},
  inCs: @t3: Nat -> @r3: +List<Nat> -> {Core.leaves(cs) == t2 <> (t3 <> r3) : +List<Nat>} -> {T2.pairIn(T2.TokPair{Some{t2}, Some{t3}}, T2.pairsOfItems(Core.rhsOf(grammar, p), pairs, ones, firsts, nulls)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(Core.Nonterminal{y, need} <> rest, pairs, ones, firsts, nulls)) == True{} : Bool}:
  match r2:
    case Nil{}:
      +P = {T2.TokPair{Some{a}, Some{b}} : T2.TokPair}
      +A = {T2.pairsByNeed(need, T2.pairsOf(y, pairs)) : +List<T2.TokPair>}
      +F1 = {T.firstsByNeed(need, T2.onesOf(y, ones)) : +List<Nat>}
      +B = {T2.cross(F1, T.firstOfItems(rest, firsts, nulls)) : +List<T2.TokPair>}
      +C = {T2.pairsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.pairsOfItems(rest, pairs, ones, firsts, nulls)) : +List<T2.TokPair>}
      +ta = L.cons_head(t2, a, Core.leaves(ts), b <> r, e)
      +lt = cons_tail(t2, a, Core.leaves(ts), b <> r, e)
      +o1 = ones_in(cs, Core.rhsOf(grammar, p), grammar, ones, nulls, cn, co, t2, hc, ew)
      +o2 = PT.nat_all_member(T2.onesOfItems(Core.rhsOf(grammar, p), ones, nulls), T2.onesOf(y, ones), t2, one_closed_at(grammar, p, y, ones, nulls, co, hl), o1)
      +o3 = PT.by_need_in(need, T2.onesOf(y, ones), a, List.length(&2, Nat, List.append(&2, Nat, [], [])), need_ok_one(need, t2, [], cs, p, ew, nk), nat_in_by(t2, a, T2.onesOf(y, ones), ta, o2))
      +fi = PT.first_in(ts, rest, grammar, firsts, nulls, cn, cf, b, r, ft, lt)
      pair_join_right(A, T2.joinPairs(B, C), P, pair_join_left(B, C, P, cross_in(F1, T.firstOfItems(rest, firsts, nulls), a, b, o3, fi)))
    case Con{+t3, +r3}:
      +P = {T2.TokPair{Some{a}, Some{b}} : T2.TokPair}
      +A = {T2.pairsByNeed(need, T2.pairsOf(y, pairs)) : +List<T2.TokPair>}
      +B = {T2.cross(T.firstsByNeed(need, T2.onesOf(y, ones)), T.firstOfItems(rest, firsts, nulls)) : +List<T2.TokPair>}
      +C = {T2.pairsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.pairsOfItems(rest, pairs, ones, firsts, nulls)) : +List<T2.TokPair>}
      +ta = L.cons_head(t2, a, t3 <> List.append(&2, Nat, r3, Core.leaves(ts)), b <> r, e)
      +tl = cons_tail(t2, a, t3 <> List.append(&2, Nat, r3, Core.leaves(ts)), b <> r, e)
      +tb = L.cons_head(t3, b, List.append(&2, Nat, r3, Core.leaves(ts)), r, tl)
      +Q = {T2.TokPair{Some{t2}, Some{t3}} : T2.TokPair}
      +q1 = pair_all_member(T2.pairsOfItems(Core.rhsOf(grammar, p), pairs, ones, firsts, nulls), T2.pairsOf(y, pairs), Q, pair_closed_at(grammar, p, y, pairs, ones, firsts, nulls, cp, hl), inCs(t3, r3, ew))
      +q2 = pairs_by_need(need, T2.pairsOf(y, pairs), Q, List.length(&2, Nat, List.append(&2, Nat, t3 <> r3, [])), need_ok_one(need, t2, t3 <> r3, cs, p, ew, nk), q1)
      pair_join_left(A, T2.joinPairs(B, C), P, pair_by(t2, t3, a, b, A, ta, tb, q2))

def pairs_node(w: +List<Nat>, +p: Nat, +cs: +List<Core.Tree>, +ts: +List<Core.Tree>, +y: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +grammar: +List<Core.Production>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>, +a: Nat, +b: Nat, +r: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, p, y) == True{} : Bool},
  +hd: {Bool.and(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p))) == True{} : Bool},
  +ft: {Core.fits(ts, grammar, rest) == True{} : Bool},
  +ew: {Core.leaves(cs) == w : +List<Nat>},
  +e: {List.append(&2, Nat, Core.leaves(cs), Core.leaves(ts)) == a <> (b <> r) : +List<Nat>},
  inCs: @t2: Nat -> @t3: Nat -> @r3: +List<Nat> -> {Core.leaves(cs) == t2 <> (t3 <> r3) : +List<Nat>} -> {T2.pairIn(T2.TokPair{Some{t2}, Some{t3}}, T2.pairsOfItems(Core.rhsOf(grammar, p), pairs, ones, firsts, nulls)) == True{} : Bool},
  inTs: {Core.leaves(ts) == a <> (b <> r) : +List<Nat>} -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(rest, pairs, ones, firsts, nulls)) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(Core.Nonterminal{y, need} <> rest, pairs, ones, firsts, nulls)) == True{} : Bool}:
  match w:
    case Nil{}:
      +P = {T2.TokPair{Some{a}, Some{b}} : T2.TokPair}
      +A = {T2.pairsByNeed(need, T2.pairsOf(y, pairs)) : +List<T2.TokPair>}
      +B = {T2.cross(T.firstsByNeed(need, T2.onesOf(y, ones)), T.firstOfItems(rest, firsts, nulls)) : +List<T2.TokPair>}
      +C = {T2.pairsIf(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.pairsOfItems(rest, pairs, ones, firsts, nulls)) : +List<T2.TokPair>}
      +sn = item_null(p, cs, y, need, grammar, nulls, cn, hd, ew)
      pair_join_right(A, T2.joinPairs(B, C), P, pair_join_right(B, C, P,
        pairs_if_true(Sets.itemNull(Core.Nonterminal{y, need}, nulls), T2.pairsOfItems(rest, pairs, ones, firsts, nulls), P, sn, inTs(ts_after_nil(cs, ts, a <> (b <> r), ew, e)))))
    case Con{+t2, +r2}:
      +nk = Lemma.and_true_right_side(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs})),
        Lemma.and_true_left(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p)), hd))
      +hc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(grammar, p, y), Core.needOk(need, Core.width(Core.Node{p, cs}))), Core.fits(cs, grammar, Core.rhsOf(grammar, p)), hd)
      pairs_node2(r2, t2, p, cs, ts, y, need, rest, grammar, pairs, ones, firsts, nulls, a, b, r, cn, cf, co, cp, hl, nk, hc, ft, ew,
        ts_after_cons(cs, ts, t2, r2, a <> (b <> r), ew, e), inCs(t2))

# A forest that reads two tokens or more: its first two are a pair of the items.
law pairs_in:
  for fs: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +grammar: +List<Core.Production>
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +nulls: +List<Nat>
  for +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool}
  for +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool}
  for +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool}
  for +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool}
  for +a: Nat
  for +b: Nat
  for +r: +List<Nat>
  for +fit: {Core.fits(fs, grammar, items) == True{} : Bool}
  for +lv: {Core.leaves(fs) == a <> (b <> r) : +List<Nat>}
  {T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(items, pairs, ones, firsts, nulls)) == True{} : Bool}

def pairs_in(fs, items, grammar, pairs, ones, firsts, nulls, cn, cf, co, cp, a, b, r, fit, lv):
  match fs items:
    case Nil{} +its:
      Empty.absurd({T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(its, pairs, ones, firsts, nulls)) == True{} : Bool}, L.cons_not_nil(a, b <> r, Equal.sym(+List<Nat>, [], a <> (b <> r), lv)))
    case Con{Core.Leaf{+a2}, +ts} Con{Core.Terminal{+k}, +rest}:
      +ak = Lemma.nat_eq_sound(a2, k, Lemma.and_true_left(Nat.is_eq(a2, k), Core.fits(ts, grammar, rest), fit))
      +ta = L.cons_head(a2, a, Core.leaves(ts), b <> r, lv)
      +lt = cons_tail(a2, a, Core.leaves(ts), b <> r, lv)
      +fi = PT.first_in(ts, rest, grammar, firsts, nulls, cn, cf, b, r, Lemma.and_true_right_side(Nat.is_eq(a2, k), Core.fits(ts, grammar, rest), fit), lt)
      +eak = Equal.trans(Nat, a, a2, k, Equal.sym(Nat, a2, a, ta), ak)
      %Equal.sym(Nat, a, k, eak) : {T2.pairIn(T2.TokPair{Some{_}, Some{b}}, T2.withFirst(k, T.firstOfItems(rest, firsts, nulls))) == True{} : Bool}
      with_first_in(k, T.firstOfItems(rest, firsts, nulls), b, fi)
    case Con{Core.Leaf{+a2}, +ts} Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Leaf{+a2}, +ts} Con{Core.Nonterminal{+y, +need}, +rest}:
      Empty.absurd({T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.pairsOfItems(Core.Nonterminal{y, need} <> rest, pairs, ones, firsts, nulls)) == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Con{Core.Terminal{+k}, +rest}:
      Empty.absurd({T2.pairIn(T2.TokPair{Some{a}, Some{b}}, T2.withFirst(k, T.firstOfItems(rest, firsts, nulls))) == True{} : Bool}, Lemma.false_is_not_true(fit))
    case Con{Core.Node{+p, +cs}, +ts} Con{Core.Nonterminal{+y, +need}, +rest}:
      +lh = {Core.lhsIs(grammar, p, y) : Bool}
      +nd = {Core.needOk(need, Core.width(Core.Node{p, cs})) : Bool}
      +fc = {Core.fits(cs, grammar, Core.rhsOf(grammar, p)) : Bool}
      +ft = {Core.fits(ts, grammar, rest) : Bool}
      +hd = Lemma.and_true_left(Bool.and(Bool.and(lh, nd), fc), ft, fit)
      +hl = Lemma.and_true_left(lh, nd, Lemma.and_true_left(Bool.and(lh, nd), fc, hd))
      +hc = Lemma.and_true_right_side(Bool.and(lh, nd), fc, hd)
      +htt = Lemma.and_true_right_side(Bool.and(Bool.and(lh, nd), fc), ft, fit)
      pairs_node(Core.leaves(cs), p, cs, ts, y, need, rest, grammar, pairs, ones, firsts, nulls, a, b, r, cn, cf, co, cp, hl, hd, htt, {==}, lv,
        t2 => t3 => r3 => h => pairs_in(cs, Core.rhsOf(grammar, p), grammar, pairs, ones, firsts, nulls, cn, cf, co, cp, t2, t3, r3, hc, h),
        h => pairs_in(ts, rest, grammar, pairs, ones, firsts, nulls, cn, cf, co, cp, a, b, r, htt, h))

# ======== THE TWO TOKENS AT THE START OF A FOREST ========

# A forest that reads one token or more: the two tokens at its start are a pair of its items, or
# its one token and what follows y.
def lead2_one(r: +List<Nat>, +t: Nat, +ts: +List<Core.Tree>, +items: +List<Core.Sym>, +y: Nat, +at: Nat, +grammar: +List<Core.Production>, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +ew: {Core.leaves(ts) == t <> r : +List<Nat>},
  +rt: {Core.reads(ts, grammar, items, input, at) == True{} : Bool},
  +pf: {T.followHas(y, Core.tokAt(input, G.endOf(ts, at)), follows) == True{} : Bool})
  -> {T2.pairIn(T2.TokPair{Core.tokAt(input, at), Core.tokAt(input, 1n+at)}, T2.start2Of(y, items, pairs, ones, firsts, follows, nulls)) == True{} : Bool}:
  match r:
    case Nil{}:
      +PA = {T2.pairsOfItems(items, pairs, ones, firsts, nulls) : +List<T2.TokPair>}
      +PB = {T2.crossM(T2.onesOfItems(items, ones, nulls), T.followsOf(y, follows)) : +List<T2.TokPair>}
      +fit = D.reads_fits(ts, items, grammar, input, at, rt)
      +tk = L.reads_head(ts, items, grammar, input, at, t, [], rt, ew)
      +ee = Equal.trans(Nat, G.endOf(ts, at), Nat.add(at, List.length(&2, Nat, Core.leaves(ts))), 1n+at, G.end_eq(ts, at),
        Equal.trans(Nat, Nat.add(at, List.length(&2, Nat, Core.leaves(ts))), Nat.add(at, 1n), 1n+at,
          Equal.cong(+List<Nat>, Nat, v => Nat.add(at, List.length(&2, Nat, v)), Core.leaves(ts), [t], ew), Lemma.add_one_right(at)))
      +f1 = Equal.trans(Bool, T.followHas(y, Core.tokAt(input, 1n+at), follows), T.followHas(y, Core.tokAt(input, G.endOf(ts, at)), follows), True{},
        Equal.cong(Nat, Bool, v => T.followHas(y, Core.tokAt(input, v), follows), 1n+at, G.endOf(ts, at), Equal.sym(Nat, G.endOf(ts, at), 1n+at, ee)), pf)
      +o = ones_in(ts, items, grammar, ones, nulls, cn, co, t, fit, ew)
      +cm = cross_m_in(T2.onesOfItems(items, ones, nulls), T.followsOf(y, follows), t, Core.tokAt(input, 1n+at), o, f1)
      %Equal.sym(Maybe<&2, Nat>, Core.tokAt(input, at), Some{t}, tk) : {T2.pairIn(T2.TokPair{_, Core.tokAt(input, 1n+at)}, T2.joinPairs(PA, PB)) == True{} : Bool}
      pair_join_right(PA, PB, T2.TokPair{Some{t}, Core.tokAt(input, 1n+at)}, cm)
    case Con{+u, +r3}:
      +PA = {T2.pairsOfItems(items, pairs, ones, firsts, nulls) : +List<T2.TokPair>}
      +PB = {T2.crossM(T2.onesOfItems(items, ones, nulls), T.followsOf(y, follows)) : +List<T2.TokPair>}
      +fit = D.reads_fits(ts, items, grammar, input, at, rt)
      +tk = L.reads_head(ts, items, grammar, input, at, t, u <> r3, rt, ew)
      +sp = Sp.reads_spells(ts, items, grammar, input, at, rt)
      +sp2 = Equal.trans(Bool, Sp.spells(t <> (u <> r3), input, at), Sp.spells(Core.leaves(ts), input, at), True{},
        Equal.cong(+List<Nat>, Bool, v => Sp.spells(v, input, at), t <> (u <> r3), Core.leaves(ts), Equal.sym(+List<Nat>, Core.leaves(ts), t <> (u <> r3), ew)), sp)
      +s3 = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, at), t), Sp.spells(u <> r3, input, 1n+at), sp2)
      +tu = L.tok_is_some(Core.tokAt(input, 1n+at), u, Lemma.and_true_left(Core.tokIs(Core.tokAt(input, 1n+at), u), Sp.spells(r3, input, 1n+(1n+at)), s3))
      +pi = pairs_in(ts, items, grammar, pairs, ones, firsts, nulls, cn, cf, co, cp, t, u, r3, fit, ew)
      %Equal.sym(Maybe<&2, Nat>, Core.tokAt(input, at), Some{t}, tk) : {T2.pairIn(T2.TokPair{_, Core.tokAt(input, 1n+at)}, T2.joinPairs(PA, PB)) == True{} : Bool}
      %Equal.sym(Maybe<&2, Nat>, Core.tokAt(input, 1n+at), Some{u}, tu) : {T2.pairIn(T2.TokPair{Some{t}, _}, T2.joinPairs(PA, PB)) == True{} : Bool}
      pair_join_left(PA, PB, T2.TokPair{Some{t}, Some{u}}, pi)

# THE TWO TOKENS AT THE START OF A FOREST, given what follows it: the forest reads two tokens
# or more, one, or none.
def cont2_in(w: +List<Nat>, +ts: +List<Core.Tree>, +items: +List<Core.Sym>, +y: Nat, +at: Nat, +grammar: +List<Core.Production>, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +ew: {Core.leaves(ts) == w : +List<Nat>},
  +rt: {Core.reads(ts, grammar, items, input, at) == True{} : Bool},
  +pf: {T.followHas(y, Core.tokAt(input, G.endOf(ts, at)), follows) == True{} : Bool},
  +pf2: {T2.pairIn(T2.laAt(input, G.endOf(ts, at)), T2.pairsOf(y, f2)) == True{} : Bool})
  -> {T2.pairIn(T2.laAt(input, at), T2.predict2Of(y, items, pairs, ones, firsts, follows, f2, nulls)) == True{} : Bool}:
  match w:
    case Nil{}:
      +S = {T2.start2Of(y, items, pairs, ones, firsts, follows, nulls) : +List<T2.TokPair>}
      +PC = {T2.pairsIf(Sets.allNull(items, nulls), T2.pairsOf(y, f2)) : +List<T2.TokPair>}
      +fit = D.reads_fits(ts, items, grammar, input, at, rt)
      +an = Rule.zero_nulls(ts, items, grammar, nulls, cn, fit, ew)
      +ee = Equal.trans(Nat, G.endOf(ts, at), Nat.add(at, List.length(&2, Nat, Core.leaves(ts))), at, G.end_eq(ts, at),
        Equal.trans(Nat, Nat.add(at, List.length(&2, Nat, Core.leaves(ts))), Nat.add(at, 0n), at,
          Equal.cong(+List<Nat>, Nat, v => Nat.add(at, List.length(&2, Nat, v)), Core.leaves(ts), [], ew), Lemma.add_zero_right(at)))
      +h = Equal.trans(Bool, T2.pairIn(T2.laAt(input, at), T2.pairsOf(y, f2)), T2.pairIn(T2.laAt(input, G.endOf(ts, at)), T2.pairsOf(y, f2)), True{},
        Equal.cong(Nat, Bool, v => T2.pairIn(T2.laAt(input, v), T2.pairsOf(y, f2)), at, G.endOf(ts, at), Equal.sym(Nat, G.endOf(ts, at), at, ee)), pf2)
      pair_join_right(S, PC, T2.laAt(input, at), pairs_if_true(Sets.allNull(items, nulls), T2.pairsOf(y, f2), T2.laAt(input, at), an, h))
    case Con{+t, +r}:
      +S = {T2.start2Of(y, items, pairs, ones, firsts, follows, nulls) : +List<T2.TokPair>}
      +PC = {T2.pairsIf(Sets.allNull(items, nulls), T2.pairsOf(y, f2)) : +List<T2.TokPair>}
      pair_join_left(S, PC, T2.laAt(input, at), lead2_one(r, t, ts, items, y, at, grammar, input, pairs, ones, firsts, follows, nulls, cn, cf, co, cp, ew, rt, pf))

# ======== A NODE IS ADMITTED, AND SO IS ITS CALLER'S RESUME ========

def in_set_eq(+la: T2.TokPair, +a: +List<T2.TokPair>, +b: +List<T2.TokPair>, +e: {a == b : +List<T2.TokPair>},
  +h: {T2.pairIn(la, b) == True{} : Bool}) -> {T2.pairIn(la, a) == True{} : Bool}:
  %Equal.sym(+List<T2.TokPair>, a, b, e) : {T2.pairIn(la, _) == True{} : Bool}
  h

def NP2(+grammar: +List<Core.Production>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>) -> N.NPred:
  N.byNeed2Of(grammar, pairs, ones, firsts, follows, f2, nulls)

# A node of q (lhs z) at k is admitted by the LL(2) predictor for the need of its item, given
# what follows it.
def need2_admits(need: Core.Need, w: +List<Nat>, +grammar: +List<Core.Production>, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>,
  +q: Nat, +z: Nat, +ch: +List<Core.Tree>, +k: Nat,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, q, z) == True{} : Bool},
  +ew: {Core.leaves(ch) == w : +List<Nat>},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +rc: {Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k) == True{} : Bool},
  +pfc: {T.followHas(z, Core.tokAt(input, G.endOf(ch, k)), follows) == True{} : Bool},
  +pf2c: {T2.pairIn(T2.laAt(input, G.endOf(ch, k)), T2.pairsOf(z, f2)) == True{} : Bool})
  -> {N.admitsBy(NP2(grammar, pairs, ones, firsts, follows, f2, nulls), need, q, T2.laAt(input, k)) == True{} : Bool}:
  match need:
    case Core.Something{}:
      match w:
        case Nil{}:
          +c = Equal.cong(+List<Nat>, Bool, v => Core.needOk(Core.Something{}, List.length(&2, Nat, List.append(&2, Nat, v, []))), Core.leaves(ch), [], ew)
          Empty.absurd({T2.pairIn(T2.laAt(input, k), T2.setAt2(T2.start2Sets(grammar, pairs, ones, firsts, follows, nulls), q)) == True{} : Bool},
            Lemma.false_is_not_true(Equal.trans(Bool, False{}, Core.needOk(Core.Something{}, Core.width(Core.Node{q, ch})), True{},
              Equal.sym(Bool, Core.needOk(Core.Something{}, Core.width(Core.Node{q, ch})), False{}, c), nk)))
        case Con{+t, +r}:
          +ez = Equal.cong(Nat, +List<T2.TokPair>, v => T2.start2Of(v, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, nulls), Gll.lhsOf(grammar, q), z, G.lhs_of(grammar, q, z, hl))
          +es = Equal.trans(+List<T2.TokPair>, T2.setAt2(T2.start2Sets(grammar, pairs, ones, firsts, follows, nulls), q), T2.start2Of(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), pairs, ones, firsts, follows, nulls),
            T2.start2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, nulls), start2_at(grammar, q, z, pairs, ones, firsts, follows, nulls, hl), ez)
          in_set_eq(T2.laAt(input, k), T2.setAt2(T2.start2Sets(grammar, pairs, ones, firsts, follows, nulls), q), T2.start2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, nulls), es,
            lead2_one(r, t, ch, Core.rhsOf(grammar, q), z, k, grammar, input, pairs, ones, firsts, follows, nulls, cn, cf, co, cp, ew, rc, pfc))
    case Core.Anything{}:
      +ez = Equal.cong(Nat, +List<T2.TokPair>, v => T2.predict2Of(v, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), Gll.lhsOf(grammar, q), z, G.lhs_of(grammar, q, z, hl))
      +es = Equal.trans(+List<T2.TokPair>, T2.setAt2(T2.predict2Sets(grammar, pairs, ones, firsts, follows, f2, nulls), q), T2.predict2Of(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls),
        T2.predict2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), set2_at(grammar, q, z, pairs, ones, firsts, follows, f2, nulls, hl), ez)
      in_set_eq(T2.laAt(input, k), T2.setAt2(T2.predict2Sets(grammar, pairs, ones, firsts, follows, f2, nulls), q), T2.predict2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), es,
        cont2_in(w, ch, Core.rhsOf(grammar, q), z, k, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, co, cp, ew, rc, pfc, pf2c))
    case Core.Nothing{}:
      +ez = Equal.cong(Nat, +List<T2.TokPair>, v => T2.predict2Of(v, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), Gll.lhsOf(grammar, q), z, G.lhs_of(grammar, q, z, hl))
      +es = Equal.trans(+List<T2.TokPair>, T2.setAt2(T2.predict2Sets(grammar, pairs, ones, firsts, follows, f2, nulls), q), T2.predict2Of(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls),
        T2.predict2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), set2_at(grammar, q, z, pairs, ones, firsts, follows, f2, nulls, hl), ez)
      in_set_eq(T2.laAt(input, k), T2.setAt2(T2.predict2Sets(grammar, pairs, ones, firsts, follows, f2, nulls), q), T2.predict2Of(z, Core.rhsOf(grammar, q), pairs, ones, firsts, follows, f2, nulls), es,
        cont2_in(w, ch, Core.rhsOf(grammar, q), z, k, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, co, cp, ew, rc, pfc, pf2c))

# ======== THE WALK ========

law admits_walk2:
  for fs: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +pairs: +List<T2.PairFact>
  for +ones: +List<T.FirstFact>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +f2: +List<T2.PairFact>
  for +nulls: +List<Nat>
  for +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool}
  for +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool}
  for +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool}
  for +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool}
  for +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool}
  for +c2: {T2.follows2Closed(grammar, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool}
  for +k: Nat
  for +rd: {Core.reads(fs, grammar, items, input, k) == True{} : Bool}
  for +p: Nat
  for +d: Nat
  for +y: Nat
  for +ie: {G.dropFrom(d, Core.rhsOf(grammar, p)) == items : +List<Core.Sym>}
  for +hy: {Gll.lhsOf(grammar, p) == y : Nat}
  for +pf: {T.followHas(y, Core.tokAt(input, G.endOf(fs, k)), follows) == True{} : Bool}
  for +pf2: {T2.pairIn(T2.laAt(input, G.endOf(fs, k)), T2.pairsOf(y, f2)) == True{} : Bool}
  for +sk: {T.suffixOk(items, y, firsts, follows, nulls) == True{} : Bool}
  for +sk2: {T2.suffix2Ok(items, y, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool}
  {N.admitsAllN(fs, items, p, d, grammar, NP2(grammar, pairs, ones, firsts, follows, f2, nulls), input, k) == True{} : Bool}

def admits_walk2(fs, items, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, co, cp, c2, k, rd, p, d, y, ie, hy, pf, pf2, sk, sk2):
  match fs items:
    case Nil{} +its:
      {==}
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k)) : Bool}
      +rt = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, rd))
      +skt = Lemma.and_true_right_side(T.itemOk(Core.Terminal{t}, rest, y, firsts, follows, nulls), T.suffixOk(rest, y, firsts, follows, nulls), sk)
      +sk2t = Lemma.and_true_right_side(T2.item2Ok(Core.Terminal{t}, rest, y, pairs, ones, firsts, follows, f2, nulls), T2.suffix2Ok(rest, y, pairs, ones, firsts, follows, f2, nulls), sk2)
      admits_walk2(ts, rest, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, co, cp, c2, 1n+k, rt,
        p, 1n+d, y, G.drop_next(Core.rhsOf(grammar, p), d, Core.Terminal{t}, rest, ie), hy, pf, pf2, skt, sk2t)
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+z, +need}, +rest}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+t}, +rest}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+z, +need}, +rest}:
      +np = {NP2(grammar, pairs, ones, firsts, follows, f2, nulls) : N.NPred}
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      +head = {Bool.and(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch}))) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads(ts, grammar, rest, input, far), rd)
      +hl = Lemma.and_true_left(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch})), Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left))
      +nk = Lemma.and_true_right_side(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch})), Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left))
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, grammar, rest, input, far), rd)
      # what follows the child: FOLLOW (PROOF_TABLES.bend), and FOLLOW2 by its rule at the item
      +item = {T.itemOk(Core.Nonterminal{z, need}, rest, y, firsts, follows, nulls) : Bool}
      +hi = Lemma.and_true_left(item, T.suffixOk(rest, y, firsts, follows, nulls), sk)
      +skt = Lemma.and_true_right_side(item, T.suffixOk(rest, y, firsts, follows, nulls), sk)
      +item2 = {T2.item2Ok(Core.Nonterminal{z, need}, rest, y, pairs, ones, firsts, follows, f2, nulls) : Bool}
      +hi2 = Lemma.and_true_left(item2, T2.suffix2Ok(rest, y, pairs, ones, firsts, follows, f2, nulls), sk2)
      +sk2t = Lemma.and_true_right_side(item2, T2.suffix2Ok(rest, y, pairs, ones, firsts, follows, f2, nulls), sk2)
      +ec = Equal.trans(Nat, G.endOf(ch, k), Nat.add(k, List.length(&2, Nat, Core.leaves(ch))), far, G.end_eq(ch, k),
        Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves(ch), List.append(&2, Nat, Core.leaves(ch), []), Equal.sym(+List<Nat>, List.append(&2, Nat, Core.leaves(ch), []), Core.leaves(ch), Lemma.append_nil_right(Core.leaves(ch)))))
      +childFol = PT.child_follow(Core.leaves(ts), ts, rest, z, y, far, grammar, input, firsts, follows, nulls, cn, cf, {==}, rt, hi, pf)
      +pfc = Equal.trans(Bool, T.followHas(z, Core.tokAt(input, G.endOf(ch, k)), follows), T.followHas(z, Core.tokAt(input, far), follows), True{},
        Equal.cong(Nat, Bool, v => T.followHas(z, Core.tokAt(input, v), follows), G.endOf(ch, k), far, ec), childFol)
      +c2in = cont2_in(Core.leaves(ts), ts, rest, y, far, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, co, cp, {==}, rt, pf, pf2)
      +P2 = {T2.predict2Of(y, rest, pairs, ones, firsts, follows, f2, nulls) : +List<T2.TokPair>}
      +far2 = pair_all_member(P2, T2.pairsOf(z, f2), T2.laAt(input, far), hi2, c2in)
      +pf2c = Equal.trans(Bool, T2.pairIn(T2.laAt(input, G.endOf(ch, k)), T2.pairsOf(z, f2)), T2.pairIn(T2.laAt(input, far), T2.pairsOf(z, f2)), True{},
        Equal.cong(Nat, Bool, v => T2.pairIn(T2.laAt(input, v), T2.pairsOf(z, f2)), G.endOf(ch, k), far, ec), far2)
      # the node, and the caller's resume after it
      +adn = need2_admits(need, Core.leaves(ch), grammar, input, pairs, ones, firsts, follows, f2, nulls, q, z, ch, k, cn, cf, co, cp, hl, {==}, nk, rc, pfc, pf2c)
      +cs2 = Equal.trans(+List<T2.TokPair>, T2.setAt2(N.conts2At(N.conts2Of(grammar, pairs, ones, firsts, follows, f2, nulls), p), 1n+d), T2.predict2Of(Gll.lhsOf(grammar, p), rest, pairs, ones, firsts, follows, f2, nulls), P2,
        conts2_at(grammar, p, pairs, ones, firsts, follows, f2, nulls, d, Core.Nonterminal{z, need}, rest, ie),
        Equal.cong(Nat, +List<T2.TokPair>, v => T2.predict2Of(v, rest, pairs, ones, firsts, follows, f2, nulls), Gll.lhsOf(grammar, p), y, hy))
      +kont = in_set_eq(T2.laAt(input, far), T2.setAt2(N.conts2At(N.conts2Of(grammar, pairs, ones, firsts, follows, f2, nulls), p), 1n+d), P2, cs2, c2in)
      +aC = {N.admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, np, input, k) : Bool}
      +aT = {N.admitsAllN(ts, rest, p, 1n+d, grammar, np, input, far) : Bool}
      Lemma.and_true_intro(Bool.and(N.admitsBy(np, need, q, T2.laAt(input, k)), N.contAdmits(np, p, 1n+d, T2.laAt(input, far))), Bool.and(aC, aT),
        Lemma.and_true_intro(N.admitsBy(np, need, q, T2.laAt(input, k)), N.contAdmits(np, p, 1n+d, T2.laAt(input, far)), adn, kont),
        Lemma.and_true_intro(aC, aT,
          admits_walk2(ch, Core.rhsOf(grammar, q), grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, co, cp, c2, k, rc,
            q, 0n, z, {==}, G.lhs_of(grammar, q, z, hl), pfc, pf2c, PT.follow_closed_at(grammar, q, z, firsts, follows, nulls, cfo, hl),
            follow2_closed_at(grammar, q, z, pairs, ones, firsts, follows, f2, nulls, c2, hl)),
          admits_walk2(ts, rest, grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, co, cp, c2, far, rt,
            p, 1n+d, y, G.drop_next(Core.rhsOf(grammar, p), d, Core.Nonterminal{z, need}, rest, ie), hy, pf, pf2, skt, sk2t)))

# ======== THE ROOT ========

law tok_past:
  for input: +List<Nat>
  {Core.tokAt(input, 1n+List.length(&2, Nat, input)) == None{} : Maybe<&2, Nat>}

def tok_past(input):
  match input:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      tok_past(xs)

# After the whole input: the end, twice.
def la_end(+input: +List<Nat>) -> {T2.laAt(input, List.length(&2, Nat, input)) == T2.TokPair{None{}, None{}} : T2.TokPair}:
  +n = {List.length(&2, Nat, input) : Nat}
  Equal.trans(T2.TokPair, T2.TokPair{Core.tokAt(input, n), Core.tokAt(input, 1n+n)}, T2.TokPair{None{}, Core.tokAt(input, 1n+n)}, T2.TokPair{None{}, None{}},
    Equal.cong(Maybe<&2, Nat>, T2.TokPair, v => T2.TokPair{v, Core.tokAt(input, 1n+n)}, Core.tokAt(input, n), None{}, PT.tok_end(input)),
    Equal.cong(Maybe<&2, Nat>, T2.TokPair, v => T2.TokPair{None{}, v}, Core.tokAt(input, 1n+n), None{}, tok_past(input)))

def admits_root2(+grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +c2: {T2.follows2Closed(grammar, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool},
  +cs2: {T2.pairIn(T2.TokPair{None{}, None{}}, T2.pairsOf(start, f2)) == True{} : Bool},
  tree: Core.Tree,
  +rr: {Core.reads([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +rl: {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat})
  -> {N.admitsRoot(tree, grammar, NP2(grammar, pairs, ones, firsts, follows, f2, nulls), input) == True{} : Bool}:
  match tree:
    case Core.Leaf{+a}:
      {==}
    case Core.Node{+q, +ch}:
      +t = {Core.Node{q, ch} : Core.Tree}
      +w = {Core.width(t) : Nat}
      +head = {Bool.and(Core.lhsIs(grammar, q, start), True{}) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads([], grammar, [], input, Nat.add(0n, w)), rr)
      +hl = Lemma.and_true_left(Core.lhsIs(grammar, q, start), True{}, Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left))
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left)
      +e1 = Equal.trans(Nat, G.endOf(ch, 0n), List.length(&2, Nat, Core.leaves([t])), List.length(&2, Nat, input),
        Equal.trans(Nat, G.endOf(ch, 0n), G.endOf([t], 0n), List.length(&2, Nat, Core.leaves([t])), G.end_node(q, ch, 0n), G.end_eq([t], 0n)), rl)
      +te = Equal.trans(Maybe<&2, Nat>, Core.tokAt(input, G.endOf(ch, 0n)), Core.tokAt(input, List.length(&2, Nat, input)), None{},
        Equal.cong(Nat, Maybe<&2, Nat>, v => Core.tokAt(input, v), G.endOf(ch, 0n), List.length(&2, Nat, input), e1), PT.tok_end(input))
      +pf0 = Equal.trans(Bool, T.followHas(start, Core.tokAt(input, G.endOf(ch, 0n)), follows), T.followHas(start, None{}, follows), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => T.followHas(start, v, follows), Core.tokAt(input, G.endOf(ch, 0n)), None{}, te), cs)
      +le = Equal.trans(T2.TokPair, T2.laAt(input, G.endOf(ch, 0n)), T2.laAt(input, List.length(&2, Nat, input)), T2.TokPair{None{}, None{}},
        Equal.cong(Nat, T2.TokPair, v => T2.laAt(input, v), G.endOf(ch, 0n), List.length(&2, Nat, input), e1), la_end(input))
      +pf20 = Equal.trans(Bool, T2.pairIn(T2.laAt(input, G.endOf(ch, 0n)), T2.pairsOf(start, f2)), T2.pairIn(T2.TokPair{None{}, None{}}, T2.pairsOf(start, f2)), True{},
        Equal.cong(T2.TokPair, Bool, v => T2.pairIn(v, T2.pairsOf(start, f2)), T2.laAt(input, G.endOf(ch, 0n)), T2.TokPair{None{}, None{}}, le), cs2)
      +np = {NP2(grammar, pairs, ones, firsts, follows, f2, nulls) : N.NPred}
      Lemma.and_true_intro(N.admitsBy(np, Core.Anything{}, q, T2.laAt(input, 0n)), N.admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, np, input, 0n),
        need2_admits(Core.Anything{}, Core.leaves(ch), grammar, input, pairs, ones, firsts, follows, f2, nulls, q, start, ch, 0n, cn, cf, co, cp, hl, {==}, {==}, rc, pf0, pf20),
        admits_walk2(ch, Core.rhsOf(grammar, q), grammar, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, co, cp, c2, 0n, rc,
          q, 0n, start, {==}, G.lhs_of(grammar, q, start, hl), pf0, pf20, PT.follow_closed_at(grammar, q, start, firsts, follows, nulls, cfo, hl),
          follow2_closed_at(grammar, q, start, pairs, ones, firsts, follows, f2, nulls, c2, hl)))

# ======== THE LAW ========

def tables2_sound(+grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +co: {T2.onesClosed(grammar, ones, nulls) == True{} : Bool},
  +cp: {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) == True{} : Bool},
  +c2: {T2.follows2Closed(grammar, pairs, ones, firsts, follows, f2, nulls) == True{} : Bool},
  +cs2: {T2.pairIn(T2.TokPair{None{}, None{}}, T2.pairsOf(start, f2)) == True{} : Bool},
  +tree: Core.Tree, pt: Core.ParseTree(grammar, start, input, tree))
  -> {N.admitsRoot(tree, grammar, NP2(grammar, pairs, ones, firsts, follows, f2, nulls), input) == True{} : Bool}:
  match pt:
    case (+rr, +rl):
      admits_root2(grammar, start, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, cs, co, cp, c2, cs2, tree, rr, rl)

def Tables1(+grammar: +List<Core.Production>, +start: Nat, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>) -> Bool:
  Pr.tablesClosed(grammar, start, nulls, firsts, follows)

def Tables2(+grammar: +List<Core.Production>, +start: Nat, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>) -> Bool:
  T2.tables2Closed(grammar, start, pairs, ones, firsts, follows, f2, nulls)

def tables2_pick(b: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +f2: +List<T2.PairFact>, +nulls: +List<Nat>,
  +steps: +List<Core.Bsr>, +set: +List<Core.Bsr>,
  +eb: {b == Bool.and(Tables1(grammar, start, nulls, firsts, follows), Tables2(grammar, start, pairs, ones, firsts, follows, f2, nulls)) : Bool},
  +e: {N.tablesPick(b, fuel, grammar, start, input, NP2(grammar, pairs, ones, firsts, follows, f2, nulls), steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>})
  -> Core.EveryParseStep(grammar, start, input, set):
  match b:
    case True{}:
      +ok = Equal.sym(Bool, True{}, Bool.and(Tables1(grammar, start, nulls, firsts, follows), Tables2(grammar, start, pairs, ones, firsts, follows, f2, nulls)), eb)
      +t1 = Lemma.and_true_left(Tables1(grammar, start, nulls, firsts, follows), Tables2(grammar, start, pairs, ones, firsts, follows, f2, nulls), ok)
      +t2 = Lemma.and_true_right_side(Tables1(grammar, start, nulls, firsts, follows), Tables2(grammar, start, pairs, ones, firsts, follows, f2, nulls), ok)
      +a1 = {Sets.nullsClosed(grammar, nulls) : Bool}
      +a2 = {T.firstsClosed(grammar, firsts, nulls) : Bool}
      +a3 = {T.followsClosed(grammar, firsts, follows, nulls) : Bool}
      +a4 = {T.followHas(start, None{}, follows) : Bool}
      +a5 = {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) : Bool}
      +r1 = Lemma.and_true_right_side(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), t1)
      +r2 = Lemma.and_true_right_side(a2, Bool.and(a3, Bool.and(a4, a5)), r1)
      +r3 = Lemma.and_true_right_side(a3, Bool.and(a4, a5), r2)
      +b1 = {T2.onesClosed(grammar, ones, nulls) : Bool}
      +b2 = {T2.pairsClosed(grammar, pairs, ones, firsts, nulls) : Bool}
      +b3 = {T2.follows2Closed(grammar, pairs, ones, firsts, follows, f2, nulls) : Bool}
      +b4 = {T2.pairIn(T2.TokPair{None{}, None{}}, T2.pairsOf(start, f2)) : Bool}
      +s1 = Lemma.and_true_right_side(b1, Bool.and(b2, Bool.and(b3, b4)), t2)
      +s2 = Lemma.and_true_right_side(b2, Bool.and(b3, b4), s1)
      +cn = Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), t1)
      +cf = Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a4, a5)), r1)
      +cfo = Lemma.and_true_left(a3, Bool.and(a4, a5), r2)
      +cs = Lemma.and_true_left(a4, a5, r3)
      +co = Lemma.and_true_left(b1, Bool.and(b2, Bool.and(b3, b4)), t2)
      +cp = Lemma.and_true_left(b2, Bool.and(b3, b4), s1)
      +c2 = Lemma.and_true_left(b3, b4, s2)
      +cs2 = Lemma.and_true_right_side(b3, b4, s2)
      +np = {NP2(grammar, pairs, ones, firsts, follows, f2, nulls) : N.NPred}
      PN.checked_by_need(np, grammar, start, input, N.viewBy(fuel, np, grammar, start, input, steps), set, e,
        tree => pt => tables2_sound(grammar, start, input, pairs, ones, firsts, follows, f2, nulls, cn, cf, cfo, cs, co, cp, c2, cs2, tree, pt))
    case False{}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

# A SET OF STEPS THAT PASSES THE CHECK BY NEED WITH TWO TOKENS OF LOOKAHEAD HAS EVERY STEP OF
# EVERY PARSE TREE, however it was computed (ApusApus predicts with two tokens).
law need2_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {N.checkByTables2(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

def need2_every_parse_step(fuel, grammar, start, input, steps, set, got):
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  +ones = T2.growOnes(f, grammar, nulls, [])
  +pairs = T2.growPairs(f, grammar, ones, firsts, nulls, [])
  +f2 = T2.growFollow2(f, grammar, pairs, ones, firsts, follows, nulls, [T2.PairFact{start, T2.TokPair{None{}, None{}}}])
  tables2_pick(Bool.and(Pr.tablesClosed(grammar, start, nulls, firsts, follows), T2.tables2Closed(grammar, start, pairs, ones, firsts, follows, f2, nulls)),
    f, grammar, start, input, pairs, ones, firsts, follows, f2, nulls, steps, set, {==}, got)
