import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./SUPPORT.bend as Sup
import ./PROOF_GLL.bend as G
import ./PROOF_HOLD.bend as H
import ./RUN.bend as Run
import ./PROOF_RUN.bend as R
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./SETS.bend as Sets

# THE ENGINE'S RUN IS SUPPORTED. Every fact the engine adds, it adds by one of the support
# rules (SUPPORT.bend) from facts it already has: a fact given by the descriptor it processes
# lies one round of growth deeper than that descriptor, and the seeds and resumptions that
# follow lie one round deeper still. So each iteration of the loop keeps the state within the
# facts reached two rounds further on, and since the measure of RUN.bend drops by one at every
# iteration, a finished run lies within 1 + twice the measure rounds (`final_supported`).

# One round of growth.
def nextR(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>) -> +List<Sup.Fact>:
  Sup.addNew(Sup.allGive(r, pred, grammar, input, r), r)

# ======== LISTS OF FACTS ========

law fact_refl:
  for f: Sup.Fact
  {Sup.factEq(f, f) == True{} : Bool}

def fact_refl(f):
  match f:
    case Sup.FDesc{Gll.Desc{+q, +d, +k, +i}}:
      Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Nat.is_eq(i, i))), Lemma.nat_eq_refl(q),
        Lemma.and_true_intro(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Nat.is_eq(i, i)), Lemma.nat_eq_refl(d),
          Lemma.and_true_intro(Nat.is_eq(k, k), Nat.is_eq(i, i), Lemma.nat_eq_refl(k), Lemma.nat_eq_refl(i))))
    case Sup.FCluster{Gll.CKey{+x, +i}}:
      Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(i, i), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(i))
    case Sup.FRet{Gll.CKey{+x, +i}, Gll.Edge{+q, +d, +k}}:
      Lemma.and_true_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(i, i)), Bool.and(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Nat.is_eq(k, k))),
        Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(i, i), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(i)),
        Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Nat.is_eq(k, k)), Lemma.nat_eq_refl(q),
          Lemma.and_true_intro(Nat.is_eq(d, d), Nat.is_eq(k, k), Lemma.nat_eq_refl(d), Lemma.nat_eq_refl(k))))
    case Sup.FPop{Gll.CKey{+x, +i}, +j}:
      Lemma.and_true_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(i, i)), Nat.is_eq(j, j),
        Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(i, i), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(i)), Lemma.nat_eq_refl(j))
    case Sup.FStep{Core.Bsr{+q, +d, +i, +k, +j}}:
      Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Bool.and(Nat.is_eq(i, i), Bool.and(Nat.is_eq(k, k), Nat.is_eq(j, j)))), Lemma.nat_eq_refl(q),
        Lemma.and_true_intro(Nat.is_eq(d, d), Bool.and(Nat.is_eq(i, i), Bool.and(Nat.is_eq(k, k), Nat.is_eq(j, j))), Lemma.nat_eq_refl(d),
          Lemma.and_true_intro(Nat.is_eq(i, i), Bool.and(Nat.is_eq(k, k), Nat.is_eq(j, j)), Lemma.nat_eq_refl(i),
            Lemma.and_true_intro(Nat.is_eq(k, k), Nat.is_eq(j, j), Lemma.nat_eq_refl(k), Lemma.nat_eq_refl(j)))))

law in_head:
  for +f: Sup.Fact
  for +rest: +List<Sup.Fact>
  {Sup.factIn(f, f <> rest) == True{} : Bool}

def in_head(f, rest):
  Lemma.or_true_left_intro(Sup.factEq(f, f), Sup.factIn(f, rest), fact_refl(f))

law in_tail:
  for +f: Sup.Fact
  for +g: Sup.Fact
  for +rest: +List<Sup.Fact>
  for +m: {Sup.factIn(f, rest) == True{} : Bool}
  {Sup.factIn(f, g <> rest) == True{} : Bool}

def in_tail(f, g, rest, m):
  Lemma.or_true_right_intro(Sup.factEq(f, g), Sup.factIn(f, rest), m)

law all_cons:
  for xs: +List<Sup.Fact>
  for +g: Sup.Fact
  for +ys: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, ys) == True{} : Bool}
  {Sup.allFactsIn(xs, g <> ys) == True{} : Bool}

def all_cons(xs, g, ys, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, g <> ys), Sup.allFactsIn(rest, g <> ys),
        in_tail(f, g, ys, Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)),
        all_cons(rest, g, ys, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)))

law all_refl:
  for xs: +List<Sup.Fact>
  {Sup.allFactsIn(xs, xs) == True{} : Bool}

def all_refl(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, f <> rest), Sup.allFactsIn(rest, f <> rest), in_head(f, rest), all_cons(rest, f, rest, all_refl(rest)))

def at_pick(+f: Sup.Fact, +g: Sup.Fact, +rest: +List<Sup.Fact>, +ys: +List<Sup.Fact>,
  +hg: {Sup.factIn(g, ys) == True{} : Bool},
  cases: Either<{Sup.factEq(f, g) == True{} : Bool}, {Sup.factIn(f, rest) == True{} : Bool}>,
  later: {Sup.factIn(f, rest) == True{} : Bool} -> {Sup.factIn(f, ys) == True{} : Bool}) -> {Sup.factIn(f, ys) == True{} : Bool}:
  match cases:
    case Inl{e}:
      %Equal.sym(Sup.Fact, f, g, H.fact_eq_sound(f, g, e)) : {Sup.factIn(_, ys) == True{} : Bool}
      hg
    case Inr{m}:
      later(m)

# A fact of xs is a fact of ys when all of xs are.
law all_at:
  for xs: +List<Sup.Fact>
  for +f: Sup.Fact
  for +ys: +List<Sup.Fact>
  for +m: {Sup.factIn(f, xs) == True{} : Bool}
  for +h: {Sup.allFactsIn(xs, ys) == True{} : Bool}
  {Sup.factIn(f, ys) == True{} : Bool}

def all_at(xs, f, ys, m, h):
  match xs:
    case Nil{}:
      Empty.absurd({Sup.factIn(f, ys) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+g, +rest}:
      at_pick(f, g, rest, ys, Lemma.and_true_left(Sup.factIn(g, ys), Sup.allFactsIn(rest, ys), h), Lemma.or_true_cases(Sup.factEq(f, g), Sup.factIn(f, rest), m),
        m2 => all_at(rest, f, ys, m2, Lemma.and_true_right_side(Sup.factIn(g, ys), Sup.allFactsIn(rest, ys), h)))

law all_trans:
  for xs: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +zs: +List<Sup.Fact>
  for +h1: {Sup.allFactsIn(xs, ys) == True{} : Bool}
  for +h2: {Sup.allFactsIn(ys, zs) == True{} : Bool}
  {Sup.allFactsIn(xs, zs) == True{} : Bool}

def all_trans(xs, ys, zs, h1, h2):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, zs), Sup.allFactsIn(rest, zs),
        all_at(ys, f, zs, Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h1), h2),
        all_trans(rest, ys, zs, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h1), h2))

def join_pick(+f: Sup.Fact, +g: Sup.Fact, +rest: +List<Sup.Fact>, +b: +List<Sup.Fact>,
  cases: Either<{Sup.factEq(f, g) == True{} : Bool}, {Sup.factIn(f, rest) == True{} : Bool}>,
  later: {Sup.factIn(f, rest) == True{} : Bool} -> {Sup.factIn(f, Sup.joinFacts(rest, b)) == True{} : Bool}) -> {Sup.factIn(f, g <> Sup.joinFacts(rest, b)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      Lemma.or_true_left_intro(Sup.factEq(f, g), Sup.factIn(f, Sup.joinFacts(rest, b)), e)
    case Inr{m}:
      in_tail(f, g, Sup.joinFacts(rest, b), later(m))

law in_join_left:
  for a: +List<Sup.Fact>
  for +f: Sup.Fact
  for +b: +List<Sup.Fact>
  for +m: {Sup.factIn(f, a) == True{} : Bool}
  {Sup.factIn(f, Sup.joinFacts(a, b)) == True{} : Bool}

def in_join_left(a, f, b, m):
  match a:
    case Nil{}:
      Empty.absurd({Sup.factIn(f, b) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+g, +rest}:
      join_pick(f, g, rest, b, Lemma.or_true_cases(Sup.factEq(f, g), Sup.factIn(f, rest), m), m2 => in_join_left(rest, f, b, m2))

law in_join_right:
  for a: +List<Sup.Fact>
  for +f: Sup.Fact
  for +b: +List<Sup.Fact>
  for +m: {Sup.factIn(f, b) == True{} : Bool}
  {Sup.factIn(f, Sup.joinFacts(a, b)) == True{} : Bool}

def in_join_right(a, f, b, m):
  match a:
    case Nil{}:
      m
    case Con{+g, +rest}:
      in_tail(f, g, Sup.joinFacts(rest, b), in_join_right(rest, f, b, m))

law all_join_into_left:
  for xs: +List<Sup.Fact>
  for +a: +List<Sup.Fact>
  for +b: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, a) == True{} : Bool}
  {Sup.allFactsIn(xs, Sup.joinFacts(a, b)) == True{} : Bool}

def all_join_into_left(xs, a, b, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, Sup.joinFacts(a, b)), Sup.allFactsIn(rest, Sup.joinFacts(a, b)),
        in_join_left(a, f, b, Lemma.and_true_left(Sup.factIn(f, a), Sup.allFactsIn(rest, a), h)),
        all_join_into_left(rest, a, b, Lemma.and_true_right_side(Sup.factIn(f, a), Sup.allFactsIn(rest, a), h)))

law all_join_into_right:
  for xs: +List<Sup.Fact>
  for +a: +List<Sup.Fact>
  for +b: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, b) == True{} : Bool}
  {Sup.allFactsIn(xs, Sup.joinFacts(a, b)) == True{} : Bool}

def all_join_into_right(xs, a, b, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, Sup.joinFacts(a, b)), Sup.allFactsIn(rest, Sup.joinFacts(a, b)),
        in_join_right(a, f, b, Lemma.and_true_left(Sup.factIn(f, b), Sup.allFactsIn(rest, b), h)),
        all_join_into_right(rest, a, b, Lemma.and_true_right_side(Sup.factIn(f, b), Sup.allFactsIn(rest, b), h)))

# All of a joined list are in ys when all of each part are.
law all_join:
  for a: +List<Sup.Fact>
  for +b: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +ha: {Sup.allFactsIn(a, ys) == True{} : Bool}
  for +hb: {Sup.allFactsIn(b, ys) == True{} : Bool}
  {Sup.allFactsIn(Sup.joinFacts(a, b), ys) == True{} : Bool}

def all_join(a, b, ys, ha, hb):
  match a:
    case Nil{}:
      hb
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, ys), Sup.allFactsIn(Sup.joinFacts(rest, b), ys), Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), ha),
        all_join(rest, b, ys, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), ha), hb))

law all_join_left:
  for a: +List<Sup.Fact>
  for +b: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(Sup.joinFacts(a, b), ys) == True{} : Bool}
  {Sup.allFactsIn(a, ys) == True{} : Bool}

def all_join_left(a, b, ys, h):
  match a:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(Sup.joinFacts(rest, b), ys), h),
        all_join_left(rest, b, ys, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(Sup.joinFacts(rest, b), ys), h)))

law all_join_right:
  for a: +List<Sup.Fact>
  for +b: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(Sup.joinFacts(a, b), ys) == True{} : Bool}
  {Sup.allFactsIn(b, ys) == True{} : Bool}

def all_join_right(a, b, ys, h):
  match a:
    case Nil{}:
      h
    case Con{+f, +rest}:
      all_join_right(rest, b, ys, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(Sup.joinFacts(rest, b), ys), h))

# ======== ONE ROUND OF GROWTH ========

def pick_keep(have: Bool, +g: Sup.Fact, +acc: +List<Sup.Fact>, +f: Sup.Fact, +m: {Sup.factIn(f, acc) == True{} : Bool}) -> {Sup.factIn(f, Sup.addPick(have, g, acc)) == True{} : Bool}:
  match have:
    case True{}:
      m
    case False{}:
      in_tail(f, g, acc, m)

# Adding new facts keeps the old ones.
law add_keep:
  for new: +List<Sup.Fact>
  for +acc: +List<Sup.Fact>
  for +f: Sup.Fact
  for +m: {Sup.factIn(f, acc) == True{} : Bool}
  {Sup.factIn(f, Sup.addNew(new, acc)) == True{} : Bool}

def add_keep(new, acc, f, m):
  match new:
    case Nil{}:
      m
    case Con{+g, +rest}:
      add_keep(rest, Sup.addPick(Sup.factIn(g, acc), g, acc), f, pick_keep(Sup.factIn(g, acc), g, acc, f, m))

def pick_has(b: Bool, +g: Sup.Fact, +acc: +List<Sup.Fact>, +e: {Sup.factIn(g, acc) == b : Bool}) -> {Sup.factIn(g, Sup.addPick(b, g, acc)) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      in_head(g, acc)

# Adding new facts adds them.
law add_has:
  for new: +List<Sup.Fact>
  for +acc: +List<Sup.Fact>
  {Sup.allFactsIn(new, Sup.addNew(new, acc)) == True{} : Bool}

def add_has(new, acc):
  match new:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      +acc1 = Sup.addPick(Sup.factIn(g, acc), g, acc)
      Lemma.and_true_intro(Sup.factIn(g, Sup.addNew(rest, acc1)), Sup.allFactsIn(rest, Sup.addNew(rest, acc1)),
        add_keep(rest, acc1, g, pick_has(Sup.factIn(g, acc), g, acc, {==})), add_has(rest, acc1))

law all_add_keep:
  for xs: +List<Sup.Fact>
  for +new: +List<Sup.Fact>
  for +acc: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, acc) == True{} : Bool}
  {Sup.allFactsIn(xs, Sup.addNew(new, acc)) == True{} : Bool}

def all_add_keep(xs, new, acc, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Lemma.and_true_intro(Sup.factIn(f, Sup.addNew(new, acc)), Sup.allFactsIn(rest, Sup.addNew(new, acc)),
        add_keep(new, acc, f, Lemma.and_true_left(Sup.factIn(f, acc), Sup.allFactsIn(rest, acc), h)),
        all_add_keep(rest, new, acc, Lemma.and_true_right_side(Sup.factIn(f, acc), Sup.allFactsIn(rest, acc), h)))

# A round keeps what was reached.
law keep_next:
  for xs: +List<Sup.Fact>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, r) == True{} : Bool}
  {Sup.allFactsIn(xs, nextR(pred, grammar, input, r)) == True{} : Bool}

def keep_next(xs, pred, grammar, input, r, h):
  all_add_keep(xs, Sup.allGive(r, pred, grammar, input, r), r, h)

def gives_pick(+f: Sup.Fact, +g: Sup.Fact, +rest: +List<Sup.Fact>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>,
  cases: Either<{Sup.factEq(f, g) == True{} : Bool}, {Sup.factIn(f, rest) == True{} : Bool}>,
  later: {Sup.factIn(f, rest) == True{} : Bool} -> {Sup.allFactsIn(Sup.factGives(f, pred, grammar, input, r), Sup.allGive(rest, pred, grammar, input, r)) == True{} : Bool})
  -> {Sup.allFactsIn(Sup.factGives(f, pred, grammar, input, r), Sup.joinFacts(Sup.factGives(g, pred, grammar, input, r), Sup.allGive(rest, pred, grammar, input, r))) == True{} : Bool}:
  match cases:
    case Inl{e}:
      %Equal.sym(Sup.Fact, f, g, H.fact_eq_sound(f, g, e)) : {Sup.allFactsIn(Sup.factGives(_, pred, grammar, input, r), Sup.joinFacts(Sup.factGives(g, pred, grammar, input, r), Sup.allGive(rest, pred, grammar, input, r))) == True{} : Bool}
      all_join_into_left(Sup.factGives(g, pred, grammar, input, r), Sup.factGives(g, pred, grammar, input, r), Sup.allGive(rest, pred, grammar, input, r), all_refl(Sup.factGives(g, pred, grammar, input, r)))
    case Inr{m}:
      all_join_into_right(Sup.factGives(f, pred, grammar, input, r), Sup.factGives(g, pred, grammar, input, r), Sup.allGive(rest, pred, grammar, input, r), later(m))

# What a fact of the list gives is among what the list gives.
law gives_in:
  for xs: +List<Sup.Fact>
  for +f: Sup.Fact
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +m: {Sup.factIn(f, xs) == True{} : Bool}
  {Sup.allFactsIn(Sup.factGives(f, pred, grammar, input, r), Sup.allGive(xs, pred, grammar, input, r)) == True{} : Bool}

def gives_in(xs, f, pred, grammar, input, r, m):
  match xs:
    case Nil{}:
      Empty.absurd({Sup.allFactsIn(Sup.factGives(f, pred, grammar, input, r), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+g, +rest}:
      gives_pick(f, g, rest, pred, grammar, input, r, Lemma.or_true_cases(Sup.factEq(f, g), Sup.factIn(f, rest), m),
        m2 => gives_in(rest, f, pred, grammar, input, r, m2))

# A reached fact's rule gives facts reached one round later.
law rule_next:
  for +f: Sup.Fact
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +m: {Sup.factIn(f, r) == True{} : Bool}
  {Sup.allFactsIn(Sup.factGives(f, pred, grammar, input, r), nextR(pred, grammar, input, r)) == True{} : Bool}

def rule_next(f, pred, grammar, input, r, m):
  all_trans(Sup.factGives(f, pred, grammar, input, r), Sup.allGive(r, pred, grammar, input, r), nextR(pred, grammar, input, r),
    gives_in(r, f, pred, grammar, input, r, m), add_has(Sup.allGive(r, pred, grammar, input, r), r))

# ======== ROUNDS ========

# One more round is one round on top.
law grow_succ:
  for m: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  {Sup.growReached(1n+m, pred, grammar, input, r) == nextR(pred, grammar, input, Sup.growReached(m, pred, grammar, input, r)) : +List<Sup.Fact>}

def grow_succ(m, pred, grammar, input, r):
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      grow_succ(p, pred, grammar, input, nextR(pred, grammar, input, r))

law grow_base:
  for b: Nat
  for +xs: +List<Sup.Fact>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +h: {Sup.allFactsIn(xs, r) == True{} : Bool}
  {Sup.allFactsIn(xs, Sup.growReached(b, pred, grammar, input, r)) == True{} : Bool}

def grow_base(b, xs, pred, grammar, input, r, h):
  match b:
    case 0n:
      h
    case 1n+(+p):
      grow_base(p, xs, pred, grammar, input, nextR(pred, grammar, input, r), keep_next(xs, pred, grammar, input, r, h))

# More rounds reach at least as much.
law grow_le:
  for a: Nat
  for b: Nat
  for xs: +List<Sup.Fact>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +hle: {Nat.is_le(a, b) == True{} : Bool}
  for +h: {Sup.allFactsIn(xs, Sup.growReached(a, pred, grammar, input, r)) == True{} : Bool}
  {Sup.allFactsIn(xs, Sup.growReached(b, pred, grammar, input, r)) == True{} : Bool}

def grow_le(a, b, xs, pred, grammar, input, r, hle, h):
  match a b:
    case 0n +bb:
      grow_base(bb, xs, pred, grammar, input, r, h)
    case 1n+(+p) 0n:
      Empty.absurd({Sup.allFactsIn(xs, r) == True{} : Bool}, Lemma.false_is_not_true(hle))
    case 1n+(+p) 1n+(+q):
      grow_le(p, q, xs, pred, grammar, input, nextR(pred, grammar, input, r), hle, h)

# ======== RESUMPTIONS ON MORE FACTS ========

def ret_skip(+g: Sup.Fact, +rest: +List<Sup.Fact>, +grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge, +xs: +List<Sup.Fact>,
  +h: {Sup.allFactsIn(xs, Sup.retGives(rest, grammar, key, edge)) == True{} : Bool}) -> {Sup.allFactsIn(xs, Sup.retGives(g <> rest, grammar, key, edge)) == True{} : Bool}:
  match g:
    case Sup.FPop{+k3, +j3}:
      all_join_into_right(xs, Sup.factsIf(Gll.keyEq(key, k3), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j3)), Sup.retGives(rest, grammar, key, edge), h)
    case Sup.FDesc{+d}:
      h
    case Sup.FCluster{+c}:
      h
    case Sup.FRet{+k3, +e3}:
      h
    case Sup.FStep{+y}:
      h

def ret_hit_pick(+k2: Gll.CKey, +j: Nat, +g: Sup.Fact, +rest: +List<Sup.Fact>, +grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge,
  cases: Either<{Sup.factEq(Sup.FPop{k2, j}, g) == True{} : Bool}, {Sup.factIn(Sup.FPop{k2, j}, rest) == True{} : Bool}>,
  later: {Sup.factIn(Sup.FPop{k2, j}, rest) == True{} : Bool} -> {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), Sup.retGives(rest, grammar, key, edge)) == True{} : Bool})
  -> {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), Sup.retGives(g <> rest, grammar, key, edge)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      +fs = Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j))
      %H.fact_eq_sound(Sup.FPop{k2, j}, g, e) : {Sup.allFactsIn(fs, Sup.retGives(_ <> rest, grammar, key, edge)) == True{} : Bool}
      all_join_into_left(fs, fs, Sup.retGives(rest, grammar, key, edge), all_refl(fs))
    case Inr{m}:
      ret_skip(g, rest, grammar, key, edge, Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), later(m))

# A pop among the facts resumes a return edge against them.
law ret_has:
  for ys: +List<Sup.Fact>
  for +k2: Gll.CKey
  for +j: Nat
  for +grammar: +List<Core.Production>
  for +key: Gll.CKey
  for +edge: Gll.Edge
  for +m: {Sup.factIn(Sup.FPop{k2, j}, ys) == True{} : Bool}
  {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), Sup.retGives(ys, grammar, key, edge)) == True{} : Bool}

def ret_has(ys, k2, j, grammar, key, edge, m):
  match ys:
    case Nil{}:
      Empty.absurd({Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+g, +rest}:
      ret_hit_pick(k2, j, g, rest, grammar, key, edge, Lemma.or_true_cases(Sup.factEq(Sup.FPop{k2, j}, g), Sup.factIn(Sup.FPop{k2, j}, rest), m),
        m2 => ret_has(rest, k2, j, grammar, key, edge, m2))

# A return edge resumes against more facts at least what it resumes against fewer.
law ret_mono:
  for xs: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +grammar: +List<Core.Production>
  for +key: Gll.CKey
  for +edge: Gll.Edge
  for +h: {Sup.allFactsIn(xs, ys) == True{} : Bool}
  {Sup.allFactsIn(Sup.retGives(xs, grammar, key, edge), Sup.retGives(ys, grammar, key, edge)) == True{} : Bool}

def ret_mono(xs, ys, grammar, key, edge, h):
  match xs:
    case Nil{}:
      {==}
    case Con{Sup.FPop{+k2, +j}, +rest}:
      +f = {Sup.FPop{k2, j} : Sup.Fact}
      all_join(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(edge, grammar, Sup.keyPos(key), j)), Sup.retGives(rest, grammar, key, edge), Sup.retGives(ys, grammar, key, edge),
        ret_has(ys, k2, j, grammar, key, edge, Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)),
        ret_mono(rest, ys, grammar, key, edge, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)))
    case Con{Sup.FDesc{+d}, +rest}:
      ret_mono(rest, ys, grammar, key, edge, Lemma.and_true_right_side(Sup.factIn(Sup.FDesc{d}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FCluster{+c}, +rest}:
      ret_mono(rest, ys, grammar, key, edge, Lemma.and_true_right_side(Sup.factIn(Sup.FCluster{c}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FRet{+k3, +e3}, +rest}:
      ret_mono(rest, ys, grammar, key, edge, Lemma.and_true_right_side(Sup.factIn(Sup.FRet{k3, e3}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FStep{+y}, +rest}:
      ret_mono(rest, ys, grammar, key, edge, Lemma.and_true_right_side(Sup.factIn(Sup.FStep{y}, ys), Sup.allFactsIn(rest, ys), h))

def pop_skip(+g: Sup.Fact, +rest: +List<Sup.Fact>, +grammar: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +xs: +List<Sup.Fact>,
  +h: {Sup.allFactsIn(xs, Sup.popGives(rest, grammar, key, j)) == True{} : Bool}) -> {Sup.allFactsIn(xs, Sup.popGives(g <> rest, grammar, key, j)) == True{} : Bool}:
  match g:
    case Sup.FRet{+k3, +e3}:
      all_join_into_right(xs, Sup.factsIf(Gll.keyEq(key, k3), Sup.resumeGives(e3, grammar, Sup.keyPos(key), j)), Sup.popGives(rest, grammar, key, j), h)
    case Sup.FDesc{+d}:
      h
    case Sup.FCluster{+c}:
      h
    case Sup.FPop{+k3, +j3}:
      h
    case Sup.FStep{+y}:
      h

def pop_hit_pick(+k2: Gll.CKey, +e2: Gll.Edge, +g: Sup.Fact, +rest: +List<Sup.Fact>, +grammar: +List<Core.Production>, +key: Gll.CKey, +j: Nat,
  cases: Either<{Sup.factEq(Sup.FRet{k2, e2}, g) == True{} : Bool}, {Sup.factIn(Sup.FRet{k2, e2}, rest) == True{} : Bool}>,
  later: {Sup.factIn(Sup.FRet{k2, e2}, rest) == True{} : Bool} -> {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), Sup.popGives(rest, grammar, key, j)) == True{} : Bool})
  -> {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), Sup.popGives(g <> rest, grammar, key, j)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      +fs = Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j))
      %H.fact_eq_sound(Sup.FRet{k2, e2}, g, e) : {Sup.allFactsIn(fs, Sup.popGives(_ <> rest, grammar, key, j)) == True{} : Bool}
      all_join_into_left(fs, fs, Sup.popGives(rest, grammar, key, j), all_refl(fs))
    case Inr{m}:
      pop_skip(g, rest, grammar, key, j, Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), later(m))

# A return edge among the facts is resumed by a pop against them.
law pop_has:
  for ys: +List<Sup.Fact>
  for +k2: Gll.CKey
  for +e2: Gll.Edge
  for +grammar: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +m: {Sup.factIn(Sup.FRet{k2, e2}, ys) == True{} : Bool}
  {Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), Sup.popGives(ys, grammar, key, j)) == True{} : Bool}

def pop_has(ys, k2, e2, grammar, key, j, m):
  match ys:
    case Nil{}:
      Empty.absurd({Sup.allFactsIn(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+g, +rest}:
      pop_hit_pick(k2, e2, g, rest, grammar, key, j, Lemma.or_true_cases(Sup.factEq(Sup.FRet{k2, e2}, g), Sup.factIn(Sup.FRet{k2, e2}, rest), m),
        m2 => pop_has(rest, k2, e2, grammar, key, j, m2))

# A pop resumes against more facts at least what it resumes against fewer.
law pop_mono:
  for xs: +List<Sup.Fact>
  for +ys: +List<Sup.Fact>
  for +grammar: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +h: {Sup.allFactsIn(xs, ys) == True{} : Bool}
  {Sup.allFactsIn(Sup.popGives(xs, grammar, key, j), Sup.popGives(ys, grammar, key, j)) == True{} : Bool}

def pop_mono(xs, ys, grammar, key, j, h):
  match xs:
    case Nil{}:
      {==}
    case Con{Sup.FRet{+k2, +e2}, +rest}:
      +f = {Sup.FRet{k2, e2} : Sup.Fact}
      all_join(Sup.factsIf(Gll.keyEq(key, k2), Sup.resumeGives(e2, grammar, Sup.keyPos(key), j)), Sup.popGives(rest, grammar, key, j), Sup.popGives(ys, grammar, key, j),
        pop_has(ys, k2, e2, grammar, key, j, Lemma.and_true_left(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)),
        pop_mono(rest, ys, grammar, key, j, Lemma.and_true_right_side(Sup.factIn(f, ys), Sup.allFactsIn(rest, ys), h)))
    case Con{Sup.FDesc{+d}, +rest}:
      pop_mono(rest, ys, grammar, key, j, Lemma.and_true_right_side(Sup.factIn(Sup.FDesc{d}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FCluster{+c}, +rest}:
      pop_mono(rest, ys, grammar, key, j, Lemma.and_true_right_side(Sup.factIn(Sup.FCluster{c}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FPop{+k3, +j3}, +rest}:
      pop_mono(rest, ys, grammar, key, j, Lemma.and_true_right_side(Sup.factIn(Sup.FPop{k3, j3}, ys), Sup.allFactsIn(rest, ys), h))
    case Con{Sup.FStep{+y}, +rest}:
      pop_mono(rest, ys, grammar, key, j, Lemma.and_true_right_side(Sup.factIn(Sup.FStep{y}, ys), Sup.allFactsIn(rest, ys), h))

# ======== THE STATE WITHIN THE REACHED FACTS ========

# Every fact of the state, and every descriptor still to do, is among r.
def stateIn(s: Gll.GState, +r: +List<Sup.Fact>) -> Bool:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      Bool.and(Sup.allFactsIn(Sup.descFacts(seen), r), Bool.and(Sup.allFactsIn(Sup.descFacts(todo), r), Bool.and(Sup.allFactsIn(Sup.clusterFacts(cs), r),
        Bool.and(Sup.allFactsIn(Sup.retFacts(rs), r), Bool.and(Sup.allFactsIn(Sup.popFacts(ps), r), Sup.allFactsIn(Sup.stepFacts(ys), r))))))

def Parts(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>) -> Type:
  {Sup.allFactsIn(Sup.descFacts(seen), r) == True{} : Bool} & {Sup.allFactsIn(Sup.descFacts(todo), r) == True{} : Bool} & {Sup.allFactsIn(Sup.clusterFacts(cs), r) == True{} : Bool} &
  {Sup.allFactsIn(Sup.retFacts(rs), r) == True{} : Bool} & {Sup.allFactsIn(Sup.popFacts(ps), r) == True{} : Bool} & {Sup.allFactsIn(Sup.stepFacts(ys), r) == True{} : Bool}

def state_mk(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +h1: {Sup.allFactsIn(Sup.descFacts(seen), r) == True{} : Bool}, +h2: {Sup.allFactsIn(Sup.descFacts(todo), r) == True{} : Bool}, +h3: {Sup.allFactsIn(Sup.clusterFacts(cs), r) == True{} : Bool},
  +h4: {Sup.allFactsIn(Sup.retFacts(rs), r) == True{} : Bool}, +h5: {Sup.allFactsIn(Sup.popFacts(ps), r) == True{} : Bool}, +h6: {Sup.allFactsIn(Sup.stepFacts(ys), r) == True{} : Bool})
  -> {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, r) == True{} : Bool}:
  +a1 = Sup.allFactsIn(Sup.descFacts(seen), r)
  +a2 = Sup.allFactsIn(Sup.descFacts(todo), r)
  +a3 = Sup.allFactsIn(Sup.clusterFacts(cs), r)
  +a4 = Sup.allFactsIn(Sup.retFacts(rs), r)
  +a5 = Sup.allFactsIn(Sup.popFacts(ps), r)
  +a6 = Sup.allFactsIn(Sup.stepFacts(ys), r)
  Lemma.and_true_intro(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6)))), h1,
    Lemma.and_true_intro(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6))), h2,
      Lemma.and_true_intro(a3, Bool.and(a4, Bool.and(a5, a6)), h3,
        Lemma.and_true_intro(a4, Bool.and(a5, a6), h4, Lemma.and_true_intro(a5, a6, h5, h6)))))

def state_split(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, r) == True{} : Bool}) -> Parts(seen, todo, cs, rs, ps, ys, r):
  +a1 = Sup.allFactsIn(Sup.descFacts(seen), r)
  +a2 = Sup.allFactsIn(Sup.descFacts(todo), r)
  +a3 = Sup.allFactsIn(Sup.clusterFacts(cs), r)
  +a4 = Sup.allFactsIn(Sup.retFacts(rs), r)
  +a5 = Sup.allFactsIn(Sup.popFacts(ps), r)
  +a6 = Sup.allFactsIn(Sup.stepFacts(ys), r)
  +t1 = Lemma.and_true_right_side(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6)))), h)
  +t2 = Lemma.and_true_right_side(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6))), t1)
  +t3 = Lemma.and_true_right_side(a3, Bool.and(a4, Bool.and(a5, a6)), t2)
  +t4 = Lemma.and_true_right_side(a4, Bool.and(a5, a6), t3)
  (Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6)))), h), (Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, a6))), t1),
    (Lemma.and_true_left(a3, Bool.and(a4, Bool.and(a5, a6)), t2), (Lemma.and_true_left(a4, Bool.and(a5, a6), t3),
      (Lemma.and_true_left(a5, a6, t4), Lemma.and_true_right_side(a5, a6, t4))))))

def lift_parts(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, nextR(pred, grammar, input, r)) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      state_mk(seen, todo, cs, rs, ps, ys, nextR(pred, grammar, input, r),
        keep_next(Sup.descFacts(seen), pred, grammar, input, r, h1), keep_next(Sup.descFacts(todo), pred, grammar, input, r, h2),
        keep_next(Sup.clusterFacts(cs), pred, grammar, input, r, h3), keep_next(Sup.retFacts(rs), pred, grammar, input, r, h4),
        keep_next(Sup.popFacts(ps), pred, grammar, input, r, h5), keep_next(Sup.stepFacts(ys), pred, grammar, input, r, h6))

# A state within r is within one more round.
law state_lift:
  for s: Gll.GState
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(s, nextR(pred, grammar, input, r)) == True{} : Bool}

def state_lift(s, pred, grammar, input, r, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      lift_parts(seen, todo, cs, rs, ps, ys, pred, grammar, input, r, state_split(seen, todo, cs, rs, ps, ys, r, h))

def grow_parts(+a: Nat, +b: Nat, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>, +hle: {Nat.is_le(a, b) == True{} : Bool},
  p: Parts(seen, todo, cs, rs, ps, ys, Sup.growReached(a, pred, grammar, input, r)))
  -> {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, Sup.growReached(b, pred, grammar, input, r)) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      state_mk(seen, todo, cs, rs, ps, ys, Sup.growReached(b, pred, grammar, input, r),
        grow_le(a, b, Sup.descFacts(seen), pred, grammar, input, r, hle, h1), grow_le(a, b, Sup.descFacts(todo), pred, grammar, input, r, hle, h2),
        grow_le(a, b, Sup.clusterFacts(cs), pred, grammar, input, r, hle, h3), grow_le(a, b, Sup.retFacts(rs), pred, grammar, input, r, hle, h4),
        grow_le(a, b, Sup.popFacts(ps), pred, grammar, input, r, hle, h5), grow_le(a, b, Sup.stepFacts(ys), pred, grammar, input, r, hle, h6))

# A state within a rounds is within b >= a rounds.
law state_grow:
  for s: Gll.GState
  for +a: Nat
  for +b: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +hle: {Nat.is_le(a, b) == True{} : Bool}
  for +h: {stateIn(s, Sup.growReached(a, pred, grammar, input, r)) == True{} : Bool}
  {stateIn(s, Sup.growReached(b, pred, grammar, input, r)) == True{} : Bool}

def state_grow(s, a, b, pred, grammar, input, r, hle, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      grow_parts(a, b, seen, todo, cs, rs, ps, ys, pred, grammar, input, r, hle, state_split(seen, todo, cs, rs, ps, ys, Sup.growReached(a, pred, grammar, input, r), h))

# ======== EACH OPERATION ADDS FACTS OF r ========

def desc_new(+d: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hd: {Sup.factIn(Sup.FDesc{d}, r) == True{} : Bool}, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.GState{d <> seen, d <> todo, cs, rs, ps, ys}, r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      state_mk(d <> seen, d <> todo, cs, rs, ps, ys, r,
        Lemma.and_true_intro(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(seen), r), hd, h1),
        Lemma.and_true_intro(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(todo), r), hd, h2), h3, h4, h5, h6)

def desc_parts(known: Bool, +d: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hd: {Sup.factIn(Sup.FDesc{d}, r) == True{} : Bool}, +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, r) == True{} : Bool})
  -> {stateIn(Gll.descPick(known, d, Gll.GState{seen, todo, cs, rs, ps, ys}), r) == True{} : Bool}:
  match known:
    case True{}:
      h
    case False{}:
      desc_new(d, seen, todo, cs, rs, ps, ys, r, hd, state_split(seen, todo, cs, rs, ps, ys, r, h))

law op_desc:
  for +d: Gll.Desc
  for s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hd: {Sup.factIn(Sup.FDesc{d}, r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.withDesc(d, s), r) == True{} : Bool}

def op_desc(d, s, r, hd, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      desc_parts(Gll.descIn(d, seen), d, seen, todo, cs, rs, ps, ys, r, hd, h)

def step_parts(+y: Core.Bsr, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hy: {Sup.factIn(Sup.FStep{y}, r) == True{} : Bool}, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.GState{seen, todo, cs, rs, ps, y <> ys}, r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      state_mk(seen, todo, cs, rs, ps, y <> ys, r, h1, h2, h3, h4, h5, Lemma.and_true_intro(Sup.factIn(Sup.FStep{y}, r), Sup.allFactsIn(Sup.stepFacts(ys), r), hy, h6))

law op_step:
  for +y: Core.Bsr
  for s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hy: {Sup.factIn(Sup.FStep{y}, r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.withStep(y, s), r) == True{} : Bool}

def op_step(y, s, r, hy, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      step_parts(y, seen, todo, cs, rs, ps, ys, r, hy, state_split(seen, todo, cs, rs, ps, ys, r, h))

law op_descs:
  for ds: +List<Gll.Desc>
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hds: {Sup.allFactsIn(Sup.descFacts(ds), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.withDescs(ds, s), r) == True{} : Bool}

def op_descs(ds, s, r, hds, h):
  match ds:
    case Nil{}:
      h
    case Con{+d, +rest}:
      op_descs(rest, Gll.withDesc(d, s), r, Lemma.and_true_right_side(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(rest), r), hds),
        op_desc(d, s, r, Lemma.and_true_left(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(rest), r), hds), h))

def resume_pick(b: Bool, +q: Nat, +dot: Nat, +k: Nat, +kc: Nat, +j: Nat, +s: Gll.GState, +r: +List<Sup.Fact>,
  +hg: {Sup.allFactsIn(Sup.resumeOk(b, q, dot, k, kc, j), r) == True{} : Bool}, +h: {stateIn(s, r) == True{} : Bool})
  -> {stateIn(Gll.resumePick(b, q, dot, k, kc, j, s), r) == True{} : Bool}:
  match b:
    case True{}:
      +fd = {Sup.FDesc{Gll.Desc{q, 1n+dot, k, j}} : Sup.Fact}
      +fy = {Sup.FStep{Core.Bsr{q, 1n+dot, k, kc, j}} : Sup.Fact}
      +t = Lemma.and_true_right_side(Sup.factIn(fd, r), Bool.and(Sup.factIn(fy, r), True{}), hg)
      op_step(Core.Bsr{q, 1n+dot, k, kc, j}, Gll.withDesc(Gll.Desc{q, 1n+dot, k, j}, s), r, Lemma.and_true_left(Sup.factIn(fy, r), True{}, t),
        op_desc(Gll.Desc{q, 1n+dot, k, j}, s, r, Lemma.and_true_left(Sup.factIn(fd, r), Bool.and(Sup.factIn(fy, r), True{}), hg), h))
    case False{}:
      h

law op_resume:
  for +grammar: +List<Core.Production>
  for edge: Gll.Edge
  for +kc: Nat
  for +j: Nat
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hg: {Sup.allFactsIn(Sup.resumeGives(edge, grammar, kc, j), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.resume(grammar, edge, kc, j, s), r) == True{} : Bool}

def op_resume(grammar, edge, kc, j, s, r, hg, h):
  match edge:
    case Gll.Edge{+q, +dot, +k}:
      resume_pick(Gll.needHolds(Gll.needAt(grammar, q, dot), kc, j), q, dot, k, kc, j, s, r, hg, h)

law op_resume_if:
  for hit: Bool
  for +grammar: +List<Core.Production>
  for +edge: Gll.Edge
  for +kc: Nat
  for +j: Nat
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hg: {Sup.allFactsIn(Sup.factsIf(hit, Sup.resumeGives(edge, grammar, kc, j)), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.resumeIf(hit, grammar, edge, kc, j, s), r) == True{} : Bool}

def op_resume_if(hit, grammar, edge, kc, j, s, r, hg, h):
  match hit:
    case True{}:
      op_resume(grammar, edge, kc, j, s, r, hg, h)
    case False{}:
      h

# Resuming the callers of a new pop adds facts of r.
law op_resume_all:
  for rets: +List<Gll.Ret>
  for +grammar: +List<Core.Production>
  for key: Gll.CKey
  for +j: Nat
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hg: {Sup.allFactsIn(Sup.popGives(Sup.retFacts(rets), grammar, key, j), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.resumeAll(rets, grammar, key, j, s), r) == True{} : Bool}

def op_resume_all(rets, grammar, key, j, s, r, hg, h):
  match rets key:
    case Nil{} +kk:
      h
    case Con{Gll.Ret{+k2, +e2}, +rest} Gll.CKey{+x, +kc}:
      +hit = Sup.factsIf(Gll.keyEq(Gll.CKey{x, kc}, k2), Sup.resumeGives(e2, grammar, kc, j))
      op_resume_all(rest, grammar, Gll.CKey{x, kc}, j, Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, k2), grammar, e2, kc, j, s), r,
        all_join_right(hit, Sup.popGives(Sup.retFacts(rest), grammar, Gll.CKey{x, kc}, j), r, hg),
        op_resume_if(Gll.keyEq(Gll.CKey{x, kc}, k2), grammar, e2, kc, j, s, r, all_join_left(hit, Sup.popGives(Sup.retFacts(rest), grammar, Gll.CKey{x, kc}, j), r, hg), h))

# Resuming a new caller at the known pops adds facts of r.
law op_resume_pops:
  for pops: +List<Gll.Pop>
  for +grammar: +List<Core.Production>
  for key: Gll.CKey
  for +edge: Gll.Edge
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hg: {Sup.allFactsIn(Sup.retGives(Sup.popFacts(pops), grammar, key, edge), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.resumePops(pops, grammar, key, edge, s), r) == True{} : Bool}

def op_resume_pops(pops, grammar, key, edge, s, r, hg, h):
  match pops key:
    case Nil{} +kk:
      h
    case Con{Gll.Pop{+k2, +j}, +rest} Gll.CKey{+x, +kc}:
      +hit = Sup.factsIf(Gll.keyEq(Gll.CKey{x, kc}, k2), Sup.resumeGives(edge, grammar, kc, j))
      op_resume_pops(rest, grammar, Gll.CKey{x, kc}, edge, Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, k2), grammar, edge, kc, j, s), r,
        all_join_right(hit, Sup.retGives(Sup.popFacts(rest), grammar, Gll.CKey{x, kc}, edge), r, hg),
        op_resume_if(Gll.keyEq(Gll.CKey{x, kc}, k2), grammar, edge, kc, j, s, r, all_join_left(hit, Sup.retGives(Sup.popFacts(rest), grammar, Gll.CKey{x, kc}, edge), r, hg), h))

def call_new(+grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge, +seeds: +List<Gll.Desc>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hc: {Sup.factIn(Sup.FCluster{key}, r) == True{} : Bool}, +hr: {Sup.factIn(Sup.FRet{key, edge}, r) == True{} : Bool},
  +hseeds: {Sup.allFactsIn(Sup.descFacts(seeds), r) == True{} : Bool}, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.withDescs(seeds, Gll.GState{seen, todo, key <> cs, Gll.Ret{key, edge} <> rs, ps, ys}), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      op_descs(seeds, Gll.GState{seen, todo, key <> cs, Gll.Ret{key, edge} <> rs, ps, ys}, r, hseeds,
        state_mk(seen, todo, key <> cs, Gll.Ret{key, edge} <> rs, ps, ys, r, h1, h2,
          Lemma.and_true_intro(Sup.factIn(Sup.FCluster{key}, r), Sup.allFactsIn(Sup.clusterFacts(cs), r), hc, h3),
          Lemma.and_true_intro(Sup.factIn(Sup.FRet{key, edge}, r), Sup.allFactsIn(Sup.retFacts(rs), r), hr, h4), h5, h6))

def call_old(+grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hr: {Sup.factIn(Sup.FRet{key, edge}, r) == True{} : Bool},
  +hres: {Sup.allFactsIn(Sup.retGives(Sup.popFacts(ps), grammar, key, edge), r) == True{} : Bool}, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.resumePops(ps, grammar, key, edge, Gll.GState{seen, todo, cs, Gll.Ret{key, edge} <> rs, ps, ys}), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      op_resume_pops(ps, grammar, key, edge, Gll.GState{seen, todo, cs, Gll.Ret{key, edge} <> rs, ps, ys}, r, hres,
        state_mk(seen, todo, cs, Gll.Ret{key, edge} <> rs, ps, ys, r, h1, h2, h3,
          Lemma.and_true_intro(Sup.factIn(Sup.FRet{key, edge}, r), Sup.allFactsIn(Sup.retFacts(rs), r), hr, h4), h5, h6))

def call_pick(known: Bool, +grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge, +seeds: +List<Gll.Desc>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hc: {Sup.factIn(Sup.FCluster{key}, r) == True{} : Bool}, +hr: {Sup.factIn(Sup.FRet{key, edge}, r) == True{} : Bool},
  +hseeds: {Sup.allFactsIn(Sup.descFacts(seeds), r) == True{} : Bool},
  +hres: {Sup.allFactsIn(Sup.retGives(Sup.popFacts(ps), grammar, key, edge), r) == True{} : Bool},
  +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, r) == True{} : Bool})
  -> {stateIn(Gll.callPick(known, grammar, key, edge, seeds, Gll.GState{seen, todo, cs, rs, ps, ys}), r) == True{} : Bool}:
  match known:
    case False{}:
      call_new(grammar, key, edge, seeds, seen, todo, cs, rs, ps, ys, r, hc, hr, hseeds, state_split(seen, todo, cs, rs, ps, ys, r, h))
    case True{}:
      call_old(grammar, key, edge, seen, todo, cs, rs, ps, ys, r, hr, hres, state_split(seen, todo, cs, rs, ps, ys, r, h))

# A call adds facts of r when its cluster, return edge, seeds and resumptions are facts of r.
law op_call:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +x: Nat
  for +i: Nat
  for +edge: Gll.Edge
  for s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hc: {Sup.factIn(Sup.FCluster{Gll.CKey{x, i}}, r) == True{} : Bool}
  for +hr: {Sup.factIn(Sup.FRet{Gll.CKey{x, i}, edge}, r) == True{} : Bool}
  for +hseeds: {Sup.allFactsIn(Sup.descFacts(Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i)), r) == True{} : Bool}
  for +hres: {Sup.allFactsIn(Sup.retGives(Sup.popFacts(Check.popsOf(s)), grammar, Gll.CKey{x, i}, edge), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.call(pred, grammar, input, x, i, edge, s), r) == True{} : Bool}

def op_call(pred, grammar, input, x, i, edge, s, r, hc, hr, hseeds, hres, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      call_pick(Gll.keyIn(Gll.CKey{x, i}, cs), grammar, Gll.CKey{x, i}, edge, Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i),
        seen, todo, cs, rs, ps, ys, r, hc, hr, hseeds, hres, h)

def leave_new(+grammar: +List<Core.Production>, +key: Gll.CKey, +j: Nat,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hp: {Sup.factIn(Sup.FPop{key, j}, r) == True{} : Bool},
  +hres: {Sup.allFactsIn(Sup.popGives(Sup.retFacts(rs), grammar, key, j), r) == True{} : Bool}, p: Parts(seen, todo, cs, rs, ps, ys, r))
  -> {stateIn(Gll.resumeAll(rs, grammar, key, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys}), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      op_resume_all(rs, grammar, key, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys}, r, hres,
        state_mk(seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys, r, h1, h2, h3, h4,
          Lemma.and_true_intro(Sup.factIn(Sup.FPop{key, j}, r), Sup.allFactsIn(Sup.popFacts(ps), r), hp, h5), h6))

def leave_pick(known: Bool, +grammar: +List<Core.Production>, +key: Gll.CKey, +j: Nat,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  +hp: {Sup.factIn(Sup.FPop{key, j}, r) == True{} : Bool},
  +hres: {Sup.allFactsIn(Sup.popGives(Sup.retFacts(rs), grammar, key, j), r) == True{} : Bool},
  +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, r) == True{} : Bool})
  -> {stateIn(Gll.leavePick(known, grammar, key, j, Gll.GState{seen, todo, cs, rs, ps, ys}), r) == True{} : Bool}:
  match known:
    case True{}:
      h
    case False{}:
      leave_new(grammar, key, j, seen, todo, cs, rs, ps, ys, r, hp, hres, state_split(seen, todo, cs, rs, ps, ys, r, h))

# Leaving a cluster adds facts of r when its pop and the resumptions are facts of r.
law op_leave:
  for +grammar: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hp: {Sup.factIn(Sup.FPop{key, j}, r) == True{} : Bool}
  for +hres: {Sup.allFactsIn(Sup.popGives(Sup.retFacts(Check.returnsOf(s)), grammar, key, j), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.leave(grammar, key, j, s), r) == True{} : Bool}

def op_leave(grammar, key, j, s, r, hp, hres, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      leave_pick(Gll.popIn(key, j, ps), grammar, key, j, seen, todo, cs, rs, ps, ys, r, hp, hres, h)

law op_token:
  for ok: Bool
  for +q: Nat
  for +dot: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hg: {Sup.allFactsIn(Sup.tokenGives(ok, q, dot, k, i), r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.matchToken(ok, q, dot, k, i, s), r) == True{} : Bool}

def op_token(ok, q, dot, k, i, s, r, hg, h):
  match ok:
    case True{}:
      +fd = {Sup.FDesc{Gll.Desc{q, 1n+dot, k, 1n+i}} : Sup.Fact}
      +fy = {Sup.FStep{Core.Bsr{q, 1n+dot, k, i, 1n+i}} : Sup.Fact}
      +t = Lemma.and_true_right_side(Sup.factIn(fd, r), Bool.and(Sup.factIn(fy, r), True{}), hg)
      op_step(Core.Bsr{q, 1n+dot, k, i, 1n+i}, Gll.withDesc(Gll.Desc{q, 1n+dot, k, 1n+i}, s), r, Lemma.and_true_left(Sup.factIn(fy, r), True{}, t),
        op_desc(Gll.Desc{q, 1n+dot, k, 1n+i}, s, r, Lemma.and_true_left(Sup.factIn(fd, r), Bool.and(Sup.factIn(fy, r), True{}), hg), h))
    case False{}:
      h


def pops_of(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  p: Parts(seen, todo, cs, rs, ps, ys, r)) -> {Sup.allFactsIn(Sup.popFacts(ps), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      h5

def rets_of(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  p: Parts(seen, todo, cs, rs, ps, ys, r)) -> {Sup.allFactsIn(Sup.retFacts(rs), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      h4

def todo_of(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  p: Parts(seen, todo, cs, rs, ps, ys, r)) -> {Sup.allFactsIn(Sup.descFacts(todo), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      h2

# ======== ONE ITERATION ========

law in_next:
  for +f: Sup.Fact
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +r: +List<Sup.Fact>
  for +m: {Sup.factIn(f, r) == True{} : Bool}
  {Sup.factIn(f, nextR(pred, grammar, input, r)) == True{} : Bool}

def in_next(f, pred, grammar, input, r, m):
  add_keep(Sup.allGive(r, pred, grammar, input, r), r, f, m)

def call_item(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +q: Nat, +dot: Nat, +k: Nat, +i: Nat,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +a: +List<Sup.Fact>,
  +hA: {Sup.allFactsIn([Sup.FCluster{Gll.CKey{x, i}}, Sup.FRet{Gll.CKey{x, i}, Gll.Edge{q, dot, k}}], a) == True{} : Bool},
  +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, a) == True{} : Bool})
  -> {stateIn(Gll.call(pred, grammar, input, x, i, Gll.Edge{q, dot, k}, Gll.GState{seen, todo, cs, rs, ps, ys}), nextR(pred, grammar, input, a)) == True{} : Bool}:
  +key = {Gll.CKey{x, i} : Gll.CKey}
  +edge = {Gll.Edge{q, dot, k} : Gll.Edge}
  +b = nextR(pred, grammar, input, a)
  +t = Lemma.and_true_right_side(Sup.factIn(Sup.FCluster{key}, a), Bool.and(Sup.factIn(Sup.FRet{key, edge}, a), True{}), hA)
  +mc = Lemma.and_true_left(Sup.factIn(Sup.FCluster{key}, a), Bool.and(Sup.factIn(Sup.FRet{key, edge}, a), True{}), hA)
  +mr = Lemma.and_true_left(Sup.factIn(Sup.FRet{key, edge}, a), True{}, t)
  op_call(pred, grammar, input, x, i, edge, Gll.GState{seen, todo, cs, rs, ps, ys}, b,
    in_next(Sup.FCluster{key}, pred, grammar, input, a, mc), in_next(Sup.FRet{key, edge}, pred, grammar, input, a, mr),
    rule_next(Sup.FCluster{key}, pred, grammar, input, a, mc),
    all_trans(Sup.retGives(Sup.popFacts(ps), grammar, key, edge), Sup.retGives(a, grammar, key, edge), b,
      ret_mono(Sup.popFacts(ps), a, grammar, key, edge, pops_of(seen, todo, cs, rs, ps, ys, a, state_split(seen, todo, cs, rs, ps, ys, a, h))),
      rule_next(Sup.FRet{key, edge}, pred, grammar, input, a, mr)),
    state_lift(Gll.GState{seen, todo, cs, rs, ps, ys}, pred, grammar, input, a, h))

def end_leave(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +key: Gll.CKey, +i: Nat, +s: Gll.GState, +a: +List<Sup.Fact>,
  +mp: {Sup.factIn(Sup.FPop{key, i}, a) == True{} : Bool},
  +hr: {Sup.allFactsIn(Sup.retFacts(Check.returnsOf(s)), a) == True{} : Bool},
  +h: {stateIn(s, nextR(pred, grammar, input, a)) == True{} : Bool})
  -> {stateIn(Gll.leave(grammar, key, i, s), nextR(pred, grammar, input, a)) == True{} : Bool}:
  +b = nextR(pred, grammar, input, a)
  op_leave(grammar, key, i, s, b, in_next(Sup.FPop{key, i}, pred, grammar, input, a, mp),
    all_trans(Sup.popGives(Sup.retFacts(Check.returnsOf(s)), grammar, key, i), Sup.popGives(a, grammar, key, i), b,
      pop_mono(Sup.retFacts(Check.returnsOf(s)), a, grammar, key, i, hr), rule_next(Sup.FPop{key, i}, pred, grammar, input, a, mp)), h)

def end_item(dot: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +k: Nat, +i: Nat,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +a: +List<Sup.Fact>,
  +hA: {Sup.allFactsIn(Sup.FPop{Gll.CKey{Gll.lhsOf(grammar, q), k}, i} <> Sup.emptyGives(dot, q, k, i), a) == True{} : Bool},
  +h: {stateIn(Gll.GState{seen, todo, cs, rs, ps, ys}, a) == True{} : Bool})
  -> {stateIn(Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Gll.emptyIf(dot, q, k, i, Gll.GState{seen, todo, cs, rs, ps, ys})), nextR(pred, grammar, input, a)) == True{} : Bool}:
  match dot:
    case 0n:
      +key = {Gll.CKey{Gll.lhsOf(grammar, q), k} : Gll.CKey}
      +b = nextR(pred, grammar, input, a)
      +s0 = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +hr = rets_of(seen, todo, cs, rs, ps, ys, a, state_split(seen, todo, cs, rs, ps, ys, a, h))
      +y = {Core.Bsr{q, 0n, k, i, i} : Core.Bsr}
      +t = Lemma.and_true_right_side(Sup.factIn(Sup.FPop{key, i}, a), Bool.and(Sup.factIn(Sup.FStep{y}, a), True{}), hA)
      end_leave(pred, grammar, input, key, i, Gll.withStep(y, s0), a, Lemma.and_true_left(Sup.factIn(Sup.FPop{key, i}, a), Bool.and(Sup.factIn(Sup.FStep{y}, a), True{}), hA), hr,
        op_step(y, s0, b, in_next(Sup.FStep{y}, pred, grammar, input, a, Lemma.and_true_left(Sup.factIn(Sup.FStep{y}, a), True{}, t)), state_lift(s0, pred, grammar, input, a, h)))
    case 1n+(+d):
      +key = {Gll.CKey{Gll.lhsOf(grammar, q), k} : Gll.CKey}
      +s0 = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +hr = rets_of(seen, todo, cs, rs, ps, ys, a, state_split(seen, todo, cs, rs, ps, ys, a, h))
      end_leave(pred, grammar, input, key, i, s0, a, Lemma.and_true_left(Sup.factIn(Sup.FPop{key, i}, a), True{}, hA), hr, state_lift(s0, pred, grammar, input, a, h))

def token_item(+ok: Bool, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +a: +List<Sup.Fact>,
  +hA: {Sup.allFactsIn(Sup.tokenGives(ok, q, dot, k, i), a) == True{} : Bool}, +h: {stateIn(s, a) == True{} : Bool})
  -> {stateIn(Gll.matchToken(ok, q, dot, k, i, s), nextR(pred, grammar, input, a)) == True{} : Bool}:
  op_token(ok, q, dot, k, i, s, nextR(pred, grammar, input, a), keep_next(Sup.tokenGives(ok, q, dot, k, i), pred, grammar, input, a, hA), state_lift(s, pred, grammar, input, a, h))

def call_at(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, s: Gll.GState, +a: +List<Sup.Fact>,
  +hA: {Sup.allFactsIn([Sup.FCluster{Gll.CKey{x, i}}, Sup.FRet{Gll.CKey{x, i}, Gll.Edge{q, dot, k}}], a) == True{} : Bool},
  +h: {stateIn(s, a) == True{} : Bool})
  -> {stateIn(Gll.call(pred, grammar, input, x, i, Gll.Edge{q, dot, k}, s), nextR(pred, grammar, input, a)) == True{} : Bool}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      call_item(pred, grammar, input, x, q, dot, k, i, seen, todo, cs, rs, ps, ys, a, hA, h)

def end_at(dot: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +k: Nat, +i: Nat, s: Gll.GState, +a: +List<Sup.Fact>,
  +hA: {Sup.allFactsIn(Sup.FPop{Gll.CKey{Gll.lhsOf(grammar, q), k}, i} <> Sup.emptyGives(dot, q, k, i), a) == True{} : Bool},
  +h: {stateIn(s, a) == True{} : Bool})
  -> {stateIn(Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Gll.emptyIf(dot, q, k, i, s)), nextR(pred, grammar, input, a)) == True{} : Bool}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      end_item(dot, pred, grammar, input, q, k, i, seen, todo, cs, rs, ps, ys, a, hA, h)

# What the processed descriptor's item does keeps the state within one more round than the
# facts its rule gives.
law item_supp:
  for item: Maybe<&2, Core.Sym>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +dot: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +a: +List<Sup.Fact>
  for +hA: {Sup.allFactsIn(Sup.itemGives(item, grammar, input, q, dot, k, i), a) == True{} : Bool}
  for +h: {stateIn(s, a) == True{} : Bool}
  {stateIn(Gll.stepItem(item, pred, grammar, input, q, dot, k, i, s), nextR(pred, grammar, input, a)) == True{} : Bool}

def item_supp(item, pred, grammar, input, q, dot, k, i, s, a, hA, h):
  match item:
    case Some{Core.Terminal{+t}}:
      token_item(Core.tokIs(Core.tokAt(input, i), t), pred, grammar, input, q, dot, k, i, s, a, hA, h)
    case Some{Core.Nonterminal{+x, need}}:
      call_at(pred, grammar, input, x, q, dot, k, i, s, a, hA, h)
    case None{}:
      end_at(dot, pred, grammar, input, q, k, i, s, a, hA, h)

# ONE ITERATION: processing a descriptor of r keeps a state within r within two more rounds.
law step_supp:
  for d: Gll.Desc
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +r: +List<Sup.Fact>
  for +hd: {Sup.factIn(Sup.FDesc{d}, r) == True{} : Bool}
  for +h: {stateIn(s, r) == True{} : Bool}
  {stateIn(Gll.step(d, pred, grammar, input, s), nextR(pred, grammar, input, nextR(pred, grammar, input, r))) == True{} : Bool}

def step_supp(d, pred, grammar, input, s, r, hd, h):
  match d:
    case Gll.Desc{+q, +dot, +k, +i}:
      item_supp(Gll.nthSym(Core.rhsOf(grammar, q), dot), pred, grammar, input, q, dot, k, i, s, nextR(pred, grammar, input, r),
        rule_next(Sup.FDesc{Gll.Desc{q, dot, k, i}}, pred, grammar, input, r, hd), state_lift(s, pred, grammar, input, r, h))

# ======== THE RUN ========

def dbl(+x: Nat) -> Nat:
  Nat.add(x, x)

law add_mono_left:
  for n: Nat
  for +a: Nat
  for +b: Nat
  for +h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.add(n, a), Nat.add(n, b)) == True{} : Bool}

def add_mono_left(n, a, b, h):
  match n:
    case 0n:
      h
    case 1n+(+m):
      add_mono_left(m, a, b, h)

law add_mono_right:
  for a: Nat
  for b: Nat
  for +c: Nat
  for +h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}

def add_mono_right(a, b, c, h):
  match a b:
    case 0n +bb:
      Lemma.le_add_left(bb, c)
    case 1n+(+p) 0n:
      Empty.absurd({Nat.is_le(1n+Nat.add(p, c), c) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+(+p) 1n+(+q):
      add_mono_right(p, q, c, h)

law dbl_mono:
  for +a: Nat
  for +b: Nat
  for +h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(dbl(a), dbl(b)) == True{} : Bool}

def dbl_mono(a, b, h):
  Lemma.le_trans(Nat.add(a, a), Nat.add(a, b), Nat.add(b, b), add_mono_left(a, a, b, h), add_mono_right(a, b, b, h))

# Twice one more is two more than twice.
law dbl_succ:
  for +m: Nat
  {dbl(1n+m) == 2n+dbl(m) : Nat}

def dbl_succ(m):
  %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), Lemma.add_succ_right(m, m)) : {1n+_ == 2n+Nat.add(m, m) : Nat}
  {==}

law add_two_right:
  for +n: Nat
  for +x: Nat
  {Nat.add(n, 2n+x) == 2n+Nat.add(n, x) : Nat}

def add_two_right(n, x):
  %Equal.sym(Nat, Nat.add(n, 2n+x), 1n+Nat.add(n, 1n+x), Lemma.add_succ_right(n, 1n+x)) : {_ == 2n+Nat.add(n, x) : Nat}
  %Equal.sym(Nat, Nat.add(n, 1n+x), 1n+Nat.add(n, x), Lemma.add_succ_right(n, x)) : {1n+_ == 2n+Nat.add(n, x) : Nat}
  {==}

def le_from(+x: Nat, +y: Nat, +nn: Nat, +e: {x == y : Nat}, +h: {Nat.is_le(x, nn) == True{} : Bool}) -> {Nat.is_le(y, nn) == True{} : Bool}:
  %e : {Nat.is_le(_, nn) == True{} : Bool}
  h

# The bound after taking a descriptor off the list.
law bound_next:
  for +n: Nat
  for +c: Nat
  for +len: Nat
  for +mt: Nat
  for +nn: Nat
  for +hm: {Nat.is_le(mt, Nat.add(c, len)) == True{} : Bool}
  for +hle: {Nat.is_le(Nat.add(n, dbl(Nat.add(c, 1n+len))), nn) == True{} : Bool}
  {Nat.is_le(Nat.add(2n+n, dbl(mt)), nn) == True{} : Bool}

def bound_next(n, c, len, mt, nn, hm, hle):
  +m0 = Nat.add(c, len)
  +e1 = Equal.cong(Nat, Nat, v => Nat.add(n, dbl(v)), Nat.add(c, 1n+len), 1n+m0, Lemma.add_succ_right(c, len))
  +e2 = Equal.cong(Nat, Nat, v => Nat.add(n, v), dbl(1n+m0), 2n+dbl(m0), dbl_succ(m0))
  +e3 = add_two_right(n, dbl(m0))
  +hle2 = le_from(Nat.add(n, dbl(Nat.add(c, 1n+len))), 2n+Nat.add(n, dbl(m0)), nn,
    Equal.trans(Nat, Nat.add(n, dbl(Nat.add(c, 1n+len))), Nat.add(n, dbl(1n+m0)), 2n+Nat.add(n, dbl(m0)), e1, Equal.trans(Nat, Nat.add(n, dbl(1n+m0)), Nat.add(n, 2n+dbl(m0)), 2n+Nat.add(n, dbl(m0)), e2, e3)), hle)
  Lemma.le_trans(2n+Nat.add(n, dbl(mt)), 2n+Nat.add(n, dbl(m0)), nn, add_mono_left(n, dbl(mt), dbl(m0), dbl_mono(mt, m0, hm)), hle2)

def le_swap(+x: Nat, +a: Nat, +b: Nat, +e: {b == a : Nat}, +h: {Nat.is_le(x, b) == True{} : Bool}) -> {Nat.is_le(x, a) == True{} : Bool}:
  %e : {Nat.is_le(x, _) == True{} : Bool}
  h

def two_rounds(+t1: Gll.GState, +n: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>,
  +h: {stateIn(t1, nextR(pred, grammar, input, nextR(pred, grammar, input, Sup.growReached(n, pred, grammar, input, r)))) == True{} : Bool})
  -> {stateIn(t1, Sup.growReached(2n+n, pred, grammar, input, r)) == True{} : Bool}:
  +g1 = Sup.growReached(1n+n, pred, grammar, input, r)
  +g0 = Sup.growReached(n, pred, grammar, input, r)
  %Equal.sym(+List<Sup.Fact>, Sup.growReached(2n+n, pred, grammar, input, r), nextR(pred, grammar, input, g1), grow_succ(1n+n, pred, grammar, input, r)) : {stateIn(t1, _) == True{} : Bool}
  %Equal.sym(+List<Sup.Fact>, g1, nextR(pred, grammar, input, g0), grow_succ(n, pred, grammar, input, r)) : {stateIn(t1, nextR(pred, grammar, input, _)) == True{} : Bool}
  h

def take_parts(+d: Gll.Desc, +seen: +List<Gll.Desc>, +rest: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  p: Parts(seen, d <> rest, cs, rs, ps, ys, r))
  -> {Sup.factIn(Sup.FDesc{d}, r) == True{} : Bool} & {stateIn(Gll.GState{seen, rest, cs, rs, ps, ys}, r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      (Lemma.and_true_left(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(rest), r), h2),
       state_mk(seen, rest, cs, rs, ps, ys, r, h1, Lemma.and_true_right_side(Sup.factIn(Sup.FDesc{d}, r), Sup.allFactsIn(Sup.descFacts(rest), r), h2), h3, h4, h5, h6))

def run_next(+d: Gll.Desc, +f: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s0: Gll.GState, +t: Gll.GState, +r: +List<Sup.Fact>, +n: Nat, +nn: Nat,
  +c: Nat, +len: Nat,
  +ec: {Nat.add(c, len) == Run.meas(grammar, input, s0) : Nat},
  +hle: {Nat.is_le(Nat.add(n, dbl(Nat.add(c, 1n+len))), nn) == True{} : Bool},
  taken: {Sup.factIn(Sup.FDesc{d}, Sup.growReached(n, pred, grammar, input, r)) == True{} : Bool} & {stateIn(s0, Sup.growReached(n, pred, grammar, input, r)) == True{} : Bool},
  p: {Run.inv(pred, grammar, input, Gll.step(d, pred, grammar, input, s0)) == True{} : Bool} & {Run.grows(s0, Gll.step(d, pred, grammar, input, s0)) == True{} : Bool} & {Nat.is_le(Run.meas(grammar, input, Gll.step(d, pred, grammar, input, s0)), Run.meas(grammar, input, s0)) == True{} : Bool},
  later: {Run.inv(pred, grammar, input, Gll.step(d, pred, grammar, input, s0)) == True{} : Bool} ->
    {stateIn(Gll.step(d, pred, grammar, input, s0), Sup.growReached(2n+n, pred, grammar, input, r)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(2n+n, dbl(Run.meas(grammar, input, Gll.step(d, pred, grammar, input, s0)))), nn) == True{} : Bool} ->
    {stateIn(t, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool})
  -> {stateIn(t, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool}:
  match taken:
    case (+hd, hs0):
      match p:
        case (+inv, (+g, m)):
          +t1 = Gll.step(d, pred, grammar, input, s0)
          +g0 = Sup.growReached(n, pred, grammar, input, r)
          later(inv, two_rounds(t1, n, pred, grammar, input, r, step_supp(d, pred, grammar, input, s0, g0, hd, hs0)),
            bound_next(n, c, len, Run.meas(grammar, input, t1), nn,
              le_swap(Run.meas(grammar, input, t1), Nat.add(c, len), Run.meas(grammar, input, s0), Equal.sym(Nat, Nat.add(c, len), Run.meas(grammar, input, s0), ec), m), hle))

def done_at(+st: Gll.GState, +t: Gll.GState, +n: Nat, +nn: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +r: +List<Sup.Fact>,
  +e: {Gll.GDone{st} == Gll.GDone{t} : Gll.GRun},
  +hs: {stateIn(st, Sup.growReached(n, pred, grammar, input, r)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, dbl(Run.meas(grammar, input, st))), nn) == True{} : Bool})
  -> {stateIn(t, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool}:
  %Equal.cong(Gll.GRun, Gll.GState, v => R.runState(v), Gll.GDone{st}, Gll.GDone{t}, e) : {stateIn(_, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool}
  state_grow(st, n, nn, pred, grammar, input, r,
    Lemma.le_trans(n, Nat.add(n, dbl(Run.meas(grammar, input, st))), nn, Lemma.le_add_right(n, dbl(Run.meas(grammar, input, st))), hle), hs)

# THE RUN STAYS WITHIN THE REACHED FACTS: a run that keeps the engine's invariant and starts
# within n rounds ends within n + twice the measure rounds.
law run_supp:
  for fuel: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for s: Gll.GState
  for +t: Gll.GState
  for +r: +List<Sup.Fact>
  for +n: Nat
  for +nn: Nat
  for +h: {Run.inv(pred, grammar, input, s) == True{} : Bool}
  for +hs: {stateIn(s, Sup.growReached(n, pred, grammar, input, r)) == True{} : Bool}
  for +hle: {Nat.is_le(Nat.add(n, dbl(Run.meas(grammar, input, s))), nn) == True{} : Bool}
  for +e: {Gll.run(fuel, pred, grammar, input, s) == Gll.GDone{t} : Gll.GRun}
  {stateIn(t, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool}

def run_supp(fuel, pred, grammar, input, s, t, r, n, nn, h, hs, hle, e):
  match fuel s:
    case 0n +st:
      Empty.absurd({stateIn(t, Sup.growReached(nn, pred, grammar, input, r)) == True{} : Bool},
        Lemma.false_is_not_true(Equal.cong(Gll.GRun, Bool, v => R.isDone(v), Gll.OutOfFuel{st}, Gll.GDone{t}, e)))
    case 1n+(+f) Gll.GState{+seen, Nil{}, +cs, +rs, +ps, +ys}:
      done_at(Gll.GState{seen, [], cs, rs, ps, ys}, t, n, nn, pred, grammar, input, r, e, hs, hle)
    case 1n+(+f) Gll.GState{+seen, Con{+d, +rest}, +cs, +rs, +ps, +ys}:
      +s0 = {Gll.GState{seen, rest, cs, rs, ps, ys} : Gll.GState}
      +g0 = Sup.growReached(n, pred, grammar, input, r)
      run_next(d, f, pred, grammar, input, s0, t, r, n, nn, Run.countNot(Run.univ(grammar, input), seen), List.length(&2, Gll.Desc, rest), {==}, hle,
        take_parts(d, seen, rest, cs, rs, ps, ys, g0, state_split(seen, d <> rest, cs, rs, ps, ys, g0, hs)),
        R.step_inv(d, rest, pred, grammar, input, seen, cs, rs, ps, ys, h),
        inv2 => hs2 => hle2 => run_supp(f, pred, grammar, input, Gll.step(d, pred, grammar, input, s0), t, r, 2n+n, nn, inv2, hs2, hle2, e))

# The engine's first state lies within one round of the root.
law initial_supp:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {stateIn(Run.initial(pred, grammar, start, input), Sup.growReached(1n, pred, grammar, input, Sup.roots(start))) == True{} : Bool}

def initial_supp(pred, grammar, start, input):
  +root = {Sup.FCluster{Gll.CKey{start, 0n}} : Sup.Fact}
  +rs0 = Sup.roots(start)
  +g1 = nextR(pred, grammar, input, rs0)
  op_descs(Gll.productionsOf(grammar, pred, Core.tokAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}, g1,
    rule_next(root, pred, grammar, input, rs0, in_head(root, [])),
    state_mk([], [], [Gll.CKey{start, 0n}], [], [], [], g1, {==}, {==},
      Lemma.and_true_intro(Sup.factIn(root, g1), True{}, in_next(root, pred, grammar, input, rs0, in_head(root, [])), {==}), {==}, {==}, {==}))

def facts_parts(+seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +r: +List<Sup.Fact>,
  p: Parts(seen, todo, cs, rs, ps, ys, r)) -> {Sup.allFactsIn(Sup.factsOf(Gll.GState{seen, todo, cs, rs, ps, ys}), r) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, h6))))):
      all_join(Sup.descFacts(seen), Sup.joinFacts(Sup.clusterFacts(cs), Sup.joinFacts(Sup.retFacts(rs), Sup.joinFacts(Sup.popFacts(ps), Sup.stepFacts(ys)))), r, h1,
        all_join(Sup.clusterFacts(cs), Sup.joinFacts(Sup.retFacts(rs), Sup.joinFacts(Sup.popFacts(ps), Sup.stepFacts(ys))), r, h3,
          all_join(Sup.retFacts(rs), Sup.joinFacts(Sup.popFacts(ps), Sup.stepFacts(ys)), r, h4,
            all_join(Sup.popFacts(ps), Sup.stepFacts(ys), r, h5, h6))))

law state_facts:
  for t: Gll.GState
  for +r: +List<Sup.Fact>
  for +h: {stateIn(t, r) == True{} : Bool}
  {Sup.allFactsIn(Sup.factsOf(t), r) == True{} : Bool}

def state_facts(t, r, h):
  match t:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      facts_parts(seen, todo, cs, rs, ps, ys, r, state_split(seen, todo, cs, rs, ps, ys, r, h))

# The size of the descriptor universe.
def uSize(+grammar: +List<Core.Production>, +input: +List<Nat>) -> Nat:
  List.length(&2, Gll.Desc, Run.univ(grammar, input))

def init_bound(+pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +fuel: Nat,
  +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool})
  -> {Nat.is_le(1n+dbl(Run.meas(grammar, input, Run.initial(pred, grammar, start, input))), fuel) == True{} : Bool}:
  Lemma.le_trans(1n+dbl(Run.meas(grammar, input, Run.initial(pred, grammar, start, input))), 1n+dbl(uSize(grammar, input)), fuel,
    dbl_mono(Run.meas(grammar, input, Run.initial(pred, grammar, start, input)), uSize(grammar, input), R.initial_meas(pred, grammar, start, input)), hf)

# A FINISHED RUN IS SUPPORTED: with fuel at least 1 + twice the size of the descriptor
# universe, every fact of the engine's final state (with any predictor) is reached from the
# root within that many rounds.
law final_supported:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +t: Gll.GState
  for +e: {Gll.parseWith(fuel, pred, grammar, start, input) == Gll.GDone{t} : Gll.GRun}
  for +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool}
  {Sup.supported(fuel, pred, grammar, start, input, t) == True{} : Bool}

def final_supported(fuel, pred, grammar, start, input, t, e, hf):
  +init = Run.initial(pred, grammar, start, input)
  state_facts(t, Sup.growReached(fuel, pred, grammar, input, Sup.roots(start)),
    run_supp(fuel, pred, grammar, input, init, t, Sup.roots(start), 1n, fuel,
      R.inv_first(pred, grammar, start, input, R.initial_inv(pred, grammar, start, input)), initial_supp(pred, grammar, start, input),
      init_bound(pred, grammar, start, input, fuel, hf), e))

# ======== THE ANSWER LAWS ========

def isState(m: Maybe<&2, Gll.GState>) -> Bool:
  match m:
    case Some{s}:
      True{}
    case None{}:
      False{}

def supported_pick(+fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +t: Gll.GState,
  +hs: {Sup.supported(fuel, pred, grammar, start, input, t) == True{} : Bool})
  -> {isState(Sup.statePick(Sup.supported(fuel, pred, grammar, start, input, t), t)) == True{} : Bool}:
  %Equal.sym(Bool, Sup.supported(fuel, pred, grammar, start, input, t), True{}, hs) : {isState(Sup.statePick(_, t)) == True{} : Bool}
  {==}

def supported_run(r: Gll.GRun, +fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +er: {Gll.parseWith(fuel, pred, grammar, start, input) == r : Gll.GRun},
  +hd: {R.isDone(r) == True{} : Bool},
  +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool})
  -> {isState(Sup.supportedPick(r, fuel, pred, grammar, start, input)) == True{} : Bool}:
  match r:
    case Gll.GDone{+t}:
      supported_pick(fuel, pred, grammar, start, input, t, final_supported(fuel, pred, grammar, start, input, t, er, hf))
    case Gll.OutOfFuel{+st}:
      Empty.absurd({isState(Sup.supportedPick(Gll.OutOfFuel{st}, fuel, pred, grammar, start, input)) == True{} : Bool}, Lemma.false_is_not_true(hd))

# With fuel at least 1 + twice the measure bound, the engine finishes.
law run_finishes:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool}
  {R.isDone(Gll.parseWith(fuel, pred, grammar, start, input)) == True{} : Bool}

def run_finishes(fuel, pred, grammar, start, input, hf):
  +init = Run.initial(pred, grammar, start, input)
  +m = Run.meas(grammar, input, init)
  +u = uSize(grammar, input)
  R.run_done(fuel, pred, grammar, input, init, R.inv_first(pred, grammar, start, input, R.initial_inv(pred, grammar, start, input)),
    Lemma.le_trans(1n+m, 1n+dbl(u), fuel, Lemma.le_trans(m, u, dbl(u), R.initial_meas(pred, grammar, start, input), Lemma.le_add_right(u, u)), hf))

# THE PREDICTING RUN IS ALWAYS SUPPORTED: with fuel 1 + twice the size of the descriptor
# universe, `Sup.supportedState` hands out the engine's final state, with any predictor.
law supported_answers:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {isState(Sup.supportedState(1n+dbl(uSize(grammar, input)), pred, grammar, start, input)) == True{} : Bool}

def supported_answers(pred, grammar, start, input):
  +F = {1n+dbl(uSize(grammar, input)) : Nat}
  supported_run(Gll.parseWith(F, pred, grammar, start, input), F, pred, grammar, start, input, {==},
    run_finishes(F, pred, grammar, start, input, Lemma.le_refl(F)), Lemma.le_refl(F))

def ll1_pick(+fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +t: Gll.GState,
  +hc: {Bool.and(Check.closedWith(pred, grammar, input, t), Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(t))) == True{} : Bool},
  +hs: {Sup.supported(fuel, pred, grammar, start, input, t) == True{} : Bool})
  -> {R.isAnswer(Check.checkPick(Bool.and(Bool.and(Check.closedWith(pred, grammar, input, t), Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(t))), Sup.supported(fuel, pred, grammar, start, input, t)), t)) == True{} : Bool}:
  +b = Bool.and(Bool.and(Check.closedWith(pred, grammar, input, t), Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(t))), Sup.supported(fuel, pred, grammar, start, input, t))
  +hb = Lemma.and_true_intro(Bool.and(Check.closedWith(pred, grammar, input, t), Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(t))), Sup.supported(fuel, pred, grammar, start, input, t), hc, hs)
  %Equal.sym(Bool, b, True{}, hb) : {R.isAnswer(Check.checkPick(_, t)) == True{} : Bool}
  {==}

def ll1_run(r: Gll.GRun, +fuel: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +er: {Gll.parseWith(fuel, pred, grammar, start, input) == r : Gll.GRun},
  +hd: {R.isDone(r) == True{} : Bool},
  +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool})
  -> {R.isAnswer(Pr.ll1Run(r, fuel, pred, grammar, start, input)) == True{} : Bool}:
  match r:
    case Gll.GDone{+t}:
      ll1_pick(fuel, pred, grammar, start, input, t, R.engine_closed(fuel, pred, grammar, start, input, t, er), final_supported(fuel, pred, grammar, start, input, t, er, hf))
    case Gll.OutOfFuel{+st}:
      Empty.absurd({R.isAnswer(Pr.ll1Run(Gll.OutOfFuel{st}, fuel, pred, grammar, start, input)) == True{} : Bool}, Lemma.false_is_not_true(hd))

def ll1_with(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>,
  +hl: {T.checkWith(grammar, start, nulls, firsts, follows) == True{} : Bool},
  +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool})
  -> {R.isAnswer(Pr.ll1With(fuel, grammar, start, input, nulls, firsts, follows)) == True{} : Bool}:
  +pred = {Gll.Allowed{Pr.predictSets(grammar, firsts, follows, nulls)} : Gll.Pred}
  %Equal.sym(Bool, T.checkWith(grammar, start, nulls, firsts, follows), True{}, hl) : {R.isAnswer(Pr.ll1Pick(_, fuel, grammar, start, input, Pr.predictSets(grammar, firsts, follows, nulls))) == True{} : Bool}
  ll1_run(Gll.parseWith(fuel, pred, grammar, start, input), fuel, pred, grammar, start, input, {==}, run_finishes(fuel, pred, grammar, start, input, hf), hf)

# THE LL(1) PARSER ALWAYS ANSWERS: on a grammar whose tables pass the LL(1) check, with fuel at
# least 1 + twice the size of the descriptor universe, `ll1Steps` hands out its steps.
law ll1_parser_answers:
  for +fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hl: {T.ll1ByTables(fuel, grammar, start) == True{} : Bool}
  for +hf: {Nat.is_le(1n+dbl(uSize(grammar, input)), fuel) == True{} : Bool}
  {R.isAnswer(Pr.ll1Steps(fuel, grammar, start, input)) == True{} : Bool}

def ll1_parser_answers(fuel, grammar, start, input, hl, hf):
  +nulls = Sets.growNulls(fuel, grammar, [])
  +firsts = T.growFirsts(fuel, grammar, nulls, [])
  ll1_with(fuel, grammar, start, input, nulls, firsts, T.growFollows(fuel, grammar, firsts, nulls, [T.FollowFact{start, None{}}]), hl, hf)
