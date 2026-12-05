import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./RUN.bend as Run
import ./CHECK.bend as Check
import ./LAZY.bend as Lz
import ./BUDGET.bend as Bg
import ./VIEW.bend as View
import ./PROOF_COUNT.bend as C
import ./PROOF_RUN.bend as R

# ONE INLINE RUN OF THE LAZY PARSER ENDS WITHIN ITS BUDGET (LazyCNP.md, section 8, item 4). With
# fuel at least the potential below, `inline` is never cut: every transition lowers it.
#
#   phi = 3 + (3 per item left in the current production and in every open caller,
#              plus 4 per open caller for its return)
#           + (3R + 3) per (production, position) pair not yet covered
#
# R is the longest right side. A pair (p, j) is covered when a call of p's nonterminal at j is
# open, stamped (it ran in place there and read nothing), or behind the current position. A
# token or a stamped call uses up its item; a call made in place adds at most 3R + 3 items and
# an open caller, and covers its pair; a return pops its caller and covers the pair again, by
# the stamp (it read nothing) or by the position (it read something). Only the stamp is needed
# here; the frontier bounds the work across runs.

# ======== THE POTENTIAL ========

def costOf(+g: +List<Core.Production>, opens: +List<Lz.Open>) -> Nat:
  match opens:
    case Nil{}:
      0n
    case Con{Lz.Open{x, start, Gll.Edge{+cq, +cd, ck}}, rest}:
      Nat.add(costOf(g, rest), 1n+1n+1n+1n+Bg.tri(Bg.left(Core.rhsOf(g, cq), 1n+cd)))

def covered(+x: Nat, +j: Nat, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat) -> Bool:
  Bool.or(Lz.openAt(x, j, opens), Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, i)))

# The pairs not covered.
def unc(+g: +List<Core.Production>, us: +List<Bg.PJ>, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat) -> Nat:
  match us:
    case Nil{}:
      0n
    case Con{Bg.PJ{+p, +j}, rest}:
      Nat.add(Run.notPick(covered(Gll.lhsOf(g, p), j, opens, ss, i)), unc(g, rest, opens, ss, i))

def phi(+g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat) -> Nat:
  1n+1n+1n+Nat.add(Nat.add(costOf(g, opens), Bg.tri(Bg.left(Core.rhsOf(g, q), d))), Bg.kt(Bg.kOf(g), unc(g, Bg.pairs(g, input), opens, ss, i)))

def isCut(r: Lz.Lazy) -> Bool:
  match r:
    case Lz.Cut{s}:
      True{}
    case Lz.Lazy{fr, ss, s}:
      False{}

# Every open call started at or before i.
def startsLe(opens: +List<Lz.Open>, +i: Nat) -> Bool:
  match opens:
    case Nil{}:
      True{}
    case Con{Lz.Open{x, +start, e}, rest}:
      Bool.and(Nat.is_le(start, i), startsLe(rest, i))

def pjIn(+x: Bg.PJ, us: +List<Bg.PJ>) -> Bool:
  match x us:
    case _ Nil{}:
      False{}
    case Bg.PJ{+p, +j} Con{Bg.PJ{+p2, +j2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)), pjIn(Bg.PJ{p, j}, rest))

# ======== ARITHMETIC ========

law add3:
  for a: Nat
  for +b: Nat
  {Nat.add(a, 1n+1n+1n+b) == 1n+1n+1n+Nat.add(a, b) : Nat}

def add3(a, b):
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add3(p, b) : {1n+Nat.add(p, 1n+1n+1n+b) == 1n+_ : Nat}
      {==}

law add4:
  for a: Nat
  for +b: Nat
  {Nat.add(a, 1n+1n+1n+1n+b) == 1n+1n+1n+1n+Nat.add(a, b) : Nat}

def add4(a, b):
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add4(p, b) : {1n+Nat.add(p, 1n+1n+1n+1n+b) == 1n+_ : Nat}
      {==}

law le_succ_self:
  for +n: Nat
  {Nat.is_le(n, 1n+n) == True{} : Bool}

def le_succ_self(n):
  Lemma.le_succ_right(n, n, Lemma.le_refl(n))

law le_add_both:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +h1: {Nat.is_le(a, b) == True{} : Bool}
  for +h2: {Nat.is_le(c, d) == True{} : Bool}
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}

def le_add_both(a, b, c, d, h1, h2):
  Lemma.le_trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), C.le_add_l(a, b, c, h1), C.le_add_r(b, c, d, h2))

law kt_mono:
  for +k: Nat
  for a: Nat
  for b: Nat
  for +h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Bg.kt(k, a), Bg.kt(k, b)) == True{} : Bool}

def kt_mono(k, a, b, h):
  match a b:
    case 0n +b0:
      Lemma.zero_le(Bg.kt(k, b0))
    case 1n+(+a2) 0n:
      Empty.absurd({Nat.is_le(Bg.kt(k, 1n+a2), Bg.kt(k, 0n)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+(+a2) 1n+(+b2):
      C.le_add_r(k, Bg.kt(k, a2), Bg.kt(k, b2), kt_mono(k, a2, b2, h))

law tri_mono:
  for a: Nat
  for b: Nat
  for +h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Bg.tri(a), Bg.tri(b)) == True{} : Bool}

def tri_mono(a, b, h):
  match a b:
    case 0n +b0:
      Lemma.zero_le(Bg.tri(b0))
    case 1n+(+a2) 0n:
      Empty.absurd({Nat.is_le(Bg.tri(1n+a2), Bg.tri(0n)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+(+a2) 1n+(+b2):
      tri_mono(a2, b2, h)

law max_left_le:
  for a: Nat
  for b: Nat
  {Nat.is_le(a, Bg.maxN(a, b)) == True{} : Bool}

def max_left_le(a, b):
  match a b:
    case 0n +y:
      Lemma.zero_le(y)
    case 1n+(+x) 0n:
      Lemma.le_refl(x)
    case 1n+(+x) 1n+(+y):
      max_left_le(x, y)

law max_right_le:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, Bg.maxN(a, b)) == True{} : Bool}

def max_right_le(a, b):
  match a b:
    case 0n +y:
      Lemma.le_refl(y)
    case 1n+(+x) 0n:
      Lemma.zero_le(1n+x)
    case 1n+(+x) 1n+(+y):
      max_right_le(x, y)

# Every right side is at most the longest.
law rhs_le_max:
  for g: +List<Core.Production>
  for p: Nat
  {Nat.is_le(Bg.left(Core.rhsOf(g, p), 0n), Bg.maxLeft(g)) == True{} : Bool}

def rhs_le_max(g, p):
  match g p:
    case Nil{} +p0:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      max_left_le(Bg.left(rhs, 0n), Bg.maxLeft(rest))
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      Lemma.le_trans(Bg.left(Core.rhsOf(rest, n), 0n), Bg.maxLeft(rest), Bg.maxN(Bg.left(rhs, 0n), Bg.maxLeft(rest)), rhs_le_max(rest, n), max_right_le(Bg.left(rhs, 0n), Bg.maxLeft(rest)))

def isSomeSym(m: Maybe<&2, Core.Sym>) -> Bool:
  match m:
    case Some{y}:
      True{}
    case None{}:
      False{}

# An item at the dot: one more item from the dot on than from the next.
law left_some:
  for items: +List<Core.Sym>
  for d: Nat
  for +y: Core.Sym
  for +h: {Gll.nthSym(items, d) == Some{y} : Maybe<&2, Core.Sym>}
  {Bg.left(items, d) == 1n+Bg.left(items, 1n+d) : Nat}

def left_some(items, d, y, h):
  match items d:
    case Nil{} +d0:
      Empty.absurd({Bg.left([], d0) == 1n+Bg.left([], 1n+d0) : Nat}, Lemma.false_is_not_true(Equal.cong(Maybe<&2, Core.Sym>, Bool, v => isSomeSym(v), None{}, Some{y}, h)))
    case Con{+x, +rest} 0n:
      {==}
    case Con{+x, +rest} 1n+(+m):
      left_some(rest, m, y, h)

# ======== COVERAGE ONLY GROWS ========

# A pair covered before is covered after: it adds no uncovered pair.
def pick_le(c: Bool, c2: Bool, imp: {c == True{} : Bool} -> {c2 == True{} : Bool}) -> {Nat.is_le(Run.notPick(c2), Run.notPick(c)) == True{} : Bool}:
  match c c2:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({Nat.is_le(Run.notPick(False{}), Run.notPick(True{})) == True{} : Bool}, Lemma.false_is_not_true(imp({==})))
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# ---- A token: the position moves on ----

def tok_pick2(+x: Nat, +j: Nat, +ss: +List<Lz.Stamp>, +i: Nat,
  cases: Either<{Lz.stamped(x, j, ss) == True{} : Bool}, {Nat.is_le(1n+j, i) == True{} : Bool}>)
  -> {Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, 1n+i)) == True{} : Bool}:
  match cases:
    case Inl{+a}:
      Lemma.or_true_left_intro(Lz.stamped(x, j, ss), Nat.is_le(1n+j, 1n+i), a)
    case Inr{+b}:
      Lemma.or_true_right_intro(Lz.stamped(x, j, ss), Nat.is_le(1n+j, 1n+i), Lemma.le_succ_right(1n+j, i, b))

def tok_pick(+x: Nat, +j: Nat, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat,
  cases: Either<{Lz.openAt(x, j, opens) == True{} : Bool}, {Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, i)) == True{} : Bool}>)
  -> {covered(x, j, opens, ss, 1n+i) == True{} : Bool}:
  match cases:
    case Inl{+a}:
      Lemma.or_true_left_intro(Lz.openAt(x, j, opens), Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, 1n+i)), a)
    case Inr{+b}:
      Lemma.or_true_right_intro(Lz.openAt(x, j, opens), Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, 1n+i)),
        tok_pick2(x, j, ss, i, Lemma.or_true_cases(Lz.stamped(x, j, ss), Nat.is_le(1n+j, i), b)))

law cov_tok:
  for +x: Nat
  for +j: Nat
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +h: {covered(x, j, opens, ss, i) == True{} : Bool}
  {covered(x, j, opens, ss, 1n+i) == True{} : Bool}

def cov_tok(x, j, opens, ss, i, h):
  tok_pick(x, j, opens, ss, i, Lemma.or_true_cases(Lz.openAt(x, j, opens), Bool.or(Lz.stamped(x, j, ss), Nat.is_le(1n+j, i)), h))

law unc_tok:
  for +g: +List<Core.Production>
  for us: +List<Bg.PJ>
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  {Nat.is_le(unc(g, us, opens, ss, 1n+i), unc(g, us, opens, ss, i)) == True{} : Bool}

def unc_tok(g, us, opens, ss, i):
  match us:
    case Nil{}:
      {==}
    case Con{Bg.PJ{+p, +j}, +rest}:
      le_add_both(Run.notPick(covered(Gll.lhsOf(g, p), j, opens, ss, 1n+i)), Run.notPick(covered(Gll.lhsOf(g, p), j, opens, ss, i)),
        unc(g, rest, opens, ss, 1n+i), unc(g, rest, opens, ss, i),
        pick_le(covered(Gll.lhsOf(g, p), j, opens, ss, i), covered(Gll.lhsOf(g, p), j, opens, ss, 1n+i), h => cov_tok(Gll.lhsOf(g, p), j, opens, ss, i, h)),
        unc_tok(g, rest, opens, ss, i))

# ---- A call made in place: one more open call ----

def push_pick(+y: Nat, +j: Nat, +x: Nat, +i: Nat, +e: Gll.Edge, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i2: Nat,
  cases: Either<{Lz.openAt(y, j, opens) == True{} : Bool}, {Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i2)) == True{} : Bool}>)
  -> {covered(y, j, Lz.Open{x, i, e} <> opens, ss, i2) == True{} : Bool}:
  match cases:
    case Inl{+a}:
      Lemma.or_true_left_intro(Lz.openAt(y, j, Lz.Open{x, i, e} <> opens), Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i2)),
        Lemma.or_true_right_intro(Bool.and(Nat.is_eq(y, x), Nat.is_eq(j, i)), Lz.openAt(y, j, opens), a))
    case Inr{+b}:
      Lemma.or_true_right_intro(Lz.openAt(y, j, Lz.Open{x, i, e} <> opens), Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i2)), b)

law cov_push:
  for +y: Nat
  for +j: Nat
  for +x: Nat
  for +i: Nat
  for +e: Gll.Edge
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i2: Nat
  for +h: {covered(y, j, opens, ss, i2) == True{} : Bool}
  {covered(y, j, Lz.Open{x, i, e} <> opens, ss, i2) == True{} : Bool}

def cov_push(y, j, x, i, e, opens, ss, i2, h):
  push_pick(y, j, x, i, e, opens, ss, i2, Lemma.or_true_cases(Lz.openAt(y, j, opens), Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i2)), h))

# The call's own pair is covered once it is open.
law cov_own:
  for +x: Nat
  for +i: Nat
  for +e: Gll.Edge
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  {covered(x, i, Lz.Open{x, i, e} <> opens, ss, i) == True{} : Bool}

def cov_own(x, i, e, opens, ss):
  Lemma.or_true_left_intro(Lz.openAt(x, i, Lz.Open{x, i, e} <> opens), Bool.or(Lz.stamped(x, i, ss), Nat.is_le(1n+i, i)),
    Lemma.or_true_left_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(i, i)), Lz.openAt(x, i, opens),
      Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(i, i), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(i))))

law unc_push:
  for +g: +List<Core.Production>
  for us: +List<Bg.PJ>
  for +x: Nat
  for +i: Nat
  for +e: Gll.Edge
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  {Nat.is_le(unc(g, us, Lz.Open{x, i, e} <> opens, ss, i), unc(g, us, opens, ss, i)) == True{} : Bool}

def unc_push(g, us, x, i, e, opens, ss):
  match us:
    case Nil{}:
      {==}
    case Con{Bg.PJ{+p, +j}, +rest}:
      le_add_both(Run.notPick(covered(Gll.lhsOf(g, p), j, Lz.Open{x, i, e} <> opens, ss, i)), Run.notPick(covered(Gll.lhsOf(g, p), j, opens, ss, i)),
        unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, rest, opens, ss, i),
        pick_le(covered(Gll.lhsOf(g, p), j, opens, ss, i), covered(Gll.lhsOf(g, p), j, Lz.Open{x, i, e} <> opens, ss, i), h => cov_push(Gll.lhsOf(g, p), j, x, i, e, opens, ss, i, h)),
        unc_push(g, rest, x, i, e, opens, ss))

# The call's own pair, uncovered before and covered after, drops the count by one.
def own_head(+g: +List<Core.Production>, +p: Nat, +x: Nat, +i: Nat, +e: Gll.Edge, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +rest: +List<Bg.PJ>,
  +hl: {Gll.lhsOf(g, p) == x : Nat},
  +hu: {covered(x, i, opens, ss, i) == False{} : Bool},
  +hr: {Nat.is_le(unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, rest, opens, ss, i)) == True{} : Bool})
  -> {Nat.is_le(1n+unc(g, Bg.PJ{p, i} <> rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, Bg.PJ{p, i} <> rest, opens, ss, i)) == True{} : Bool}:
  %Equal.sym(Nat, Gll.lhsOf(g, p), x, hl) : {Nat.is_le(1n+Nat.add(Run.notPick(covered(_, i, Lz.Open{x, i, e} <> opens, ss, i)), unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i)),
    Nat.add(Run.notPick(covered(_, i, opens, ss, i)), unc(g, rest, opens, ss, i))) == True{} : Bool}
  %Equal.sym(Bool, covered(x, i, Lz.Open{x, i, e} <> opens, ss, i), True{}, cov_own(x, i, e, opens, ss)) : {Nat.is_le(1n+Nat.add(Run.notPick(_), unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i)),
    Nat.add(Run.notPick(covered(x, i, opens, ss, i)), unc(g, rest, opens, ss, i))) == True{} : Bool}
  %Equal.sym(Bool, covered(x, i, opens, ss, i), False{}, hu) : {Nat.is_le(1n+Nat.add(0n, unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i)),
    Nat.add(Run.notPick(_), unc(g, rest, opens, ss, i))) == True{} : Bool}
  hr

def strict_pick(+g: +List<Core.Production>, +p: Nat, +x: Nat, +i: Nat, +e: Gll.Edge, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>,
  +p2: Nat, +j2: Nat, +rest: +List<Bg.PJ>,
  cases: Either<{Bool.and(Nat.is_eq(p, p2), Nat.is_eq(i, j2)) == True{} : Bool}, {pjIn(Bg.PJ{p, i}, rest) == True{} : Bool}>,
  +hl: {Gll.lhsOf(g, p) == x : Nat},
  +hu: {covered(x, i, opens, ss, i) == False{} : Bool},
  later: {pjIn(Bg.PJ{p, i}, rest) == True{} : Bool} -> {Nat.is_le(1n+unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, rest, opens, ss, i)) == True{} : Bool})
  -> {Nat.is_le(1n+unc(g, Bg.PJ{p2, j2} <> rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, Bg.PJ{p2, j2} <> rest, opens, ss, i)) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +ep = Lemma.nat_eq_sound(p, p2, Lemma.and_true_left(Nat.is_eq(p, p2), Nat.is_eq(i, j2), h))
      +ej = Lemma.nat_eq_sound(i, j2, Lemma.and_true_right_side(Nat.is_eq(p, p2), Nat.is_eq(i, j2), h))
      %ep : {Nat.is_le(1n+unc(g, Bg.PJ{_, j2} <> rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, Bg.PJ{_, j2} <> rest, opens, ss, i)) == True{} : Bool}
      %ej : {Nat.is_le(1n+unc(g, Bg.PJ{p, _} <> rest, Lz.Open{x, i, e} <> opens, ss, i), unc(g, Bg.PJ{p, _} <> rest, opens, ss, i)) == True{} : Bool}
      own_head(g, p, x, i, e, opens, ss, rest, hl, hu, unc_push(g, rest, x, i, e, opens, ss))
    case Inr{+m}:
      +a2 = {Run.notPick(covered(Gll.lhsOf(g, p2), j2, Lz.Open{x, i, e} <> opens, ss, i)) : Nat}
      +a = {Run.notPick(covered(Gll.lhsOf(g, p2), j2, opens, ss, i)) : Nat}
      +r2 = {unc(g, rest, Lz.Open{x, i, e} <> opens, ss, i) : Nat}
      +r = {unc(g, rest, opens, ss, i) : Nat}
      +both = le_add_both(a2, a, 1n+r2, r,
        pick_le(covered(Gll.lhsOf(g, p2), j2, opens, ss, i), covered(Gll.lhsOf(g, p2), j2, Lz.Open{x, i, e} <> opens, ss, i), h => cov_push(Gll.lhsOf(g, p2), j2, x, i, e, opens, ss, i, h)),
        later(m))
      +res = {(%Lemma.add_succ_right(a2, r2) : {Nat.is_le(_, Nat.add(a, r)) == True{} : Bool}
        both) : {Nat.is_le(1n+Nat.add(a2, r2), Nat.add(a, r)) == True{} : Bool}}
      res

law unc_enter:
  for +g: +List<Core.Production>
  for us: +List<Bg.PJ>
  for +p: Nat
  for +x: Nat
  for +i: Nat
  for +e: Gll.Edge
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +hm: {pjIn(Bg.PJ{p, i}, us) == True{} : Bool}
  for +hl: {Gll.lhsOf(g, p) == x : Nat}
  for +hu: {covered(x, i, opens, ss, i) == False{} : Bool}
  {Nat.is_le(1n+unc(g, us, Lz.Open{x, i, e} <> opens, ss, i), unc(g, us, opens, ss, i)) == True{} : Bool}

def unc_enter(g, us, p, x, i, e, opens, ss, hm, hl, hu):
  match us:
    case Nil{}:
      Empty.absurd({Nat.is_le(1n+unc(g, [], Lz.Open{x, i, e} <> opens, ss, i), unc(g, [], opens, ss, i)) == True{} : Bool}, Lemma.false_is_not_true(hm))
    case Con{Bg.PJ{+p2, +j2}, +rest}:
      strict_pick(g, p, x, i, e, opens, ss, p2, j2, rest,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(i, j2)), pjIn(Bg.PJ{p, i}, rest), hm), hl, hu,
        m => unc_enter(g, rest, p, x, i, e, opens, ss, m, hl, hu))

# ---- A return: the open call is popped, and its pair covered again ----

law stamp_keep:
  for b: Bool
  for +y: Nat
  for +j: Nat
  for +x: Nat
  for +start: Nat
  for +ss: +List<Lz.Stamp>
  for +h: {Lz.stamped(y, j, ss) == True{} : Bool}
  {Lz.stamped(y, j, Lz.stampIf(b, x, start, ss)) == True{} : Bool}

def stamp_keep(b, y, j, x, start, ss, h):
  match b:
    case True{}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(y, x), Nat.is_eq(j, start)), Lz.stamped(y, j, ss), h)
    case False{}:
      h

# The popped call's own pair: stamped when it read nothing, behind the position when it read something.
def pop_here(b: Bool, +x: Nat, +start: Nat, +rest: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat,
  +eb: {Nat.is_eq(start, i) == b : Bool},
  +hle: {Nat.is_le(start, i) == True{} : Bool})
  -> {covered(x, start, rest, Lz.stampIf(b, x, start, ss), i) == True{} : Bool}:
  match b:
    case True{}:
      Lemma.or_true_right_intro(Lz.openAt(x, start, rest), Bool.or(Lz.stamped(x, start, Lz.Stamp{x, start} <> ss), Nat.is_le(1n+start, i)),
        Lemma.or_true_left_intro(Lz.stamped(x, start, Lz.Stamp{x, start} <> ss), Nat.is_le(1n+start, i),
          Lemma.or_true_left_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(start, start)), Lz.stamped(x, start, ss),
            Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(start, start), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(start)))))
    case False{}:
      +ne = {(%Lemma.nat_eq_symm(start, i) : {_ == False{} : Bool} eb) : {Nat.is_eq(i, start) == False{} : Bool}}
      Lemma.or_true_right_intro(Lz.openAt(x, start, rest), Bool.or(Lz.stamped(x, start, ss), Nat.is_le(1n+start, i)),
        Lemma.or_true_right_intro(Lz.stamped(x, start, ss), Nat.is_le(1n+start, i), Lemma.le_succ_ne(start, i, hle, ne)))

def pop_open(+y: Nat, +j: Nat, +x: Nat, +start: Nat, +rest: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat,
  +hle: {Nat.is_le(start, i) == True{} : Bool},
  cases: Either<{Bool.and(Nat.is_eq(y, x), Nat.is_eq(j, start)) == True{} : Bool}, {Lz.openAt(y, j, rest) == True{} : Bool}>)
  -> {covered(y, j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +ey = Lemma.nat_eq_sound(y, x, Lemma.and_true_left(Nat.is_eq(y, x), Nat.is_eq(j, start), h))
      +ej = Lemma.nat_eq_sound(j, start, Lemma.and_true_right_side(Nat.is_eq(y, x), Nat.is_eq(j, start), h))
      %Equal.sym(Nat, y, x, ey) : {covered(_, j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}
      %Equal.sym(Nat, j, start, ej) : {covered(x, _, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}
      pop_here(Nat.is_eq(start, i), x, start, rest, ss, i, {==}, hle)
    case Inr{+o}:
      Lemma.or_true_left_intro(Lz.openAt(y, j, rest), Bool.or(Lz.stamped(y, j, Lz.stampIf(Nat.is_eq(start, i), x, start, ss)), Nat.is_le(1n+j, i)), o)

def pop_rest(+y: Nat, +j: Nat, +x: Nat, +start: Nat, +rest: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat,
  cases: Either<{Lz.stamped(y, j, ss) == True{} : Bool}, {Nat.is_le(1n+j, i) == True{} : Bool}>)
  -> {covered(y, j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}:
  match cases:
    case Inl{+a}:
      Lemma.or_true_right_intro(Lz.openAt(y, j, rest), Bool.or(Lz.stamped(y, j, Lz.stampIf(Nat.is_eq(start, i), x, start, ss)), Nat.is_le(1n+j, i)),
        Lemma.or_true_left_intro(Lz.stamped(y, j, Lz.stampIf(Nat.is_eq(start, i), x, start, ss)), Nat.is_le(1n+j, i), stamp_keep(Nat.is_eq(start, i), y, j, x, start, ss, a)))
    case Inr{+b}:
      Lemma.or_true_right_intro(Lz.openAt(y, j, rest), Bool.or(Lz.stamped(y, j, Lz.stampIf(Nat.is_eq(start, i), x, start, ss)), Nat.is_le(1n+j, i)),
        Lemma.or_true_right_intro(Lz.stamped(y, j, Lz.stampIf(Nat.is_eq(start, i), x, start, ss)), Nat.is_le(1n+j, i), b))

def pop_pick(+y: Nat, +j: Nat, +x: Nat, +start: Nat, +e: Gll.Edge, +rest: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat,
  +hle: {Nat.is_le(start, i) == True{} : Bool},
  cases: Either<{Lz.openAt(y, j, Lz.Open{x, start, e} <> rest) == True{} : Bool}, {Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i)) == True{} : Bool}>)
  -> {covered(y, j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}:
  match cases:
    case Inl{+a}:
      pop_open(y, j, x, start, rest, ss, i, hle, Lemma.or_true_cases(Bool.and(Nat.is_eq(y, x), Nat.is_eq(j, start)), Lz.openAt(y, j, rest), a))
    case Inr{+b}:
      pop_rest(y, j, x, start, rest, ss, i, Lemma.or_true_cases(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i), b))

law cov_pop:
  for +y: Nat
  for +j: Nat
  for +x: Nat
  for +start: Nat
  for +e: Gll.Edge
  for +rest: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +hle: {Nat.is_le(start, i) == True{} : Bool}
  for +h: {covered(y, j, Lz.Open{x, start, e} <> rest, ss, i) == True{} : Bool}
  {covered(y, j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) == True{} : Bool}

def cov_pop(y, j, x, start, e, rest, ss, i, hle, h):
  pop_pick(y, j, x, start, e, rest, ss, i, hle, Lemma.or_true_cases(Lz.openAt(y, j, Lz.Open{x, start, e} <> rest), Bool.or(Lz.stamped(y, j, ss), Nat.is_le(1n+j, i)), h))

law unc_pop:
  for +g: +List<Core.Production>
  for us: +List<Bg.PJ>
  for +x: Nat
  for +start: Nat
  for +e: Gll.Edge
  for +rest: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +hle: {Nat.is_le(start, i) == True{} : Bool}
  {Nat.is_le(unc(g, us, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i), unc(g, us, Lz.Open{x, start, e} <> rest, ss, i)) == True{} : Bool}

def unc_pop(g, us, x, start, e, rest, ss, i, hle):
  match us:
    case Nil{}:
      {==}
    case Con{Bg.PJ{+p, +j}, +rest2}:
      le_add_both(Run.notPick(covered(Gll.lhsOf(g, p), j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i)), Run.notPick(covered(Gll.lhsOf(g, p), j, Lz.Open{x, start, e} <> rest, ss, i)),
        unc(g, rest2, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i), unc(g, rest2, Lz.Open{x, start, e} <> rest, ss, i),
        pick_le(covered(Gll.lhsOf(g, p), j, Lz.Open{x, start, e} <> rest, ss, i), covered(Gll.lhsOf(g, p), j, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i),
          h => cov_pop(Gll.lhsOf(g, p), j, x, start, e, rest, ss, i, hle, h)),
        unc_pop(g, rest2, x, start, e, rest, ss, i, hle))

# ======== A CALL MADE IN PLACE ========

def isSomeN(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{v}:
      True{}
    case None{}:
      False{}

def valOr(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{+v}:
      v
    case None{}:
      0n

def none_not_some(+p: Nat, +h: {None{} == Some{p} : Maybe<&2, Nat>}) -> Empty:
  Lemma.false_is_not_true(Equal.cong(Maybe<&2, Nat>, Bool, v => isSomeN(v), None{}, Some{p}, h))

# A call goes in place only when it is not open.
law onlyif_open:
  for a: Bool
  for b: Bool
  for c: Bool
  for +ds: +List<Gll.Desc>
  for +p: Nat
  for +h: {Lz.onlyIf(Bool.or(a, Bool.or(b, c)), ds) == Some{p} : Maybe<&2, Nat>}
  {c == False{} : Bool}

def onlyif_open(a, b, c, ds, p, h):
  match a b c:
    case True{} +b0 +c0:
      Empty.absurd({c0 == False{} : Bool}, none_not_some(p, h))
    case False{} True{} +c0:
      Empty.absurd({c0 == False{} : Bool}, none_not_some(p, h))
    case False{} False{} True{}:
      Empty.absurd({True{} == False{} : Bool}, none_not_some(p, h))
    case False{} False{} False{}:
      {==}

law onlyif_one:
  for blk: Bool
  for +ds: +List<Gll.Desc>
  for +p: Nat
  for +h: {Lz.onlyIf(blk, ds) == Some{p} : Maybe<&2, Nat>}
  {Lz.onlyOne(ds) == Some{p} : Maybe<&2, Nat>}

def onlyif_one(blk, ds, p, h):
  match blk:
    case True{}:
      Empty.absurd({Lz.onlyOne(ds) == Some{p} : Maybe<&2, Nat>}, none_not_some(p, h))
    case False{}:
      h

# The one production is within the grammar...
law one_bound:
  for ds: +List<Gll.Desc>
  for +p: Nat
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +h: {Lz.onlyOne(ds) == Some{p} : Maybe<&2, Nat>}
  for +hb: {Run.descsBounded(ds, g, input) == True{} : Bool}
  {Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool}

def one_bound(ds, p, g, input, h, hb):
  match ds:
    case Nil{}:
      Empty.absurd({Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool}, none_not_some(p, h))
    case Con{Gll.Desc{+p2, +d2, +k2, +i2}, +rest}:
      match rest:
        case Nil{}:
          +ep = Equal.cong(Maybe<&2, Nat>, Nat, v => valOr(v), Some{p2}, Some{p}, h)
          +bd = Lemma.and_true_left(Run.descBound(Gll.Desc{p2, d2, k2, i2}, g, input), True{}, hb)
          +b1 = Lemma.and_true_left(Nat.is_le(1n+p2, List.length(&2, Core.Production, g)),
            Bool.and(Nat.is_le(d2, List.length(&2, Core.Sym, Core.rhsOf(g, p2))), Bool.and(Nat.is_le(k2, List.length(&2, Nat, input)), Nat.is_le(i2, List.length(&2, Nat, input)))), bd)
          +res = {(%ep : {Nat.is_le(1n+_, List.length(&2, Core.Production, g)) == True{} : Bool} b1) : {Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool}}
          res
        case Con{+d3, +rest3}:
          Empty.absurd({Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool}, none_not_some(p, h))

def key_one(+l: Nat, +k2: Nat, +x: Nat, +i: Nat,
  cases: Either<{Gll.keyEq(Gll.CKey{l, k2}, Gll.CKey{x, i}) == True{} : Bool}, {Gll.keyIn(Gll.CKey{l, k2}, []) == True{} : Bool}>)
  -> {l == x : Nat}:
  match cases:
    case Inl{+h}:
      Lemma.nat_eq_sound(l, x, Lemma.and_true_left(Nat.is_eq(l, x), Nat.is_eq(k2, i), h))
    case Inr{+h}:
      Empty.absurd({l == x : Nat}, Lemma.false_is_not_true(h))

# ... and a production of the called nonterminal.
law one_lhs:
  for ds: +List<Gll.Desc>
  for +p: Nat
  for +g: +List<Core.Production>
  for +x: Nat
  for +i: Nat
  for +h: {Lz.onlyOne(ds) == Some{p} : Maybe<&2, Nat>}
  for +hk: {Run.descsKeyed(ds, g, [Gll.CKey{x, i}]) == True{} : Bool}
  {Gll.lhsOf(g, p) == x : Nat}

def one_lhs(ds, p, g, x, i, h, hk):
  match ds:
    case Nil{}:
      Empty.absurd({Gll.lhsOf(g, p) == x : Nat}, none_not_some(p, h))
    case Con{Gll.Desc{+p2, +d2, +k2, +i2}, +rest}:
      match rest:
        case Nil{}:
          +ep = Equal.cong(Maybe<&2, Nat>, Nat, v => valOr(v), Some{p2}, Some{p}, h)
          +kin = Lemma.and_true_left(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, p2), k2}, [Gll.CKey{x, i}]), True{}, hk)
          +el = key_one(Gll.lhsOf(g, p2), k2, x, i, Lemma.or_true_cases(Gll.keyEq(Gll.CKey{Gll.lhsOf(g, p2), k2}, Gll.CKey{x, i}), Gll.keyIn(Gll.CKey{Gll.lhsOf(g, p2), k2}, []), kin))
          +res = {(%ep : {Gll.lhsOf(g, _) == x : Nat} el) : {Gll.lhsOf(g, p) == x : Nat}}
          res
        case Con{+d3, +rest3}:
          Empty.absurd({Gll.lhsOf(g, p) == x : Nat}, none_not_some(p, h))

# ======== EVERY PAIR IS COUNTED ========

law le_succ_false:
  for n: Nat
  {Nat.is_le(1n+n, n) == False{} : Bool}

def le_succ_false(n):
  match n:
    case 0n:
      {==}
    case 1n+m:
      le_succ_false(m)

def app_pick(+p: Nat, +j: Nat, +p2: Nat, +j2: Nat, +rest: +List<Bg.PJ>, +b: +List<Bg.PJ>,
  cases: Either<{Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)) == True{} : Bool}, {pjIn(Bg.PJ{p, j}, rest) == True{} : Bool}>,
  later: {pjIn(Bg.PJ{p, j}, rest) == True{} : Bool} -> {pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, rest, b)) == True{} : Bool})
  -> {pjIn(Bg.PJ{p, j}, Bg.PJ{p2, j2} <> List.append(&2, Bg.PJ, rest, b)) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      Lemma.or_true_left_intro(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)), pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, rest, b)), h)
    case Inr{+m}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)), pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, rest, b)), later(m))

law pj_app_left:
  for +p: Nat
  for +j: Nat
  for a: +List<Bg.PJ>
  for +b: +List<Bg.PJ>
  for +h: {pjIn(Bg.PJ{p, j}, a) == True{} : Bool}
  {pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, a, b)) == True{} : Bool}

def pj_app_left(p, j, a, b, h):
  match a:
    case Nil{}:
      Empty.absurd({pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, [], b)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Bg.PJ{+p2, +j2}, +rest}:
      app_pick(p, j, p2, j2, rest, b, Lemma.or_true_cases(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)), pjIn(Bg.PJ{p, j}, rest), h),
        m => pj_app_left(p, j, rest, b, m))

law pj_app_right:
  for +p: Nat
  for +j: Nat
  for a: +List<Bg.PJ>
  for +b: +List<Bg.PJ>
  for +h: {pjIn(Bg.PJ{p, j}, b) == True{} : Bool}
  {pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, a, b)) == True{} : Bool}

def pj_app_right(p, j, a, b, h):
  match a:
    case Nil{}:
      h
    case Con{Bg.PJ{+p2, +j2}, +rest}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(p, p2), Nat.is_eq(j, j2)), pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, rest, b)), pj_app_right(p, j, rest, b, h))

def uj_pick(b: Bool, +p: Nat, +j: Nat, +r: Nat,
  +eb: {Nat.is_eq(j, 1n+r) == b : Bool},
  +h: {Nat.is_le(j, 1n+r) == True{} : Bool},
  later: {Nat.is_le(j, r) == True{} : Bool} -> {pjIn(Bg.PJ{p, j}, Bg.uJ(p, r)) == True{} : Bool})
  -> {pjIn(Bg.PJ{p, j}, Bg.uJ(p, 1n+r)) == True{} : Bool}:
  match b:
    case True{}:
      Lemma.or_true_left_intro(Bool.and(Nat.is_eq(p, p), Nat.is_eq(j, 1n+r)), pjIn(Bg.PJ{p, j}, Bg.uJ(p, r)),
        Lemma.and_true_intro(Nat.is_eq(p, p), Nat.is_eq(j, 1n+r), Lemma.nat_eq_refl(p), eb))
    case False{}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(p, p), Nat.is_eq(j, 1n+r)), pjIn(Bg.PJ{p, j}, Bg.uJ(p, r)), later(C.le_pred_ne(j, r, h, eb)))

law pj_uj:
  for +p: Nat
  for +j: Nat
  for m: Nat
  for +h: {Nat.is_le(j, m) == True{} : Bool}
  {pjIn(Bg.PJ{p, j}, Bg.uJ(p, m)) == True{} : Bool}

def pj_uj(p, j, m, h):
  match m:
    case 0n:
      +ej = C.le_zero_eq(j, h)
      %Equal.sym(Nat, j, 0n, ej) : {pjIn(Bg.PJ{p, _}, [Bg.PJ{p, 0n}]) == True{} : Bool}
      Lemma.or_true_left_intro(Bool.and(Nat.is_eq(p, p), Nat.is_eq(0n, 0n)), False{},
        Lemma.and_true_intro(Nat.is_eq(p, p), Nat.is_eq(0n, 0n), Lemma.nat_eq_refl(p), {==}))
    case 1n+(+r):
      uj_pick(Nat.is_eq(j, 1n+r), p, j, r, {==}, h, hr => pj_uj(p, j, r, hr))

def up_pick(b: Bool, +p: Nat, +j: Nat, +r: Nat, +n: Nat,
  +eb: {Nat.is_eq(p, r) == b : Bool},
  +hp: {Nat.is_le(1n+p, 1n+r) == True{} : Bool},
  +hj: {Nat.is_le(j, n) == True{} : Bool},
  later: {Nat.is_le(1n+p, r) == True{} : Bool} -> {pjIn(Bg.PJ{p, j}, Bg.uP(r, n)) == True{} : Bool})
  -> {pjIn(Bg.PJ{p, j}, Bg.uP(1n+r, n)) == True{} : Bool}:
  match b:
    case True{}:
      +ep = Lemma.nat_eq_sound(p, r, eb)
      %ep : {pjIn(Bg.PJ{p, j}, List.append(&2, Bg.PJ, Bg.uJ(_, n), Bg.uP(_, n))) == True{} : Bool}
      pj_app_left(p, j, Bg.uJ(p, n), Bg.uP(p, n), pj_uj(p, j, n, hj))
    case False{}:
      pj_app_right(p, j, Bg.uJ(r, n), Bg.uP(r, n), later(C.le_pred_ne(1n+p, r, hp, eb)))

law pj_up:
  for +p: Nat
  for +j: Nat
  for c: Nat
  for +n: Nat
  for +hp: {Nat.is_le(1n+p, c) == True{} : Bool}
  for +hj: {Nat.is_le(j, n) == True{} : Bool}
  {pjIn(Bg.PJ{p, j}, Bg.uP(c, n)) == True{} : Bool}

def pj_up(p, j, c, n, hp, hj):
  match c:
    case 0n:
      Empty.absurd({pjIn(Bg.PJ{p, j}, Bg.uP(0n, n)) == True{} : Bool}, Lemma.false_is_not_true(hp))
    case 1n+(+r):
      up_pick(Nat.is_eq(p, r), p, j, r, n, {==}, hp, hj, h2 => pj_up(p, j, r, n, h2, hj))

# ======== EACH TRANSITION LOWERS THE POTENTIAL ========

def KU(+g: +List<Core.Production>, +input: +List<Nat>, +opens: +List<Lz.Open>, +ss: +List<Lz.Stamp>, +i: Nat) -> Nat:
  Bg.kt(Bg.kOf(g), unc(g, Bg.pairs(g, input), opens, ss, i))

# With an item at the dot: three more than the potential from the next dot.
law phi_some_le:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +fuel: Nat
  for +y: Core.Sym
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{y} : Maybe<&2, Core.Sym>}
  for +hb: {Nat.is_le(phi(g, input, q, d, opens, ss, i), fuel) == True{} : Bool}
  {Nat.is_le(1n+1n+1n+1n+1n+1n+Nat.add(Nat.add(costOf(g, opens), Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d))), KU(g, input, opens, ss, i)), fuel) == True{} : Bool}

def phi_some_le(g, input, q, d, opens, ss, i, fuel, y, e, hb):
  +h1 = {(%left_some(Core.rhsOf(g, q), d, y, e) : {Nat.is_le(1n+1n+1n+Nat.add(Nat.add(costOf(g, opens), Bg.tri(_)), KU(g, input, opens, ss, i)), fuel) == True{} : Bool}
    hb) : {Nat.is_le(1n+1n+1n+Nat.add(Nat.add(costOf(g, opens), 1n+1n+1n+Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d))), KU(g, input, opens, ss, i)), fuel) == True{} : Bool}}
  +h2 = {(%add3(costOf(g, opens), Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d))) : {Nat.is_le(1n+1n+1n+Nat.add(_, KU(g, input, opens, ss, i)), fuel) == True{} : Bool}
    h1) : {Nat.is_le(1n+1n+1n+Nat.add(1n+1n+1n+Nat.add(costOf(g, opens), Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d))), KU(g, input, opens, ss, i)), fuel) == True{} : Bool}}
  h2

law starts_succ:
  for opens: +List<Lz.Open>
  for +i: Nat
  for +h: {startsLe(opens, i) == True{} : Bool}
  {startsLe(opens, 1n+i) == True{} : Bool}

def starts_succ(opens, i, h):
  match opens:
    case Nil{}:
      {==}
    case Con{Lz.Open{+x, +start, +e}, +rest}:
      Lemma.and_true_intro(Nat.is_le(start, 1n+i), startsLe(rest, 1n+i),
        Lemma.le_succ_right(start, i, Lemma.and_true_left(Nat.is_le(start, i), startsLe(rest, i), h)),
        starts_succ(rest, i, Lemma.and_true_right_side(Nat.is_le(start, i), startsLe(rest, i), h)))

# A token read: three items fewer, no pair uncovered.
law tok_budget:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +f2: Nat
  for +y: Core.Sym
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{y} : Maybe<&2, Core.Sym>}
  for +hb: {Nat.is_le(phi(g, input, q, d, opens, ss, i), 1n+1n+f2) == True{} : Bool}
  {Nat.is_le(phi(g, input, q, 1n+d, opens, ss, 1n+i), f2) == True{} : Bool}

def tok_budget(g, input, q, d, opens, ss, i, f2, y, e, hb):
  +a = {Nat.add(costOf(g, opens), Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d))) : Nat}
  +h = phi_some_le(g, input, q, d, opens, ss, i, 1n+1n+f2, y, e, hb)
  +s1 = C.le_add_r(a, KU(g, input, opens, ss, 1n+i), KU(g, input, opens, ss, i),
    kt_mono(Bg.kOf(g), unc(g, Bg.pairs(g, input), opens, ss, 1n+i), unc(g, Bg.pairs(g, input), opens, ss, i), unc_tok(g, Bg.pairs(g, input), opens, ss, i)))
  Lemma.le_trans(1n+1n+1n+Nat.add(a, KU(g, input, opens, ss, 1n+i)), 1n+1n+1n+Nat.add(a, KU(g, input, opens, ss, i)), f2, s1,
    Lemma.le_trans(1n+1n+1n+Nat.add(a, KU(g, input, opens, ss, i)), 1n+1n+1n+1n+Nat.add(a, KU(g, input, opens, ss, i)), f2,
      le_succ_self(1n+1n+1n+Nat.add(a, KU(g, input, opens, ss, i))), h))

# A stamped call: three items fewer, the same pairs.
law hit_budget:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +f3: Nat
  for +y: Core.Sym
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{y} : Maybe<&2, Core.Sym>}
  for +hb: {Nat.is_le(phi(g, input, q, d, opens, ss, i), 1n+1n+1n+f3) == True{} : Bool}
  {Nat.is_le(phi(g, input, q, 1n+d, opens, ss, i), f3) == True{} : Bool}

def hit_budget(g, input, q, d, opens, ss, i, f3, y, e, hb):
  phi_some_le(g, input, q, d, opens, ss, i, 1n+1n+1n+f3, y, e, hb)

# A call made in place: its items and its caller's return, paid by its pair.
law enter_budget:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +f2: Nat
  for +y: Core.Sym
  for +p: Nat
  for +x: Nat
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{y} : Maybe<&2, Core.Sym>}
  for +hb: {Nat.is_le(phi(g, input, q, d, opens, ss, i), 1n+1n+f2) == True{} : Bool}
  for +hm: {pjIn(Bg.PJ{p, i}, Bg.pairs(g, input)) == True{} : Bool}
  for +hl: {Gll.lhsOf(g, p) == x : Nat}
  for +hu: {covered(x, i, opens, ss, i) == False{} : Bool}
  {Nat.is_le(phi(g, input, p, 0n, Lz.Open{x, i, Gll.Edge{q, d, k}} <> opens, ss, i), f2) == True{} : Bool}

def enter_budget(g, input, q, d, k, opens, ss, i, f2, y, p, x, e, hb, hm, hl, hu):
  +c = {costOf(g, opens) : Nat}
  +tl = {Bg.tri(Bg.left(Core.rhsOf(g, q), 1n+d)) : Nat}
  +a = {Nat.add(c, tl) : Nat}
  +tp = {Bg.tri(Bg.left(Core.rhsOf(g, p), 0n)) : Nat}
  +tr = {Bg.tri(Bg.maxLeft(g)) : Nat}
  +u2 = {unc(g, Bg.pairs(g, input), Lz.Open{x, i, Gll.Edge{q, d, k}} <> opens, ss, i) : Nat}
  +k2 = {Bg.kt(Bg.kOf(g), u2) : Nat}
  +ku = {KU(g, input, opens, ss, i) : Nat}
  +h = phi_some_le(g, input, q, d, opens, ss, i, 1n+1n+f2, y, e, hb)
  +s1 = C.le_add_l(Nat.add(a, tp), Nat.add(a, tr), k2, C.le_add_r(a, tp, tr, tri_mono(Bg.left(Core.rhsOf(g, p), 0n), Bg.maxLeft(g), rhs_le_max(g, p))))
  +s2 = {(%Lemma.add_assoc(a, tr, k2) : {Nat.is_le(Nat.add(Nat.add(a, tp), k2), _) == True{} : Bool}
    s1) : {Nat.is_le(Nat.add(Nat.add(a, tp), k2), Nat.add(a, Nat.add(tr, k2))) == True{} : Bool}}
  +s3 = C.le_add_r(a, Bg.kt(Bg.kOf(g), 1n+u2), ku, kt_mono(Bg.kOf(g), 1n+u2, unc(g, Bg.pairs(g, input), opens, ss, i), unc_enter(g, Bg.pairs(g, input), p, x, i, Gll.Edge{q, d, k}, opens, ss, hm, hl, hu)))
  +s4 = {(%add3(a, Nat.add(tr, k2)) : {Nat.is_le(_, Nat.add(a, ku)) == True{} : Bool}
    s3) : {Nat.is_le(1n+1n+1n+Nat.add(a, Nat.add(tr, k2)), Nat.add(a, ku)) == True{} : Bool}}
  +s5 = Lemma.le_trans(1n+1n+1n+Nat.add(Nat.add(a, tp), k2), 1n+1n+1n+Nat.add(a, Nat.add(tr, k2)), Nat.add(a, ku), s2, s4)
  +s6 = Lemma.le_trans(1n+1n+1n+1n+1n+1n+1n+Nat.add(Nat.add(a, tp), k2), 1n+1n+1n+1n+Nat.add(a, ku), f2, s5, h)
  %Equal.sym(Nat, Nat.add(c, 1n+1n+1n+1n+tl), 1n+1n+1n+1n+a, add4(c, tl)) : {Nat.is_le(1n+1n+1n+Nat.add(Nat.add(_, tp), k2), f2) == True{} : Bool}
  s6

# A return: the caller's return used up, its pair covered again.
law pop_budget:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +x: Nat
  for +start: Nat
  for +cq: Nat
  for +cd: Nat
  for +ck: Nat
  for +rest: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  for +f2: Nat
  for +hb: {Nat.is_le(phi(g, input, q, d, Lz.Open{x, start, Gll.Edge{cq, cd, ck}} <> rest, ss, i), 1n+1n+f2) == True{} : Bool}
  for +hle: {Nat.is_le(start, i) == True{} : Bool}
  {Nat.is_le(phi(g, input, cq, 1n+cd, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i), f2) == True{} : Bool}

def pop_budget(g, input, q, d, x, start, cq, cd, ck, rest, ss, i, f2, hb, hle):
  +b = {Nat.add(costOf(g, rest), Bg.tri(Bg.left(Core.rhsOf(g, cq), 1n+cd))) : Nat}
  +t = {Bg.tri(Bg.left(Core.rhsOf(g, q), d)) : Nat}
  +ku = {KU(g, input, Lz.Open{x, start, Gll.Edge{cq, cd, ck}} <> rest, ss, i) : Nat}
  +k2 = {KU(g, input, rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i) : Nat}
  +h1 = {(%add4(costOf(g, rest), Bg.tri(Bg.left(Core.rhsOf(g, cq), 1n+cd))) : {Nat.is_le(1n+1n+1n+Nat.add(Nat.add(_, t), ku), 1n+1n+f2) == True{} : Bool}
    hb) : {Nat.is_le(1n+1n+1n+1n+1n+1n+1n+Nat.add(Nat.add(b, t), ku), 1n+1n+f2) == True{} : Bool}}
  +t1 = C.le_add_r(b, k2, ku, kt_mono(Bg.kOf(g), unc(g, Bg.pairs(g, input), rest, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), i),
    unc(g, Bg.pairs(g, input), Lz.Open{x, start, Gll.Edge{cq, cd, ck}} <> rest, ss, i), unc_pop(g, Bg.pairs(g, input), x, start, Gll.Edge{cq, cd, ck}, rest, ss, i, hle)))
  +t2 = C.le_add_l(b, Nat.add(b, t), ku, Lemma.le_add_right(b, t))
  +t3 = Lemma.le_trans(Nat.add(b, k2), Nat.add(b, ku), Nat.add(Nat.add(b, t), ku), t1, t2)
  +y = {Nat.add(Nat.add(b, t), ku) : Nat}
  +t4 = Lemma.le_trans(1n+1n+1n+y, 1n+1n+1n+1n+y, 1n+1n+1n+1n+1n+y, le_succ_self(1n+1n+1n+y), le_succ_self(1n+1n+1n+1n+y))
  Lemma.le_trans(1n+1n+1n+Nat.add(b, k2), 1n+1n+1n+1n+1n+y, f2, Lemma.le_trans(1n+1n+1n+Nat.add(b, k2), 1n+1n+1n+y, 1n+1n+1n+1n+1n+y, t3, t4), h1)

# ======== THE INLINE RUN IS NEVER CUT ========

def Ends(fuel: Nat, next: Lz.Next, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> Type:
  {isCut(Lz.inline(fuel, next, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s)) == False{} : Bool}

def tok_step(b: Bool, +f2: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  later: {b == True{} : Bool} -> Ends(f2, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pf, fr, ss, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s)))
  -> Ends(1n+f2, Lz.Token{b}, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s):
  match b:
    case True{}:
      later({==})
    case False{}:
      {==}

def ret_step(b: Bool, +f2: Nat, +kc: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  later: {b == True{} : Bool} -> Ends(f2, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pf, fr, ss, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s)))
  -> Ends(1n+f2, Lz.Return{b, kc}, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s):
  match b:
    case True{}:
      later({==})
    case False{}:
      {==}

def call_step(m: Maybe<&2, Nat>, hh: Bool, +f2: Nat, +x: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  enter: @p: Nat -> {m == Some{p} : Maybe<&2, Nat>} -> {hh == False{} : Bool} -> Ends(f2, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, p), 0n)}, Lz.Open{x, i, Gll.Edge{q, d, k}} <> opens, pf, Nat.max(fr, 1n+i), ss, pred, grammar, input, p, 0n, i, i, s),
  hit: Ends(f2, Lz.Return{Gll.needHolds(Gll.needAt(grammar, q, d), i, i), i}, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s))
  -> Ends(1n+f2, Lz.Call{x, m, hh}, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s):
  match m hh:
    case Some{+p} True{}:
      hit
    case Some{+p} False{}:
      enter(p, {==}, {==})
    case None{} _:
      {==}

# A return whose need held: the stamp is the one for a call that read nothing.
def rw_ok(ok: Bool, +eok: {ok == True{} : Bool}, +f2: Nat, +item: Maybe<&2, Core.Sym>, +rest: +List<Lz.Open>, +pf: Nat, +fr: Nat, +x: Nat, +start: Nat, +ss: +List<Lz.Stamp>,
  +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  rec: Ends(f2, Lz.Item{item}, rest, pf, fr, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), pred, grammar, input, q, d, k, i, s))
  -> Ends(f2, Lz.Item{item}, rest, pf, fr, Lz.stampIf(Bool.and(ok, Nat.is_eq(start, i)), x, start, ss), pred, grammar, input, q, d, k, i, s):
  match ok:
    case True{}:
      rec
    case False{}:
      Empty.absurd(Ends(f2, Lz.Item{item}, rest, pf, fr, Lz.stampIf(Bool.and(False{}, Nat.is_eq(start, i)), x, start, ss), pred, grammar, input, q, d, k, i, s), Lemma.false_is_not_true(eok))

law cov_false:
  for a: Bool
  for b: Bool
  for c: Bool
  for +ea: {a == False{} : Bool}
  for +eb: {b == False{} : Bool}
  for +ec: {c == False{} : Bool}
  {Bool.or(a, Bool.or(b, c)) == False{} : Bool}

def cov_false(a, b, c, ea, eb, ec):
  match a b c:
    case True{} +b0 +c0:
      Empty.absurd({Bool.or(True{}, Bool.or(b0, c0)) == False{} : Bool}, Lemma.true_is_not_false(ea))
    case False{} True{} +c0:
      Empty.absurd({Bool.or(False{}, Bool.or(True{}, c0)) == False{} : Bool}, Lemma.true_is_not_false(eb))
    case False{} False{} True{}:
      Empty.absurd({Bool.or(False{}, Bool.or(False{}, True{})) == False{} : Bool}, Lemma.true_is_not_false(ec))
    case False{} False{} False{}:
      {==}

# ONE INLINE RUN ENDS: with fuel at least the potential, the run is never cut.
law item_ends:
  for fuel: Nat
  for item: Maybe<&2, Core.Sym>
  for opens: +List<Lz.Open>
  for +pf: Nat
  for +fr: Nat
  for +ss: +List<Lz.Stamp>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(grammar, q), d) == item : Maybe<&2, Core.Sym>}
  for +hb: {Nat.is_le(phi(grammar, input, q, d, opens, ss, i), fuel) == True{} : Bool}
  for +ho: {startsLe(opens, i) == True{} : Bool}
  for +hi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool}
  Ends(fuel, Lz.Item{item}, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s)

def item_ends(fuel, item, opens, pf, fr, ss, pred, grammar, input, q, d, k, i, s, e, hb, ho, hi):
  match fuel item opens:
    case 0n +it +os:
      Empty.absurd(Ends(0n, Lz.Item{it}, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s), Lemma.false_is_not_true(hb))
    case 1n+0n +it +os:
      Empty.absurd(Ends(1n, Lz.Item{it}, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s), Lemma.false_is_not_true(hb))
    case 1n+(1n+0n) +it +os:
      Empty.absurd(Ends(1n+1n, Lz.Item{it}, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s), Lemma.false_is_not_true(hb))
    case 1n+(1n+(1n+(+f3))) Some{Core.Terminal{+t}} +os:
      tok_step(Core.tokIs(Core.tokAt(input, i), t), 1n+f3, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s,
        +eb => item_ends(1n+f3, Gll.nthSym(Core.rhsOf(grammar, q), 1n+d), os, pf, fr, ss, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s),
          {==}, tok_budget(grammar, input, q, d, os, ss, i, 1n+f3, Core.Terminal{t}, e, hb), starts_succ(os, i, ho), R.tok_lt(input, i, t, eb)))
    case 1n+(1n+(1n+(+f3))) Some{Core.Nonterminal{+x, +need}} +os:
      +ds = {Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      +blk = {Bool.or(Bool.not(Nat.is_le(pf, i)), Bool.or(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Lz.openAt(x, i, os))) : Bool}
      call_step(Lz.only(pf, pred, grammar, input, x, i, os, s), Lz.stamped(x, i, ss), 1n+f3, x, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s,
        +p => +em => +eh => item_ends(1n+f3, Gll.nthSym(Core.rhsOf(grammar, p), 0n), Lz.Open{x, i, Gll.Edge{q, d, k}} <> os, pf, Nat.max(fr, 1n+i), ss, pred, grammar, input, p, 0n, i, i, s, {==},
          enter_budget(grammar, input, q, d, k, os, ss, i, 1n+f3, Core.Nonterminal{x, need}, p, x, e, hb,
            pj_up(p, i, List.length(&2, Core.Production, grammar), List.length(&2, Nat, input),
              one_bound(ds, p, grammar, input, onlyif_one(blk, ds, p, em), R.seeds_bounded(grammar, 0n, grammar, input, pred, Core.tokAt(input, i), x, i, {==}, hi)), hi),
            one_lhs(ds, p, grammar, x, i, onlyif_one(blk, ds, p, em),
              R.seeds_keyed(grammar, 0n, grammar, input, pred, Core.tokAt(input, i), x, i, [Gll.CKey{x, i}], {==},
                Lemma.or_true_left_intro(Gll.keyEq(Gll.CKey{x, i}, Gll.CKey{x, i}), Gll.keyIn(Gll.CKey{x, i}, []), R.key_eq_refl(Gll.CKey{x, i})))),
            cov_false(Lz.openAt(x, i, os), Lz.stamped(x, i, ss), Nat.is_le(1n+i, i),
              onlyif_open(Bool.not(Nat.is_le(pf, i)), Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Lz.openAt(x, i, os), ds, p, em), eh, le_succ_false(i))),
          Lemma.and_true_intro(Nat.is_le(i, i), startsLe(os, i), Lemma.le_refl(i), ho), hi),
        ret_step(Gll.needHolds(Gll.needAt(grammar, q, d), i, i), f3, i, os, pf, fr, ss, pred, grammar, input, q, d, k, i, s,
          eok => item_ends(f3, Gll.nthSym(Core.rhsOf(grammar, q), 1n+d), os, pf, fr, ss, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s),
            {==}, hit_budget(grammar, input, q, d, os, ss, i, f3, Core.Nonterminal{x, need}, e, hb), ho, hi)))
    case 1n+(1n+(1n+(+f3))) None{} Nil{}:
      {==}
    case 1n+(1n+(1n+(+f3))) None{} Con{Lz.Open{+x, +start, Gll.Edge{+cq, +cd, +ck}}, +rest}:
      +ok = {Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i) : Bool}
      +hle = Lemma.and_true_left(Nat.is_le(start, i), startsLe(rest, i), ho)
      ret_step(ok, 1n+f3, start, rest, pf, fr, Lz.stampIf(Bool.and(ok, Nat.is_eq(start, i)), x, start, ss), pred, grammar, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s),
        +eok => rw_ok(ok, eok, 1n+f3, Gll.nthSym(Core.rhsOf(grammar, cq), 1n+cd), rest, pf, fr, x, start, ss, pred, grammar, input, cq, 1n+cd, ck, i,
          Gll.withStep(Core.Bsr{cq, 1n+cd, ck, start, i}, Gll.emptyIf(d, q, k, i, s)),
          item_ends(1n+f3, Gll.nthSym(Core.rhsOf(grammar, cq), 1n+cd), rest, pf, fr, Lz.stampIf(Nat.is_eq(start, i), x, start, ss), pred, grammar, input, cq, 1n+cd, ck, i,
            Gll.withStep(Core.Bsr{cq, 1n+cd, ck, start, i}, Gll.emptyIf(d, q, k, i, s)), {==},
            pop_budget(grammar, input, q, d, x, start, cq, cd, ck, rest, ss, i, 1n+f3, hb, hle),
            Lemma.and_true_right_side(Nat.is_le(start, i), startsLe(rest, i), ho), hi)))

# ======== EVERY INLINE RUN OF THE LOOP ENDS ========

law left_le0:
  for items: +List<Core.Sym>
  for d: Nat
  {Nat.is_le(Bg.left(items, d), Bg.left(items, 0n)) == True{} : Bool}

def left_le0(items, d):
  match items d:
    case Nil{} +d0:
      {==}
    case Con{+x, +rest} 0n:
      Lemma.le_refl(1n+Bg.left(rest, 0n))
    case Con{+x, +rest} 1n+(+m):
      Lemma.le_succ_right(Bg.left(rest, m), Bg.left(rest, 0n), left_le0(rest, m))

law unc_le_len:
  for +g: +List<Core.Production>
  for us: +List<Bg.PJ>
  for +opens: +List<Lz.Open>
  for +ss: +List<Lz.Stamp>
  for +i: Nat
  {Nat.is_le(unc(g, us, opens, ss, i), List.length(&2, Bg.PJ, us)) == True{} : Bool}

def pick_one(b: Bool) -> {Nat.is_le(Run.notPick(b), 1n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def unc_le_len(g, us, opens, ss, i):
  match us:
    case Nil{}:
      {==}
    case Con{Bg.PJ{+p, +j}, +rest}:
      le_add_both(Run.notPick(covered(Gll.lhsOf(g, p), j, opens, ss, i)), 1n, unc(g, rest, opens, ss, i), List.length(&2, Bg.PJ, rest),
        pick_one(covered(Gll.lhsOf(g, p), j, opens, ss, i)), unc_le_len(g, rest, opens, ss, i))

# A descriptor's inline run, started with no open call, ends with the depth bound as fuel.
law run_inline_ends:
  for +depth: Nat
  for +fr: Nat
  for +ss: +List<Lz.Stamp>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +hd: {Nat.is_le(Bg.depthBound(grammar, input), depth) == True{} : Bool}
  for +hi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool}
  {isCut(Lz.inline(depth, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], fr, fr, ss, pred, grammar, input, q, d, k, i, s)) == False{} : Bool}

def run_inline_ends(depth, fr, ss, pred, grammar, input, q, d, k, i, s, hd, hi):
  +tq = {Bg.tri(Bg.left(Core.rhsOf(grammar, q), d)) : Nat}
  +tr = {Bg.tri(Bg.maxLeft(grammar)) : Nat}
  +u = {unc(grammar, Bg.pairs(grammar, input), [], ss, i) : Nat}
  +n = {List.length(&2, Bg.PJ, Bg.pairs(grammar, input)) : Nat}
  +h1 = tri_mono(Bg.left(Core.rhsOf(grammar, q), d), Bg.maxLeft(grammar),
    Lemma.le_trans(Bg.left(Core.rhsOf(grammar, q), d), Bg.left(Core.rhsOf(grammar, q), 0n), Bg.maxLeft(grammar), left_le0(Core.rhsOf(grammar, q), d), rhs_le_max(grammar, q)))
  +h2 = kt_mono(Bg.kOf(grammar), u, n, unc_le_len(grammar, Bg.pairs(grammar, input), [], ss, i))
  +hp = le_add_both(tq, tr, Bg.kt(Bg.kOf(grammar), u), Bg.kt(Bg.kOf(grammar), n), h1, h2)
  item_ends(depth, Gll.nthSym(Core.rhsOf(grammar, q), d), [], fr, fr, ss, pred, grammar, input, q, d, k, i, s, {==},
    Lemma.le_trans(phi(grammar, input, q, d, [], ss, i), Bg.depthBound(grammar, input), depth, hp, hd), {==}, hi)

# ======== THE LOOP: BOUNDS AND THE MEASURE ========
#
# Every descriptor, return edge and pop of the state lies within the grammar and the input, and
# no operation raises the measure (unseen descriptors of the universe, plus the to-do list): a
# new descriptor is one fewer unseen and one more to do. The loop takes one descriptor off the
# to-do list per round, so it ends within 1 + |univ| rounds.

def wfOf(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>) -> Bool:
  Bool.and(Run.descsBounded(seen, g, input), Bool.and(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input))))

def wfB(+g: +List<Core.Production>, +input: +List<Nat>, s: Gll.GState) -> Bool:
  match s:
    case Gll.GState{+seen, +todo, cs, +rs, +ps, ys}:
      wfOf(g, input, seen, todo, rs, ps)

def good(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState) -> Bool:
  Bool.and(wfB(g, input, t), Nat.is_le(Run.meas(g, input, t), Run.meas(g, input, s)))

law good_refl:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  {good(g, input, s, s) == True{} : Bool}

def good_refl(g, input, s, hw):
  Lemma.and_true_intro(wfB(g, input, s), Nat.is_le(Run.meas(g, input, s), Run.meas(g, input, s)), hw, Lemma.le_refl(Run.meas(g, input, s)))

law good_wf:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +h: {good(g, input, s, t) == True{} : Bool}
  {wfB(g, input, t) == True{} : Bool}

def good_wf(g, input, s, t, h):
  Lemma.and_true_left(wfB(g, input, t), Nat.is_le(Run.meas(g, input, t), Run.meas(g, input, s)), h)

law good_trans:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +u: Gll.GState
  for +h1: {good(g, input, s, t) == True{} : Bool}
  for +h2: {good(g, input, t, u) == True{} : Bool}
  {good(g, input, s, u) == True{} : Bool}

def good_trans(g, input, s, t, u, h1, h2):
  Lemma.and_true_intro(wfB(g, input, u), Nat.is_le(Run.meas(g, input, u), Run.meas(g, input, s)), good_wf(g, input, t, u, h2),
    Lemma.le_trans(Run.meas(g, input, u), Run.meas(g, input, t), Run.meas(g, input, s),
      Lemma.and_true_right_side(wfB(g, input, u), Nat.is_le(Run.meas(g, input, u), Run.meas(g, input, t)), h2),
      Lemma.and_true_right_side(wfB(g, input, t), Nat.is_le(Run.meas(g, input, t), Run.meas(g, input, s)), h1)))

# Two states with the same descriptors, todo and pops: only the edges may differ.
law good_same:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +seen: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +cs: +List<Gll.CKey>
  for +cs2: +List<Gll.CKey>
  for +rs: +List<Gll.Ret>
  for +rs2: +List<Gll.Ret>
  for +ps: +List<Gll.Pop>
  for +ps2: +List<Gll.Pop>
  for +ys: +List<Core.Bsr>
  for +ys2: +List<Core.Bsr>
  for +hw: {wfOf(g, input, seen, todo, rs2, ps2) == True{} : Bool}
  {good(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.GState{seen, todo, cs2, rs2, ps2, ys2}) == True{} : Bool}

def good_same(g, input, seen, todo, cs, cs2, rs, rs2, ps, ps2, ys, ys2, hw):
  Lemma.and_true_intro(wfOf(g, input, seen, todo, rs2, ps2), Nat.is_le(Run.meas(g, input, Gll.GState{seen, todo, cs2, rs2, ps2, ys2}), Run.meas(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})),
    hw, Lemma.le_refl(Run.meas(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})))

# The parts of the invariant.
def wf_seen(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +h: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}) -> {Run.descsBounded(seen, g, input) == True{} : Bool}:
  Lemma.and_true_left(Run.descsBounded(seen, g, input), Bool.and(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input))), h)

def wf_r1(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +h: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}) -> {Bool.and(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input))) == True{} : Bool}:
  Lemma.and_true_right_side(Run.descsBounded(seen, g, input), Bool.and(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input))), h)

def wf_todo(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +h: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}) -> {Run.descsBounded(todo, g, input) == True{} : Bool}:
  Lemma.and_true_left(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input)), wf_r1(g, input, seen, todo, rs, ps, h))

def wf_rets(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +h: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}) -> {Run.retsBounded(rs, g, input) == True{} : Bool}:
  Lemma.and_true_left(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input),
    Lemma.and_true_right_side(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input)), wf_r1(g, input, seen, todo, rs, ps, h)))

def wf_pops(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +h: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}) -> {Run.popsBounded(ps, input) == True{} : Bool}:
  Lemma.and_true_right_side(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input),
    Lemma.and_true_right_side(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input)), wf_r1(g, input, seen, todo, rs, ps, h)))

def wf_make(+g: +List<Core.Production>, +input: +List<Nat>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>,
  +a: {Run.descsBounded(seen, g, input) == True{} : Bool}, +b: {Run.descsBounded(todo, g, input) == True{} : Bool},
  +c: {Run.retsBounded(rs, g, input) == True{} : Bool}, +d: {Run.popsBounded(ps, input) == True{} : Bool})
  -> {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool}:
  Lemma.and_true_intro(Run.descsBounded(seen, g, input), Bool.and(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input))), a,
    Lemma.and_true_intro(Run.descsBounded(todo, g, input), Bool.and(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input)), b,
      Lemma.and_true_intro(Run.retsBounded(rs, g, input), Run.popsBounded(ps, input), c, d)))

# ---- Descriptors and steps ----

def desc_pick(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +d: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +ek: {Gll.descIn(d, seen) == known : Bool},
  +hw: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool},
  +bd: {Run.descBound(d, g, input) == True{} : Bool})
  -> {good(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.descPick(known, d, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match known:
    case True{}:
      good_refl(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, hw)
    case False{}:
      Lemma.and_true_intro(wfOf(g, input, d <> seen, d <> todo, rs, ps), Nat.is_le(Run.meas(g, input, Gll.GState{d <> seen, d <> todo, cs, rs, ps, ys}), Run.meas(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})),
        wf_make(g, input, d <> seen, d <> todo, rs, ps,
          Lemma.and_true_intro(Run.descBound(d, g, input), Run.descsBounded(seen, g, input), bd, wf_seen(g, input, seen, todo, rs, ps, hw)),
          Lemma.and_true_intro(Run.descBound(d, g, input), Run.descsBounded(todo, g, input), bd, wf_todo(g, input, seen, todo, rs, ps, hw)),
          wf_rets(g, input, seen, todo, rs, ps, hw), wf_pops(g, input, seen, todo, rs, ps, hw)),
        R.meas_new(g, input, d, seen, todo, ek, bd))

law with_desc_good:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +d: Gll.Desc
  for s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +bd: {Run.descBound(d, g, input) == True{} : Bool}
  {good(g, input, s, Gll.withDesc(d, s)) == True{} : Bool}

def with_desc_good(g, input, d, s, hw, bd):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      desc_pick(Gll.descIn(d, seen), g, input, d, seen, todo, cs, rs, ps, ys, {==}, hw, bd)

def step_pick(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +y: Core.Bsr, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +hw: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool})
  -> {good(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.stepPick(known, y, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match known:
    case True{}:
      good_refl(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, hw)
    case False{}:
      good_same(g, input, seen, todo, cs, cs, rs, rs, ps, ps, ys, y <> ys, hw)

law with_step_good:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +y: Core.Bsr
  for s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  {good(g, input, s, Gll.withStep(y, s)) == True{} : Bool}

def with_step_good(g, input, y, s, hw):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      step_pick(Core.member(y, ys), g, input, y, seen, todo, cs, rs, ps, ys, hw)

law empty_good:
  for dot: Nat
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  {good(g, input, s, Gll.emptyIf(dot, q, k, i, s)) == True{} : Bool}

def empty_good(dot, g, input, q, k, i, s, hw):
  match dot:
    case 0n:
      with_step_good(g, input, Core.Bsr{q, 0n, k, i, i}, s, hw)
    case 1n+(+m):
      good_refl(g, input, s, hw)

law with_descs_good:
  for ds: +List<Gll.Desc>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +hb: {Run.descsBounded(ds, g, input) == True{} : Bool}
  {good(g, input, s, Gll.withDescs(ds, s)) == True{} : Bool}

def with_descs_good(ds, g, input, s, hw, hb):
  match ds:
    case Nil{}:
      good_refl(g, input, s, hw)
    case Con{+d, +rest}:
      +h1 = with_desc_good(g, input, d, s, hw, Lemma.and_true_left(Run.descBound(d, g, input), Run.descsBounded(rest, g, input), hb))
      good_trans(g, input, s, Gll.withDesc(d, s), Gll.withDescs(rest, Gll.withDesc(d, s)), h1,
        with_descs_good(rest, g, input, Gll.withDesc(d, s), good_wf(g, input, s, Gll.withDesc(d, s), h1), Lemma.and_true_right_side(Run.descBound(d, g, input), Run.descsBounded(rest, g, input), hb)))

# ---- Resuming ----

def res_pick(ok: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +index: Nat, +dot: Nat, +k: Nat, +kc: Nat, +j: Nat, +s: Gll.GState,
  +hw: {wfB(g, input, s) == True{} : Bool},
  +bd: {Run.descBound(Gll.Desc{index, 1n+dot, k, j}, g, input) == True{} : Bool})
  -> {good(g, input, s, Gll.resumePick(ok, index, dot, k, kc, j, s)) == True{} : Bool}:
  match ok:
    case True{}:
      +h1 = with_desc_good(g, input, Gll.Desc{index, 1n+dot, k, j}, s, hw, bd)
      good_trans(g, input, s, Gll.withDesc(Gll.Desc{index, 1n+dot, k, j}, s), Gll.withStep(Core.Bsr{index, 1n+dot, k, kc, j}, Gll.withDesc(Gll.Desc{index, 1n+dot, k, j}, s)), h1,
        with_step_good(g, input, Core.Bsr{index, 1n+dot, k, kc, j}, Gll.withDesc(Gll.Desc{index, 1n+dot, k, j}, s), good_wf(g, input, s, Gll.withDesc(Gll.Desc{index, 1n+dot, k, j}, s), h1)))
    case False{}:
      good_refl(g, input, s, hw)

law resume_good:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for edge: Gll.Edge
  for +kc: Nat
  for +j: Nat
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +he: {Run.edgeBound(edge, g, input) == True{} : Bool}
  for +hj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool}
  {good(g, input, s, Gll.resume(g, edge, kc, j, s)) == True{} : Bool}

def resume_good(g, input, edge, kc, j, s, hw, he, hj):
  match edge:
    case Gll.Edge{+index, +dot, +k}:
      +a = {Nat.is_le(1n+index, List.length(&2, Core.Production, g)) : Bool}
      +b = {Nat.is_le(1n+dot, List.length(&2, Core.Sym, Core.rhsOf(g, index))) : Bool}
      +c = {Nat.is_le(k, List.length(&2, Nat, input)) : Bool}
      +r = Lemma.and_true_right_side(a, Bool.and(b, c), he)
      res_pick(Gll.needHolds(Gll.needAt(g, index, dot), kc, j), g, input, index, dot, k, kc, j, s, hw,
        Lemma.and_true_intro(a, Bool.and(b, Bool.and(c, Nat.is_le(j, List.length(&2, Nat, input)))), Lemma.and_true_left(a, Bool.and(b, c), he),
          Lemma.and_true_intro(b, Bool.and(c, Nat.is_le(j, List.length(&2, Nat, input))), Lemma.and_true_left(b, c, r),
            Lemma.and_true_intro(c, Nat.is_le(j, List.length(&2, Nat, input)), Lemma.and_true_right_side(b, c, r), hj))))

law resume_if_good:
  for hit: Bool
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +edge: Gll.Edge
  for +kc: Nat
  for +j: Nat
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +he: {Run.edgeBound(edge, g, input) == True{} : Bool}
  for +hj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool}
  {good(g, input, s, Gll.resumeIf(hit, g, edge, kc, j, s)) == True{} : Bool}

def resume_if_good(hit, g, input, edge, kc, j, s, hw, he, hj):
  match hit:
    case True{}:
      resume_good(g, input, edge, kc, j, s, hw, he, hj)
    case False{}:
      good_refl(g, input, s, hw)

law resume_all_good:
  for rets: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for key: Gll.CKey
  for +j: Nat
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +hr: {Run.retsBounded(rets, g, input) == True{} : Bool}
  for +hj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool}
  {good(g, input, s, Gll.resumeAll(rets, g, key, j, s)) == True{} : Bool}

def resume_all_good(rets, g, input, key, j, s, hw, hr, hj):
  match rets key:
    case Nil{} +key0:
      good_refl(g, input, s, hw)
    case Con{Gll.Ret{+k2, +e2}, +rest} Gll.CKey{+x, +kc}:
      +mid = {Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, k2), g, e2, kc, j, s) : Gll.GState}
      +h1 = resume_if_good(Gll.keyEq(Gll.CKey{x, kc}, k2), g, input, e2, kc, j, s, hw, Lemma.and_true_left(Run.edgeBound(e2, g, input), Run.retsBounded(rest, g, input), hr), hj)
      good_trans(g, input, s, mid, Gll.resumeAll(rest, g, Gll.CKey{x, kc}, j, mid), h1,
        resume_all_good(rest, g, input, Gll.CKey{x, kc}, j, mid, good_wf(g, input, s, mid, h1), Lemma.and_true_right_side(Run.edgeBound(e2, g, input), Run.retsBounded(rest, g, input), hr), hj))

law resume_pops_good:
  for pops: +List<Gll.Pop>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for key: Gll.CKey
  for +edge: Gll.Edge
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +hp: {Run.popsBounded(pops, input) == True{} : Bool}
  for +he: {Run.edgeBound(edge, g, input) == True{} : Bool}
  {good(g, input, s, Gll.resumePops(pops, g, key, edge, s)) == True{} : Bool}

def resume_pops_good(pops, g, input, key, edge, s, hw, hp, he):
  match pops key:
    case Nil{} +key0:
      good_refl(g, input, s, hw)
    case Con{Gll.Pop{+k2, +j}, +rest} Gll.CKey{+x, +kc}:
      +mid = {Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, k2), g, edge, kc, j, s) : Gll.GState}
      +h1 = resume_if_good(Gll.keyEq(Gll.CKey{x, kc}, k2), g, input, edge, kc, j, s, hw, he, Lemma.and_true_left(Nat.is_le(j, List.length(&2, Nat, input)), Run.popsBounded(rest, input), hp))
      good_trans(g, input, s, mid, Gll.resumePops(rest, g, Gll.CKey{x, kc}, edge, mid), h1,
        resume_pops_good(rest, g, input, Gll.CKey{x, kc}, edge, mid, good_wf(g, input, s, mid, h1), Lemma.and_true_right_side(Nat.is_le(j, List.length(&2, Nat, input)), Run.popsBounded(rest, input), hp), he))

# ---- Calling, leaving, and the open calls of a split ----

def call_pick_good(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +key: Gll.CKey, +edge: Gll.Edge, +seeds: +List<Gll.Desc>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +hw: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool},
  +he: {Run.edgeBound(edge, g, input) == True{} : Bool},
  +hs: {Run.descsBounded(seeds, g, input) == True{} : Bool})
  -> {good(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.callPick(known, g, key, edge, seeds, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match known:
    case False{}:
      +hw2 = wf_make(g, input, seen, todo, Gll.Ret{key, edge} <> rs, ps, wf_seen(g, input, seen, todo, rs, ps, hw), wf_todo(g, input, seen, todo, rs, ps, hw),
        Lemma.and_true_intro(Run.edgeBound(edge, g, input), Run.retsBounded(rs, g, input), he, wf_rets(g, input, seen, todo, rs, ps, hw)), wf_pops(g, input, seen, todo, rs, ps, hw))
      +mid = {Gll.GState{seen, todo, key <> cs, Gll.Ret{key, edge} <> rs, ps, ys} : Gll.GState}
      good_trans(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, mid, Gll.withDescs(seeds, mid),
        good_same(g, input, seen, todo, cs, key <> cs, rs, Gll.Ret{key, edge} <> rs, ps, ps, ys, ys, hw2),
        with_descs_good(seeds, g, input, mid, hw2, hs))
    case True{}:
      +hw2 = wf_make(g, input, seen, todo, Gll.Ret{key, edge} <> rs, ps, wf_seen(g, input, seen, todo, rs, ps, hw), wf_todo(g, input, seen, todo, rs, ps, hw),
        Lemma.and_true_intro(Run.edgeBound(edge, g, input), Run.retsBounded(rs, g, input), he, wf_rets(g, input, seen, todo, rs, ps, hw)), wf_pops(g, input, seen, todo, rs, ps, hw))
      +mid = {Gll.GState{seen, todo, cs, Gll.Ret{key, edge} <> rs, ps, ys} : Gll.GState}
      good_trans(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, mid, Gll.resumePops(ps, g, key, edge, mid),
        good_same(g, input, seen, todo, cs, cs, rs, Gll.Ret{key, edge} <> rs, ps, ps, ys, ys, hw2),
        resume_pops_good(ps, g, input, key, edge, mid, hw2, wf_pops(g, input, seen, todo, rs, ps, hw), he))

law call_good:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +x: Nat
  for +i: Nat
  for +edge: Gll.Edge
  for s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +he: {Run.edgeBound(edge, g, input) == True{} : Bool}
  for +hi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool}
  {good(g, input, s, Gll.call(pred, g, input, x, i, edge, s)) == True{} : Bool}

def call_good(pred, g, input, x, i, edge, s, hw, he, hi):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      call_pick_good(Gll.keyIn(Gll.CKey{x, i}, cs), g, input, Gll.CKey{x, i}, edge, Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), seen, todo, cs, rs, ps, ys, hw, he,
        R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, {==}, hi))

def leave_pick_good(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +key: Gll.CKey, +j: Nat,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +hw: {wfOf(g, input, seen, todo, rs, ps) == True{} : Bool},
  +hj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool})
  -> {good(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.leavePick(known, g, key, j, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match known:
    case True{}:
      good_refl(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, hw)
    case False{}:
      +mid = {Gll.GState{seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys} : Gll.GState}
      +hw2 = wf_make(g, input, seen, todo, rs, Gll.Pop{key, j} <> ps, wf_seen(g, input, seen, todo, rs, ps, hw), wf_todo(g, input, seen, todo, rs, ps, hw), wf_rets(g, input, seen, todo, rs, ps, hw),
        Lemma.and_true_intro(Nat.is_le(j, List.length(&2, Nat, input)), Run.popsBounded(ps, input), hj, wf_pops(g, input, seen, todo, rs, ps, hw)))
      good_trans(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, mid, Gll.resumeAll(rs, g, key, j, mid),
        good_same(g, input, seen, todo, cs, cs, rs, rs, ps, Gll.Pop{key, j} <> ps, ys, ys, hw2),
        resume_all_good(rs, g, input, key, j, mid, hw2, wf_rets(g, input, seen, todo, rs, ps, hw), hj))

law leave_good:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +key: Gll.CKey
  for +j: Nat
  for s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +hj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool}
  {good(g, input, s, Gll.leave(g, key, j, s)) == True{} : Bool}

def leave_good(g, input, key, j, s, hw, hj):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      leave_pick_good(Gll.popIn(key, j, ps), g, input, key, j, seen, todo, cs, rs, ps, ys, hw, hj)

# The caller edges of the open calls lie within bounds.
def opensOk(+g: +List<Core.Production>, +input: +List<Nat>, opens: +List<Lz.Open>) -> Bool:
  match opens:
    case Nil{}:
      True{}
    case Con{Lz.Open{x, start, +e}, rest}:
      Bool.and(Run.edgeBound(e, g, input), opensOk(g, input, rest))

law add_ret_good:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +key: Gll.CKey
  for +edge: Gll.Edge
  for s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +he: {Run.edgeBound(edge, g, input) == True{} : Bool}
  {good(g, input, s, Lz.addRet(key, edge, s)) == True{} : Bool}

def add_ret_good(g, input, key, edge, s, hw, he):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      good_same(g, input, seen, todo, cs, View.addKey(Gll.keyIn(key, cs), key, cs), rs, Gll.Ret{key, edge} <> rs, ps, ps, ys, ys,
        wf_make(g, input, seen, todo, Gll.Ret{key, edge} <> rs, ps, wf_seen(g, input, seen, todo, rs, ps, hw), wf_todo(g, input, seen, todo, rs, ps, hw),
          Lemma.and_true_intro(Run.edgeBound(edge, g, input), Run.retsBounded(rs, g, input), he, wf_rets(g, input, seen, todo, rs, ps, hw)), wf_pops(g, input, seen, todo, rs, ps, hw)))

law openup_good:
  for opens: +List<Lz.Open>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +ho: {opensOk(g, input, opens) == True{} : Bool}
  {good(g, input, s, Lz.openUp(opens, s)) == True{} : Bool}

def openup_good(opens, g, input, s, hw, ho):
  match opens:
    case Nil{}:
      good_refl(g, input, s, hw)
    case Con{Lz.Open{+x, +start, +e}, +rest}:
      +mid = {Lz.addRet(Gll.CKey{x, start}, e, s) : Gll.GState}
      +h1 = add_ret_good(g, input, Gll.CKey{x, start}, e, s, hw, Lemma.and_true_left(Run.edgeBound(e, g, input), opensOk(g, input, rest), ho))
      good_trans(g, input, s, mid, Lz.openUp(rest, mid), h1,
        openup_good(rest, g, input, mid, good_wf(g, input, s, mid, h1), Lemma.and_true_right_side(Run.edgeBound(e, g, input), opensOk(g, input, rest), ho)))

# ---- An inline run keeps the bounds and does not raise the measure ----

def goodL(+g: +List<Core.Production>, +input: +List<Nat>, r: Lz.Lazy, +s0: Gll.GState) -> Bool:
  match r:
    case Lz.Lazy{fr, ss, +t}:
      good(g, input, s0, t)
    case Lz.Cut{+t}:
      good(g, input, s0, t)

law goodl_trans:
  for r: Lz.Lazy
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s0: Gll.GState
  for +s1: Gll.GState
  for +h1: {good(g, input, s0, s1) == True{} : Bool}
  for +h2: {goodL(g, input, r, s1) == True{} : Bool}
  {goodL(g, input, r, s0) == True{} : Bool}

def goodl_trans(r, g, input, s0, s1, h1, h2):
  match r:
    case Lz.Lazy{+fr, +ss, +t}:
      good_trans(g, input, s0, s1, t, h1, h2)
    case Lz.Cut{+t}:
      good_trans(g, input, s0, s1, t, h1, h2)

def GoodL(fuel: Nat, next: Lz.Next, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +s0: Gll.GState) -> Type:
  {goodL(g, input, Lz.inline(fuel, next, opens, pf, fr, ss, pred, g, input, q, d, k, i, s), s0) == True{} : Bool}

def tok_g(b: Bool, +f2: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +hw: {wfB(g, input, s) == True{} : Bool},
  later: {b == True{} : Bool} -> GoodL(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, opens, pf, fr, ss, pred, g, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), s))
  -> GoodL(1n+f2, Lz.Token{b}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s):
  match b:
    case True{}:
      later({==})
    case False{}:
      good_refl(g, input, s, hw)

def ret_g(b: Bool, +f2: Nat, +kc: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +hw: {wfB(g, input, s) == True{} : Bool},
  later: {b == True{} : Bool} -> GoodL(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, opens, pf, fr, ss, pred, g, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s), s))
  -> GoodL(1n+f2, Lz.Return{b, kc}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s):
  match b:
    case True{}:
      later({==})
    case False{}:
      good_refl(g, input, s, hw)

# A call with one step of fuel left: in place or stamped it is cut at once; by GLL it is made.
def call_g1(m: Maybe<&2, Nat>, hh: Bool, +x: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +hw: {wfB(g, input, s) == True{} : Bool},
  +none: {good(g, input, s, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(opens, s))) == True{} : Bool})
  -> GoodL(1n, Lz.Call{x, m, hh}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s):
  match m hh:
    case Some{+p} True{}:
      good_refl(g, input, s, hw)
    case Some{+p} False{}:
      good_refl(g, input, s, hw)
    case None{} +h0:
      none

def call_g(m: Maybe<&2, Nat>, hh: Bool, +f3: Nat, +x: Nat, +opens: +List<Lz.Open>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  enter: @+p: Nat -> {m == Some{p} : Maybe<&2, Nat>} -> GoodL(1n+f3, Lz.Item{Gll.nthSym(Core.rhsOf(g, p), 0n)}, Lz.Open{x, i, Gll.Edge{q, d, k}} <> opens, pf, Nat.max(fr, 1n+i), ss, pred, g, input, p, 0n, i, i, s, s),
  hit: GoodL(1n+f3, Lz.Return{Gll.needHolds(Gll.needAt(g, q, d), i, i), i}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s),
  +none: {good(g, input, s, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(opens, s))) == True{} : Bool})
  -> GoodL(1n+1n+f3, Lz.Call{x, m, hh}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s):
  match m hh:
    case Some{+p} True{}:
      hit
    case Some{+p} False{}:
      enter(p, {==})
    case None{} +h0:
      none

# AN INLINE RUN IS GOOD: it keeps every descriptor, edge and pop within bounds and adds no
# descriptor that is not one fewer unseen.
law inline_good:
  for fuel: Nat
  for item: Maybe<&2, Core.Sym>
  for opens: +List<Lz.Open>
  for +pf: Nat
  for +fr: Nat
  for +ss: +List<Lz.Stamp>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == item : Maybe<&2, Core.Sym>}
  for +hw: {wfB(g, input, s) == True{} : Bool}
  for +ho: {opensOk(g, input, opens) == True{} : Bool}
  for +hq: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool}
  for +hk: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool}
  for +hi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool}
  GoodL(fuel, Lz.Item{item}, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, s)

def inline_good(fuel, item, opens, pf, fr, ss, pred, g, input, q, d, k, i, s, e, hw, ho, hq, hk, hi):
  match fuel item opens:
    case 0n +it +os:
      good_refl(g, input, s, hw)
    case 1n+0n Some{Core.Terminal{+t}} +os:
      good_refl(g, input, s, hw)
    case 1n+(1n+(+f2)) Some{Core.Terminal{+t}} +os:
      +y = {Core.Bsr{q, 1n+d, k, i, 1n+i} : Core.Bsr}
      tok_g(Core.tokIs(Core.tokAt(input, i), t), f2, os, pf, fr, ss, pred, g, input, q, d, k, i, s, hw,
        +eb => goodl_trans(Lz.inline(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, pred, g, input, q, 1n+d, k, 1n+i, Gll.withStep(y, s)), g, input, s, Gll.withStep(y, s),
          with_step_good(g, input, y, s, hw),
          inline_good(f2, Gll.nthSym(Core.rhsOf(g, q), 1n+d), os, pf, fr, ss, pred, g, input, q, 1n+d, k, 1n+i, Gll.withStep(y, s), {==},
            good_wf(g, input, s, Gll.withStep(y, s), with_step_good(g, input, y, s, hw)), ho, hq, hk, R.tok_lt(input, i, t, eb))))
    case 1n+0n Some{Core.Nonterminal{+x, +need}} +os:
      good_refl(g, input, s, hw)
    case 1n+(1n+0n) Some{Core.Nonterminal{+x, +need}} +os:
      +lq = {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) : Bool}
      +ld = {Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))) : Bool}
      +lk = {Nat.is_le(k, List.length(&2, Nat, input)) : Bool}
      +he = Lemma.and_true_intro(lq, Bool.and(ld, lk), hq, Lemma.and_true_intro(ld, lk, R.nth_lt(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, e), hk))
      +h1 = openup_good(os, g, input, s, hw, ho)
      call_g1(Lz.only(pf, pred, g, input, x, i, os, s), Lz.stamped(x, i, ss), x, os, pf, fr, ss, pred, g, input, q, d, k, i, s, hw,
        good_trans(g, input, s, Lz.openUp(os, s), Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(os, s)), h1,
          call_good(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(os, s), good_wf(g, input, s, Lz.openUp(os, s), h1), he, hi)))
    case 1n+(1n+(1n+(+f3))) Some{Core.Nonterminal{+x, +need}} +os:
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      +blk = {Bool.or(Bool.not(Nat.is_le(pf, i)), Bool.or(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Lz.openAt(x, i, os))) : Bool}
      +lq = {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) : Bool}
      +ld = {Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))) : Bool}
      +lk = {Nat.is_le(k, List.length(&2, Nat, input)) : Bool}
      +he = Lemma.and_true_intro(lq, Bool.and(ld, lk), hq, Lemma.and_true_intro(ld, lk, R.nth_lt(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, e), hk))
      +y2 = {Core.Bsr{q, 1n+d, k, i, i} : Core.Bsr}
      +h1 = openup_good(os, g, input, s, hw, ho)
      call_g(Lz.only(pf, pred, g, input, x, i, os, s), Lz.stamped(x, i, ss), f3, x, os, pf, fr, ss, pred, g, input, q, d, k, i, s,
        +p => +em => inline_good(1n+f3, Gll.nthSym(Core.rhsOf(g, p), 0n), Lz.Open{x, i, Gll.Edge{q, d, k}} <> os, pf, Nat.max(fr, 1n+i), ss, pred, g, input, p, 0n, i, i, s, {==}, hw,
          Lemma.and_true_intro(Run.edgeBound(Gll.Edge{q, d, k}, g, input), opensOk(g, input, os), he, ho),
          one_bound(ds, p, g, input, onlyif_one(blk, ds, p, em), R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, {==}, hi)), hi, hi),
        ret_g(Gll.needHolds(Gll.needAt(g, q, d), i, i), f3, i, os, pf, fr, ss, pred, g, input, q, d, k, i, s, hw,
          +eok => goodl_trans(Lz.inline(f3, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, pred, g, input, q, 1n+d, k, i, Gll.withStep(y2, s)), g, input, s, Gll.withStep(y2, s),
            with_step_good(g, input, y2, s, hw),
            inline_good(f3, Gll.nthSym(Core.rhsOf(g, q), 1n+d), os, pf, fr, ss, pred, g, input, q, 1n+d, k, i, Gll.withStep(y2, s), {==},
              good_wf(g, input, s, Gll.withStep(y2, s), with_step_good(g, input, y2, s, hw)), ho, hq, hk, hi))),
        good_trans(g, input, s, Lz.openUp(os, s), Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(os, s)), h1,
          call_good(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(os, s), good_wf(g, input, s, Lz.openUp(os, s), h1), he, hi)))
    case 1n+(+f) None{} Nil{}:
      +s1 = {Gll.emptyIf(d, q, k, i, s) : Gll.GState}
      +h1 = empty_good(d, g, input, q, k, i, s, hw)
      good_trans(g, input, s, s1, Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, s1), h1, leave_good(g, input, Gll.CKey{Gll.lhsOf(g, q), k}, i, s1, good_wf(g, input, s, s1, h1), hi))
    case 1n+0n None{} Con{Lz.Open{+x, +start, Gll.Edge{+cq, +cd, +ck}}, +rest}:
      empty_good(d, g, input, q, k, i, s, hw)
    case 1n+(1n+(+f2)) None{} Con{Lz.Open{+x, +start, Gll.Edge{+cq, +cd, +ck}}, +rest}:
      +ok = {Gll.needHolds(Gll.needAt(g, cq, cd), start, i) : Bool}
      +sts = {Lz.stampIf(Bool.and(ok, Nat.is_eq(start, i)), x, start, ss) : +List<Lz.Stamp>}
      +s1 = {Gll.emptyIf(d, q, k, i, s) : Gll.GState}
      +h1 = empty_good(d, g, input, q, k, i, s, hw)
      +w1 = good_wf(g, input, s, s1, h1)
      +y3 = {Core.Bsr{cq, 1n+cd, ck, start, i} : Core.Bsr}
      +lq = {Nat.is_le(1n+cq, List.length(&2, Core.Production, g)) : Bool}
      +ld = {Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))) : Bool}
      +lk = {Nat.is_le(ck, List.length(&2, Nat, input)) : Bool}
      +heo = Lemma.and_true_left(Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input), opensOk(g, input, rest), ho)
      +hr = Lemma.and_true_right_side(Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input), opensOk(g, input, rest), ho)
      goodl_trans(Lz.inline(1n+f2, Lz.Return{ok, start}, rest, pf, fr, sts, pred, g, input, cq, cd, ck, i, s1), g, input, s, s1, h1,
        ret_g(ok, f2, start, rest, pf, fr, sts, pred, g, input, cq, cd, ck, i, s1, w1,
          +eok => goodl_trans(Lz.inline(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, cq), 1n+cd)}, rest, pf, fr, sts, pred, g, input, cq, 1n+cd, ck, i, Gll.withStep(y3, s1)), g, input, s1, Gll.withStep(y3, s1),
            with_step_good(g, input, y3, s1, w1),
            inline_good(f2, Gll.nthSym(Core.rhsOf(g, cq), 1n+cd), rest, pf, fr, sts, pred, g, input, cq, 1n+cd, ck, i, Gll.withStep(y3, s1), {==},
              good_wf(g, input, s1, Gll.withStep(y3, s1), with_step_good(g, input, y3, s1, w1)), hr,
              Lemma.and_true_left(lq, Bool.and(ld, lk), heo), Lemma.and_true_right_side(ld, lk, Lemma.and_true_right_side(lq, Bool.and(ld, lk), heo)), hi))))

# ======== THE LOOP ENDS ========

# A run state with fuel to spare: within bounds, and its measure below the fuel.
def okL(+g: +List<Core.Production>, +input: +List<Nat>, r: Lz.Lazy, +m: Nat) -> Bool:
  match r:
    case Lz.Lazy{fr, ss, +s}:
      Bool.and(wfB(g, input, s), Nat.is_le(1n+Run.meas(g, input, s), m))
    case Lz.Cut{s}:
      False{}

law okl_of:
  for r: Lz.Lazy
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s0: Gll.GState
  for +m: Nat
  for +hg: {goodL(g, input, r, s0) == True{} : Bool}
  for +hc: {isCut(r) == False{} : Bool}
  for +hm: {Nat.is_le(1n+Run.meas(g, input, s0), m) == True{} : Bool}
  {okL(g, input, r, m) == True{} : Bool}

def okl_of(r, g, input, s0, m, hg, hc, hm):
  match r:
    case Lz.Lazy{+fr, +ss, +t}:
      Lemma.and_true_intro(wfB(g, input, t), Nat.is_le(1n+Run.meas(g, input, t), m), good_wf(g, input, s0, t, hg),
        Lemma.le_trans(1n+Run.meas(g, input, t), 1n+Run.meas(g, input, s0), m,
          Lemma.and_true_right_side(wfB(g, input, t), Nat.is_le(Run.meas(g, input, t), Run.meas(g, input, s0)), hg), hm))
    case Lz.Cut{+t}:
      Empty.absurd({okL(g, input, Lz.Cut{t}, m) == True{} : Bool}, Lemma.true_is_not_false(hc))

# THE LOOP ENDS: with fuel above the measure and the depth bound for every inline run.
law run_done:
  for fuel: Nat
  for +depth: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for r: Lz.Lazy
  for +hd: {Nat.is_le(Bg.depthBound(g, input), depth) == True{} : Bool}
  for +h: {okL(g, input, r, fuel) == True{} : Bool}
  {Bg.isDone(Lz.run(fuel, depth, pred, g, input, r)) == True{} : Bool}

def run_done(fuel, depth, pred, g, input, r, hd, h):
  match fuel r:
    case 0n Lz.Lazy{+fr, +ss, +s}:
      Empty.absurd({Bg.isDone(Lz.run(0n, depth, pred, g, input, Lz.Lazy{fr, ss, s})) == True{} : Bool},
        Lemma.false_is_not_true(Lemma.and_true_right_side(wfB(g, input, s), Nat.is_le(1n+Run.meas(g, input, s), 0n), h)))
    case +f0 Lz.Cut{+s}:
      Empty.absurd({Bg.isDone(Lz.run(f0, depth, pred, g, input, Lz.Cut{s})) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+(+f) Lz.Lazy{+fr, +ss, Gll.GState{+seen, Nil{}, +cs, +rs, +ps, +ys}}:
      {==}
    case 1n+(+f) Lz.Lazy{+fr, +ss, Gll.GState{+seen, Con{Gll.Desc{+q, +d, +k, +i}, +rest}, +cs, +rs, +ps, +ys}}:
      +s0 = {Gll.GState{seen, rest, cs, rs, ps, ys} : Gll.GState}
      +dd = {Gll.Desc{q, d, k, i} : Gll.Desc}
      +hw = Lemma.and_true_left(wfOf(g, input, seen, dd <> rest, rs, ps), Nat.is_le(1n+Run.meas(g, input, Gll.GState{seen, dd <> rest, cs, rs, ps, ys}), 1n+f), h)
      +hm = Lemma.and_true_right_side(wfOf(g, input, seen, dd <> rest, rs, ps), Nat.is_le(1n+Run.meas(g, input, Gll.GState{seen, dd <> rest, cs, rs, ps, ys}), 1n+f), h)
      +bt = wf_todo(g, input, seen, dd <> rest, rs, ps, hw)
      +bd = Lemma.and_true_left(Run.descBound(dd, g, input), Run.descsBounded(rest, g, input), bt)
      +a = {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) : Bool}
      +b = {Nat.is_le(d, List.length(&2, Core.Sym, Core.rhsOf(g, q))) : Bool}
      +c = {Nat.is_le(k, List.length(&2, Nat, input)) : Bool}
      +e = {Nat.is_le(i, List.length(&2, Nat, input)) : Bool}
      +r1 = Lemma.and_true_right_side(a, Bool.and(b, Bool.and(c, e)), bd)
      +r2 = Lemma.and_true_right_side(b, Bool.and(c, e), r1)
      +hq = Lemma.and_true_left(a, Bool.and(b, Bool.and(c, e)), bd)
      +hk = Lemma.and_true_left(c, e, r2)
      +hi = Lemma.and_true_right_side(c, e, r2)
      +w0 = wf_make(g, input, seen, rest, rs, ps, wf_seen(g, input, seen, dd <> rest, rs, ps, hw), Lemma.and_true_right_side(Run.descBound(dd, g, input), Run.descsBounded(rest, g, input), bt),
        wf_rets(g, input, seen, dd <> rest, rs, ps, hw), wf_pops(g, input, seen, dd <> rest, rs, ps, hw))
      +cn = {Run.countNot(Run.univ(g, input), seen) : Nat}
      +hm2 = {(%Lemma.add_succ_right(cn, List.length(&2, Gll.Desc, rest)) : {Nat.is_le(_, f) == True{} : Bool}
        hm) : {Nat.is_le(1n+Nat.add(cn, List.length(&2, Gll.Desc, rest)), f) == True{} : Bool}}
      +r = {Lz.inline(depth, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), d)}, [], fr, fr, ss, pred, g, input, q, d, k, i, s0) : Lz.Lazy}
      run_done(f, depth, pred, g, input, r, hd,
        okl_of(r, g, input, s0, f,
          inline_good(depth, Gll.nthSym(Core.rhsOf(g, q), d), [], fr, fr, ss, pred, g, input, q, d, k, i, s0, {==}, w0, {==}, hq, hk, hi),
          run_inline_ends(depth, fr, ss, pred, g, input, q, d, k, i, s0, hd, hi), hm2))

# ======== THE LAZY PARSER FINISHES ========

# LAZY CNP ALWAYS FINISHES within fuel 1 + |univ| for the loop and the depth bound for each inline
# run: never cut, never out of fuel. Its work is at most |univ| descriptors (O(|G| n²)), each run
# in place at most `depthBound` steps (O(|G| R n)).
law lazy_finishes:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hu: {Nat.is_le(1n+List.length(&2, Gll.Desc, Run.univ(g, input)), fuel) == True{} : Bool}
  for +hd: {Nat.is_le(Bg.depthBound(g, input), fuel) == True{} : Bool}
  {Bg.isDone(Lz.parseWith(fuel, pred, g, start, input)) == True{} : Bool}

def lazy_finishes(fuel, pred, g, start, input, hu, hd):
  +empty = {Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []} : Gll.GState}
  +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n) : +List<Gll.Desc>}
  +s1 = {Gll.withDescs(seeds, empty) : Gll.GState}
  +h1 = with_descs_good(seeds, g, input, empty, {==}, R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, 0n), start, 0n, {==}, Lemma.zero_le(List.length(&2, Nat, input))))
  +m1 = Lemma.and_true_right_side(wfB(g, input, s1), Nat.is_le(Run.meas(g, input, s1), Run.meas(g, input, empty)), h1)
  +m2 = Lemma.le_trans(Run.meas(g, input, s1), Run.meas(g, input, empty), List.length(&2, Gll.Desc, Run.univ(g, input)), m1, C.count_start(Run.univ(g, input)))
  run_done(fuel, fuel, pred, g, input, Lz.Lazy{0n, [], s1}, hd,
    Lemma.and_true_intro(wfB(g, input, s1), Nat.is_le(1n+Run.meas(g, input, s1), fuel), good_wf(g, input, empty, s1, h1),
      Lemma.le_trans(1n+Run.meas(g, input, s1), 1n+List.length(&2, Gll.Desc, Run.univ(g, input)), fuel, m2, hu)))
