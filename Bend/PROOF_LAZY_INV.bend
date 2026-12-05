import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./LAZY.bend as Lz
import ./LAZY_LOG.bend as Lg
import ./RUN.bend as Run
import ./PROOF_RUN.bend as R
import ./PROOF_GLL.bend as G
import ./PROOF_COUNT.bend as C
import ./PROOF_LAZY_WALK.bend as PW
import ./PROOF_LAZY_RUN.bend as LR
import ./PROOF_LAZY_STATE.bend as St
import ./PROOF_BUDGET.bend as B
import ./VIEW.bend as View

# THE INLINE RUN KEEPS THE LOG'S INVARIANT (LazyCNP.md, section 8, item 4, stage 3). At every
# item the run visits, the rules of all earlier visits hold against the log with this visit
# added; and every call open on the current stack (OccT) started with its one production, has
# not ended, read only at positions from its start to here, called nothing by GLL, and has no
# cluster. Ghost ids are fresh: a stack names one run in place.

# ======== GHOST IDS ========

def stackLt(os: +List<Lg.OpenI>, +n: Nat) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lg.OpenI{x, st, e, +id}, rest}:
      Bool.and(Nat.is_le(1n+id, n), stackLt(rest, n))

def idsLt(lg: +List<Lg.Ev>, +n: Nat) -> Bool:
  match lg:
    case Nil{}:
      True{}
    case Con{Lg.V{q, d, k, i, +os}, rest}:
      Bool.and(stackLt(os, n), idsLt(rest, n))
    case Con{Lg.S{x, at, +os}, rest}:
      Bool.and(stackLt(os, n), idsLt(rest, n))

def and_false_l(a: Bool, +b: Bool, +ha: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.and(True{}, b) == False{} : Bool}, Lemma.true_is_not_false(ha))

def or_ff(a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case False{}:
      hb
    case True{}:
      Empty.absurd({Bool.or(True{}, b) == False{} : Bool}, Lemma.true_is_not_false(ha))

def implies_f(a: Bool, +b: Bool, +ha: {a == False{} : Bool}) -> {Lg.implies(a, b) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Lg.implies(True{}, b) == True{} : Bool}, Lemma.true_is_not_false(ha))

def implies_t(+a: Bool, b: Bool, +hb: {b == True{} : Bool}) -> {Lg.implies(a, b) == True{} : Bool}:
  match b:
    case True{}:
      Lemma.or_true_right_intro(Bool.not(a), True{}, {==})
    case False{}:
      Empty.absurd({Lg.implies(a, False{}) == True{} : Bool}, Lemma.false_is_not_true(hb))

def not_of_false(b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, Lemma.true_is_not_false(h))

law lt_neq:
  for a: Nat
  for b: Nat
  for +h: {Nat.is_le(1n+a, b) == True{} : Bool}
  {Nat.is_eq(b, a) == False{} : Bool}

def lt_neq(a, b, h):
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, Lemma.false_is_not_true(h))
    case 0n 1n+(+b2):
      {==}
    case 1n+(+a2) 0n:
      {==}
    case 1n+(+a2) 1n+(+b2):
      lt_neq(a2, b2, h)

law le_antisym:
  for a: Nat
  for b: Nat
  for +h1: {Nat.is_le(a, b) == True{} : Bool}
  for +h2: {Nat.is_le(b, a) == True{} : Bool}
  {Nat.is_eq(a, b) == True{} : Bool}

def le_antisym(a, b, h1, h2):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+b2):
      Empty.absurd({Nat.is_eq(0n, 1n+b2) == True{} : Bool}, Lemma.false_is_not_true(h2))
    case 1n+(+a2) 0n:
      Empty.absurd({Nat.is_eq(1n+a2, 0n) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case 1n+(+a2) 1n+(+b2):
      le_antisym(a2, b2, h1, h2)

# Two stacks whose tops have different ids differ.
def opens_neq_id(+x: Nat, +st: Nat, +e: Gll.Edge, +id: Nat, +r: +List<Lg.OpenI>, +x2: Nat, +st2: Nat, +e2: Gll.Edge, +id2: Nat, +r2: +List<Lg.OpenI>,
  +h: {Nat.is_eq(id, id2) == False{} : Bool}) -> {Lg.opensEq(Lg.OpenI{x, st, e, id} <> r, Lg.OpenI{x2, st2, e2, id2} <> r2) == False{} : Bool}:
  LR.and_false_r(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(st, st2), Bool.and(Check.edgeEq(e, e2), Bool.and(Nat.is_eq(id, id2), Lg.opensEq(r, r2)))),
    LR.and_false_r(Nat.is_eq(st, st2), Bool.and(Check.edgeEq(e, e2), Bool.and(Nat.is_eq(id, id2), Lg.opensEq(r, r2))),
      LR.and_false_r(Check.edgeEq(e, e2), Bool.and(Nat.is_eq(id, id2), Lg.opensEq(r, r2)),
        and_false_l(Nat.is_eq(id, id2), Lg.opensEq(r, r2), h))))

# A stack topped by a fresh id is none of the stacks with older ids.
law fresh_neq:
  for os2: +List<Lg.OpenI>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +r: +List<Lg.OpenI>
  for +h: {stackLt(os2, n) == True{} : Bool}
  {Lg.opensEq(Lg.OpenI{x, st, e, n} <> r, os2) == False{} : Bool}

def fresh_neq(os2, x, st, e, n, r, h):
  match os2:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x2, +st2, +e2, +id2}, +r2}:
      opens_neq_id(x, st, e, n, r, x2, st2, e2, id2, r2, lt_neq(id2, n, Lemma.and_true_left(Nat.is_le(1n+id2, n), stackLt(r2, n), h)))

law fresh_tail:
  for os2: +List<Lg.OpenI>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +r: +List<Lg.OpenI>
  for +h: {stackLt(os2, n) == True{} : Bool}
  {Lg.isTail(Lg.OpenI{x, st, e, n} <> r, os2) == False{} : Bool}

def fresh_tail(os2, x, st, e, n, r, h):
  match os2:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x2, +st2, +e2, +id2}, +r2}:
      or_ff(Lg.opensEq(Lg.OpenI{x, st, e, n} <> r, Lg.OpenI{x2, st2, e2, id2} <> r2), Lg.isTail(Lg.OpenI{x, st, e, n} <> r, r2),
        fresh_neq(Lg.OpenI{x2, st2, e2, id2} <> r2, x, st, e, n, r, h),
        fresh_tail(r2, x, st, e, n, r, Lemma.and_true_right_side(Nat.is_le(1n+id2, n), stackLt(r2, n), h)))

law stack_lt_up:
  for os: +List<Lg.OpenI>
  for +n: Nat
  for +m: Nat
  for +hm: {Nat.is_le(n, m) == True{} : Bool}
  for +h: {stackLt(os, n) == True{} : Bool}
  {stackLt(os, m) == True{} : Bool}

def stack_lt_up(os, n, m, hm, h):
  match os:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x, +st, +e, +id}, +rest}:
      Lemma.and_true_intro(Nat.is_le(1n+id, m), stackLt(rest, m),
        Lemma.le_trans(1n+id, n, m, Lemma.and_true_left(Nat.is_le(1n+id, n), stackLt(rest, n), h), hm),
        stack_lt_up(rest, n, m, hm, Lemma.and_true_right_side(Nat.is_le(1n+id, n), stackLt(rest, n), h)))

law ids_lt_up:
  for lg: +List<Lg.Ev>
  for +n: Nat
  for +m: Nat
  for +hm: {Nat.is_le(n, m) == True{} : Bool}
  for +h: {idsLt(lg, n) == True{} : Bool}
  {idsLt(lg, m) == True{} : Bool}

def ids_lt_up(lg, n, m, hm, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      Lemma.and_true_intro(stackLt(os, m), idsLt(rest, m), stack_lt_up(os, n, m, hm, Lemma.and_true_left(stackLt(os, n), idsLt(rest, n), h)),
        ids_lt_up(rest, n, m, hm, Lemma.and_true_right_side(stackLt(os, n), idsLt(rest, n), h)))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      Lemma.and_true_intro(stackLt(os, m), idsLt(rest, m), stack_lt_up(os, n, m, hm, Lemma.and_true_left(stackLt(os, n), idsLt(rest, n), h)),
        ids_lt_up(rest, n, m, hm, Lemma.and_true_right_side(stackLt(os, n), idsLt(rest, n), h)))

# ---- A fresh call has no visit, no end, no read and no call in the log yet ----

law fresh_ends:
  for lg: +List<Lg.Ev>
  for +p: Nat
  for +g: +List<Core.Production>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +r: +List<Lg.OpenI>
  for +h: {idsLt(lg, n) == True{} : Bool}
  {Lg.endsUnder(p, g, st, Lg.OpenI{x, st, e, n} <> r, lg) == False{} : Bool}

def fresh_ends(lg, p, g, x, st, e, n, r, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +o = {Lg.OpenI{x, st, e, n} <> r : +List<Lg.OpenI>}
      or_ff(Bool.and(Nat.is_eq(p, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d2)), Bool.and(Nat.is_eq(st, k2), Lg.opensEq(o, os2)))), Lg.endsUnder(p, g, st, o, rest),
        LR.and_false_r(Nat.is_eq(p, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d2)), Bool.and(Nat.is_eq(st, k2), Lg.opensEq(o, os2))),
          LR.and_false_r(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d2)), Bool.and(Nat.is_eq(st, k2), Lg.opensEq(o, os2)),
            LR.and_false_r(Nat.is_eq(st, k2), Lg.opensEq(o, os2), fresh_neq(os2, x, st, e, n, r, Lemma.and_true_left(stackLt(os2, n), idsLt(rest, n), h))))),
        fresh_ends(rest, p, g, x, st, e, n, r, Lemma.and_true_right_side(stackLt(os2, n), idsLt(rest, n), h)))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      fresh_ends(rest, p, g, x, st, e, n, r, Lemma.and_true_right_side(stackLt(c, n), idsLt(rest, n), h))

def allIn(evs: +List<Lg.Ev>, +os: +List<Lg.OpenI>, +lo: Nat, +hi: Nat) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{Lg.V{q2, d2, k2, +i2, +os2}, rest}:
      Bool.and(Lg.implies(Lg.isTail(os, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi))), allIn(rest, os, lo, hi))
    case Con{Lg.S{a, b, c}, rest}:
      allIn(rest, os, lo, hi)

law fresh_allin:
  for lg: +List<Lg.Ev>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +r: +List<Lg.OpenI>
  for +lo: Nat
  for +hi: Nat
  for +h: {idsLt(lg, n) == True{} : Bool}
  {allIn(lg, Lg.OpenI{x, st, e, n} <> r, lo, hi) == True{} : Bool}

def fresh_allin(lg, x, st, e, n, r, lo, hi, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +o = {Lg.OpenI{x, st, e, n} <> r : +List<Lg.OpenI>}
      Lemma.and_true_intro(Lg.implies(Lg.isTail(o, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi))), allIn(rest, o, lo, hi),
        implies_f(Lg.isTail(o, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi)), fresh_tail(os2, x, st, e, n, r, Lemma.and_true_left(stackLt(os2, n), idsLt(rest, n), h))),
        fresh_allin(rest, x, st, e, n, r, lo, hi, Lemma.and_true_right_side(stackLt(os2, n), idsLt(rest, n), h)))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      fresh_allin(rest, x, st, e, n, r, lo, hi, Lemma.and_true_right_side(stackLt(c, n), idsLt(rest, n), h))

law fresh_pin:
  for lg: +List<Lg.Ev>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +r: +List<Lg.OpenI>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lgF: +List<Lg.Ev>
  for +h: {idsLt(lg, n) == True{} : Bool}
  {Lg.pinAll(lg, Lg.OpenI{x, st, e, n} <> r, pred, g, input, s, lgF) == True{} : Bool}

def fresh_pin(lg, x, st, e, n, r, pred, g, input, s, lgF, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +o = {Lg.OpenI{x, st, e, n} <> r : +List<Lg.OpenI>}
      Lemma.and_true_intro(Lg.implies(Lg.isTail(o, os2), Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q2), d2), pred, g, input, q2, d2, k2, i2, os2, s, lgF)), Lg.pinAll(rest, o, pred, g, input, s, lgF),
        implies_f(Lg.isTail(o, os2), Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q2), d2), pred, g, input, q2, d2, k2, i2, os2, s, lgF), fresh_tail(os2, x, st, e, n, r, Lemma.and_true_left(stackLt(os2, n), idsLt(rest, n), h))),
        fresh_pin(rest, x, st, e, n, r, pred, g, input, s, lgF, Lemma.and_true_right_side(stackLt(os2, n), idsLt(rest, n), h)))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      fresh_pin(rest, x, st, e, n, r, pred, g, input, s, lgF, Lemma.and_true_right_side(stackLt(c, n), idsLt(rest, n), h))

law lt_neq2:
  for a: Nat
  for b: Nat
  for +h: {Nat.is_le(1n+a, b) == True{} : Bool}
  {Nat.is_eq(a, b) == False{} : Bool}

def lt_neq2(a, b, h):
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, Lemma.false_is_not_true(h))
    case 0n 1n+(+b2):
      {==}
    case 1n+(+a2) 0n:
      {==}
    case 1n+(+a2) 1n+(+b2):
      lt_neq2(a2, b2, h)

law allin_up:
  for evs: +List<Lg.Ev>
  for +os: +List<Lg.OpenI>
  for +lo: Nat
  for +hi: Nat
  for +hi2: Nat
  for +hh: {Nat.is_le(hi, hi2) == True{} : Bool}
  for +h: {allIn(evs, os, lo, hi) == True{} : Bool}
  {allIn(evs, os, lo, hi2) == True{} : Bool}

def allin_up(evs, os, lo, hi, hi2, hh, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      LR.and_mono(Lg.implies(Lg.isTail(os, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi))), allIn(rest, os, lo, hi),
        Lg.implies(Lg.isTail(os, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi2))), allIn(rest, os, lo, hi2), h,
        a => LR.implies_mono(Lg.isTail(os, os2), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi)), Bool.and(Nat.is_le(lo, i2), Nat.is_le(i2, hi2)), a,
          b => LR.and_mono(Nat.is_le(lo, i2), Nat.is_le(i2, hi), Nat.is_le(lo, i2), Nat.is_le(i2, hi2), b, z => z, w => Lemma.le_trans(i2, hi, hi2, w, hh))),
        r => allin_up(rest, os, lo, hi, hi2, hh, r))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      allin_up(rest, os, lo, hi, hi2, hh, h)

# ======== THE CALLS OPEN ON THE STACK ========

def occStart(m: Maybe<&2, Nat>, +g: +List<Core.Production>, +st: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>) -> Bool:
  match m:
    case Some{+p}:
      Bool.and(Lg.vIn(p, 0n, st, st, os, lgF), Bool.not(Lg.endsUnder(p, g, st, os, lg)))
    case None{}:
      False{}

# For a stack whose top node is (q, k), at position i: lg holds the visits so far, lgF the same
# with the visit in progress.
def OccT(os: +List<Lg.OpenI>, +q: Nat, +k: Nat, +i: Nat, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>) -> Type:
  match os:
    case Nil{}:
      {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, Check.clustersOf(s)) == True{} : Bool}
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      {x == Gll.lhsOf(g, q) : Nat} & {st == k : Nat} &
      {Gll.keyIn(Gll.CKey{x, st}, Check.clustersOf(s)) == False{} : Bool} &
      {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, lgF) == True{} : Bool} &
      {Nat.is_le(st, i) == True{} : Bool} &
      {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool} &
      {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, lgF) == True{} : Bool} &
      {Nat.is_le(1n+id, nid) == True{} : Bool} &
      {stackLt(r, id) == True{} : Bool} &
      {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool} &
      OccT(r, cq, ck, i, nid, pred, g, input, s, lg, lgF)

def key_f_to(+key: Gll.CKey, +a: +List<Gll.CKey>, +b: +List<Gll.CKey>, +e: {a == b : +List<Gll.CKey>},
  +h: {Gll.keyIn(key, b) == False{} : Bool}) -> {Gll.keyIn(key, a) == False{} : Bool}:
  %Equal.sym(+List<Gll.CKey>, a, b, e) : {Gll.keyIn(key, _) == False{} : Bool}
  h

# Later position, later id counter, grown state with the same clusters.
law occ_misc:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +i2: Nat
  for +nid: Nat
  for +nid2: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +s2: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +hi: {Nat.is_le(i, i2) == True{} : Bool}
  for +hn: {Nat.is_le(nid, nid2) == True{} : Bool}
  for +gr: {Run.grows(s, s2) == True{} : Bool}
  for +ec: {Check.clustersOf(s2) == Check.clustersOf(s) : +List<Gll.CKey>}
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  OccT(os, q, k, i2, nid2, pred, g, input, s2, lg, lgF)

def occ_misc(os, q, k, i, i2, nid, nid2, pred, g, input, s, s2, lg, lgF, hi, hn, gr, ec, o):
  match os:
    case Nil{}:
      R.key_grow(s, s2, Gll.CKey{Gll.lhsOf(g, q), k}, gr, o)
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          (a1, (a2, (key_f_to(Gll.CKey{x, st}, Check.clustersOf(s2), Check.clustersOf(s), ec, a3), (a4, (Lemma.le_trans(st, i, i2, a5, hi),
            (allin_up(lg, ot, st, i, i2, hi, a6), (LR.pinall_grow(lg, ot, pred, g, input, s, s2, lgF, gr, a7),
              (Lemma.le_trans(1n+id, nid, nid2, a8, hn), (a9, (a10, occ_misc(r, cq, ck, i, i2, nid, nid2, pred, g, input, s, s2, lg, lgF, hi, hn, gr, ec, a11)))))))))))

# One more event at the front of the log with the visit in progress.
law occ_F:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +e: Lg.Ev
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  OccT(os, q, k, i, nid, pred, g, input, s, lg, e <> lgF)

def start_F(m: Maybe<&2, Nat>, +g: +List<Core.Production>, +st: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>, +e: Lg.Ev,
  +h: {occStart(m, g, st, os, lg, lgF) == True{} : Bool}) -> {occStart(m, g, st, os, lg, e <> lgF) == True{} : Bool}:
  match m:
    case Some{+p}:
      LR.and_mono(Lg.vIn(p, 0n, st, st, os, lgF), Bool.not(Lg.endsUnder(p, g, st, os, lg)), Lg.vIn(p, 0n, st, st, os, e <> lgF), Bool.not(Lg.endsUnder(p, g, st, os, lg)), h,
        v => LR.vIn_cons(e, p, 0n, st, st, os, lgF, v), z => z)
    case None{}:
      h

def occ_F(os, q, k, i, nid, pred, g, input, s, lg, lgF, e, o):
  match os:
    case Nil{}:
      o
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          (a1, (a2, (a3, (start_F(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, ot, lg, lgF, e, a4), (a5,
            (a6, (LR.pinall_ref(lg, ot, e, pred, g, input, s, lgF, a7), (a8, (a9, (a10, occ_F(r, cq, ck, i, nid, pred, g, input, s, lg, lgF, e, a11)))))))))))

# A stamp event in the visits so far changes nothing.
law occ_S:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +x0: Nat
  for +at0: Nat
  for +o0: +List<Lg.OpenI>
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  OccT(os, q, k, i, nid, pred, g, input, s, Lg.S{x0, at0, o0} <> lg, lgF)

def start_S(m: Maybe<&2, Nat>, +g: +List<Core.Production>, +st: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>, +x0: Nat, +at0: Nat, +o0: +List<Lg.OpenI>,
  +h: {occStart(m, g, st, os, lg, lgF) == True{} : Bool}) -> {occStart(m, g, st, os, Lg.S{x0, at0, o0} <> lg, lgF) == True{} : Bool}:
  match m:
    case Some{+p}:
      h
    case None{}:
      h

def occ_S(os, q, k, i, nid, pred, g, input, s, lg, lgF, x0, at0, o0, o):
  match os:
    case Nil{}:
      o
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          (a1, (a2, (a3, (start_S(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, ot, lg, lgF, x0, at0, o0, a4), (a5,
            (a6, (a7, (a8, (a9, (a10, occ_S(r, cq, ck, i, nid, pred, g, input, s, lg, lgF, x0, at0, o0, a11)))))))))))

# ---- Logging the visit in progress ----

def hn_pick(b: Bool, +p: Nat, +q0: Nat, +d0: Nat, +g: +List<Core.Production>, +rest: Bool,
  +eb: {Nat.is_eq(p, q0) == b : Bool},
  +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q0), d0)) == False{} : Bool}) -> {Bool.and(b, Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d0)), rest)) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Nat, p, q0, Lemma.nat_eq_sound(p, q0, eb)) : {Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, _), d0)), rest) == False{} : Bool}
      and_false_l(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q0), d0)), rest, ne)

# How the end of a stack's node can stay unvisited: the new visit is no end, or is under another stack.
def EndFree(+p: Nat, +g: +List<Core.Production>, +st: Nat, +o: +List<Lg.OpenI>, +q0: Nat, +d0: Nat, +k0: Nat, +t: +List<Lg.OpenI>) -> Type:
  {Bool.and(Nat.is_eq(p, q0), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d0)), Bool.and(Nat.is_eq(st, k0), Lg.opensEq(o, t)))) == False{} : Bool}

def ef_ne(+p: Nat, +g: +List<Core.Production>, +st: Nat, +o: +List<Lg.OpenI>, +q0: Nat, +d0: Nat, +k0: Nat, +t: +List<Lg.OpenI>,
  +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q0), d0)) == False{} : Bool}) -> EndFree(p, g, st, o, q0, d0, k0, t):
  hn_pick(Nat.is_eq(p, q0), p, q0, d0, g, Bool.and(Nat.is_eq(st, k0), Lg.opensEq(o, t)), {==}, ne)

def ef_id(+p: Nat, +g: +List<Core.Production>, +st: Nat, +o: +List<Lg.OpenI>, +q0: Nat, +d0: Nat, +k0: Nat, +t: +List<Lg.OpenI>,
  +ho: {Lg.opensEq(o, t) == False{} : Bool}) -> EndFree(p, g, st, o, q0, d0, k0, t):
  LR.and_false_r(Nat.is_eq(p, q0), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d0)), Bool.and(Nat.is_eq(st, k0), Lg.opensEq(o, t))),
    LR.and_false_r(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d0)), Bool.and(Nat.is_eq(st, k0), Lg.opensEq(o, t)),
      LR.and_false_r(Nat.is_eq(st, k0), Lg.opensEq(o, t), ho)))

def start_cur(m: Maybe<&2, Nat>, +g: +List<Core.Production>, +st: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>,
  +q0: Nat, +d0: Nat, +k0: Nat, +i0: Nat, +t: +List<Lg.OpenI>,
  ef: @+p: Nat -> EndFree(p, g, st, os, q0, d0, k0, t),
  +h: {occStart(m, g, st, os, lg, lgF) == True{} : Bool}) -> {occStart(m, g, st, os, Lg.V{q0, d0, k0, i0, t} <> lg, lgF) == True{} : Bool}:
  match m:
    case Some{+p}:
      +hd = {Bool.and(Nat.is_eq(p, q0), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d0)), Bool.and(Nat.is_eq(st, k0), Lg.opensEq(os, t)))) : Bool}
      LR.and_mono(Lg.vIn(p, 0n, st, st, os, lgF), Bool.not(Lg.endsUnder(p, g, st, os, lg)), Lg.vIn(p, 0n, st, st, os, lgF), Bool.not(Lg.endsUnder(p, g, st, os, Lg.V{q0, d0, k0, i0, t} <> lg)), h,
        v => v, n => LR.not_or(hd, Lg.endsUnder(p, g, st, os, lg), ef(p), n))
    case None{}:
      h

# Logging a visit that is no end.
law occ_cur_ne:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +q0: Nat
  for +d0: Nat
  for +k0: Nat
  for +t: +List<Lg.OpenI>
  for +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q0), d0)) == False{} : Bool}
  for +pr: {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q0), d0), pred, g, input, q0, d0, k0, i, t, s, lgF) == True{} : Bool}
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  OccT(os, q, k, i, nid, pred, g, input, s, Lg.V{q0, d0, k0, i, t} <> lg, lgF)

def occ_cur_ne(os, q, k, i, nid, pred, g, input, s, lg, lgF, q0, d0, k0, t, ne, pr, o):
  match os:
    case Nil{}:
      o
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          +item = {Gll.nthSym(Core.rhsOf(g, q0), d0) : Maybe<&2, Core.Sym>}
          (a1, (a2, (a3, (start_cur(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, ot, lg, lgF, q0, d0, k0, i, t, +p => ef_ne(p, g, st, ot, q0, d0, k0, t, ne), a4), (a5,
            (Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, t), Bool.and(Nat.is_le(st, i), Nat.is_le(i, i))), allIn(lg, ot, st, i),
               implies_t(Lg.isTail(ot, t), Bool.and(Nat.is_le(st, i), Nat.is_le(i, i)), Lemma.and_true_intro(Nat.is_le(st, i), Nat.is_le(i, i), a5, Lemma.le_refl(i))), a6),
             (Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, t), Lg.pinRule(item, pred, g, input, q0, d0, k0, i, t, s, lgF)), Lg.pinAll(lg, ot, pred, g, input, s, lgF),
                implies_t(Lg.isTail(ot, t), Lg.pinRule(item, pred, g, input, q0, d0, k0, i, t, s, lgF), pr), a7),
              (a8, (a9, (a10, occ_cur_ne(r, cq, ck, i, nid, pred, g, input, s, lg, lgF, q0, d0, k0, t, ne, pr, a11)))))))))))

# Logging the end of the top node; the calls below it see a different stack.
law occ_cur_end:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +q0: Nat
  for +d0: Nat
  for +k0: Nat
  for +xt: Nat
  for +stt: Nat
  for +et: Gll.Edge
  for +n: Nat
  for +rt: +List<Lg.OpenI>
  for +hs: {stackLt(os, n) == True{} : Bool}
  for +pr: {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q0), d0), pred, g, input, q0, d0, k0, i, Lg.OpenI{xt, stt, et, n} <> rt, s, lgF) == True{} : Bool}
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  OccT(os, q, k, i, nid, pred, g, input, s, Lg.V{q0, d0, k0, i, Lg.OpenI{xt, stt, et, n} <> rt} <> lg, lgF)

def occ_cur_end(os, q, k, i, nid, pred, g, input, s, lg, lgF, q0, d0, k0, xt, stt, et, n, rt, hs, pr, o):
  match os:
    case Nil{}:
      o
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          +t = {Lg.OpenI{xt, stt, et, n} <> rt : +List<Lg.OpenI>}
          +item = {Gll.nthSym(Core.rhsOf(g, q0), d0) : Maybe<&2, Core.Sym>}
          +ho = opens_neq_id(x, st, Gll.Edge{cq, cd, ck}, id, r, xt, stt, et, n, rt, lt_neq2(id, n, Lemma.and_true_left(Nat.is_le(1n+id, n), stackLt(r, n), hs)))
          (a1, (a2, (a3, (start_cur(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, ot, lg, lgF, q0, d0, k0, i, t, +p => ef_id(p, g, st, ot, q0, d0, k0, t, ho), a4), (a5,
            (Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, t), Bool.and(Nat.is_le(st, i), Nat.is_le(i, i))), allIn(lg, ot, st, i),
               implies_t(Lg.isTail(ot, t), Bool.and(Nat.is_le(st, i), Nat.is_le(i, i)), Lemma.and_true_intro(Nat.is_le(st, i), Nat.is_le(i, i), a5, Lemma.le_refl(i))), a6),
             (Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, t), Lg.pinRule(item, pred, g, input, q0, d0, k0, i, t, s, lgF)), Lg.pinAll(lg, ot, pred, g, input, s, lgF),
                implies_t(Lg.isTail(ot, t), Lg.pinRule(item, pred, g, input, q0, d0, k0, i, t, s, lgF), pr), a7),
              (a8, (a9, (a10, occ_cur_end(r, cq, ck, i, nid, pred, g, input, s, lg, lgF, q0, d0, k0, xt, stt, et, n, rt, Lemma.and_true_right_side(Nat.is_le(1n+id, n), stackLt(r, n), hs), pr, a11)))))))))))

# ======== STAMPS STAY CLOSED ========

def not_or_r(a: Bool, +b: Bool, +h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      Empty.absurd({Bool.not(b) == True{} : Bool}, Lemma.false_is_not_true(h))

law closed_pop:
  for lg: +List<Lg.Ev>
  for +o: Lg.OpenI
  for +r: +List<Lg.OpenI>
  for +h: {LR.stampsClosed(lg, o <> r) == True{} : Bool}
  {LR.stampsClosed(lg, r) == True{} : Bool}

def closed_pop(lg, o, r, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      LR.and_mono(Bool.not(Lg.isTail(os, o <> r)), LR.stampsClosed(rest, o <> r), Bool.not(Lg.isTail(os, r)), LR.stampsClosed(rest, r), h,
        a => not_or_r(Lg.opensEq(os, o <> r), Lg.isTail(os, r), a), b => closed_pop(rest, o, r, b))
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      closed_pop(rest, o, r, h)

law closed_push:
  for lg: +List<Lg.Ev>
  for +t: +List<Lg.OpenI>
  for +x: Nat
  for +st: Nat
  for +e: Gll.Edge
  for +n: Nat
  for +hi: {idsLt(lg, n) == True{} : Bool}
  for +h: {LR.stampsClosed(lg, t) == True{} : Bool}
  {LR.stampsClosed(lg, Lg.OpenI{x, st, e, n} <> t) == True{} : Bool}

def push_neq(os: +List<Lg.OpenI>, +x: Nat, +st: Nat, +e: Gll.Edge, +n: Nat, +t: +List<Lg.OpenI>,
  +h: {stackLt(os, n) == True{} : Bool}) -> {Lg.opensEq(os, Lg.OpenI{x, st, e, n} <> t) == False{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x2, +st2, +e2, +id2}, +r2}:
      opens_neq_id(x2, st2, e2, id2, r2, x, st, e, n, t, lt_neq2(id2, n, Lemma.and_true_left(Nat.is_le(1n+id2, n), stackLt(r2, n), h)))

def closed_push(lg, t, x, st, e, n, hi, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.S{+x2, +at, +os}, +rest}:
      +o = {Lg.OpenI{x, st, e, n} : Lg.OpenI}
      Lemma.and_true_intro(Bool.not(Lg.isTail(os, o <> t)), LR.stampsClosed(rest, o <> t),
        LR.not_or(Lg.opensEq(os, o <> t), Lg.isTail(os, t), push_neq(os, x, st, e, n, t, Lemma.and_true_left(stackLt(os, n), idsLt(rest, n), hi)),
          Lemma.and_true_left(Bool.not(Lg.isTail(os, t)), LR.stampsClosed(rest, t), h)),
        closed_push(rest, t, x, st, e, n, Lemma.and_true_right_side(stackLt(os, n), idsLt(rest, n), hi), Lemma.and_true_right_side(Bool.not(Lg.isTail(os, t)), LR.stampsClosed(rest, t), h)))
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      closed_push(rest, t, x, st, e, n, Lemma.and_true_right_side(stackLt(os, n), idsLt(rest, n), hi), h)

law tail_nil_any:
  for t: +List<Lg.OpenI>
  for +a: +List<Lg.OpenI>
  for +h: {Lg.isTail(a, []) == True{} : Bool}
  {Lg.isTail(a, t) == True{} : Bool}

def tail_nil_any(t, a, h):
  match t:
    case Nil{}:
      h
    case Con{+o, +rest}:
      Lemma.or_true_right_intro(Lg.opensEq(a, o <> rest), Lg.isTail(a, rest), tail_nil_any(rest, a, h))

def nil_pick(b: Bool, +a: +List<Lg.OpenI>, +t: +List<Lg.OpenI>, +eb: {Lg.isTail(a, []) == b : Bool},
  +h: {Bool.not(Lg.isTail(a, t)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, PW.not_both(Lg.isTail(a, t), tail_nil_any(t, a, eb), h))

law closed_nil:
  for lg: +List<Lg.Ev>
  for +t: +List<Lg.OpenI>
  for +h: {LR.stampsClosed(lg, t) == True{} : Bool}
  {LR.stampsClosed(lg, []) == True{} : Bool}

def closed_nil(lg, t, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      LR.and_mono(Bool.not(Lg.isTail(os, t)), LR.stampsClosed(rest, t), Bool.not(Lg.isTail(os, [])), LR.stampsClosed(rest, []), h,
        a => nil_pick(Lg.isTail(os, []), os, t, {==}, a), b => closed_nil(rest, t, b))
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      closed_nil(rest, t, h)

# ======== PENDING DESCRIPTORS ========
# Every descriptor ever added is still to do, or was visited with no open call.

def pendD(x: Gll.Desc, +todo: +List<Gll.Desc>, +lg: +List<Lg.Ev>) -> Bool:
  match x:
    case Gll.Desc{+q, +d, +k, +i}:
      Bool.or(Gll.descIn(Gll.Desc{q, d, k, i}, todo), Lg.vIn(q, d, k, i, [], lg))

def pendOk(ds: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +lg: +List<Lg.Ev>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+y, rest}:
      Bool.and(pendD(y, todo, lg), pendOk(rest, todo, lg))

def pendd_cons(x: Gll.Desc, +todo: +List<Gll.Desc>, +lg: +List<Lg.Ev>, +e: Lg.Ev, +h: {pendD(x, todo, lg) == True{} : Bool}) -> {pendD(x, todo, e <> lg) == True{} : Bool}:
  match x:
    case Gll.Desc{+q, +d, +k, +i}:
      LR.or_mono(Gll.descIn(Gll.Desc{q, d, k, i}, todo), Lg.vIn(q, d, k, i, [], lg), Gll.descIn(Gll.Desc{q, d, k, i}, todo), Lg.vIn(q, d, k, i, [], e <> lg), h,
        a => a, v => LR.vIn_cons(e, q, d, k, i, [], lg, v))

law pend_cons:
  for ds: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +lg: +List<Lg.Ev>
  for +e: Lg.Ev
  for +h: {pendOk(ds, todo, lg) == True{} : Bool}
  {pendOk(ds, todo, e <> lg) == True{} : Bool}

def pend_cons(ds, todo, lg, e, h):
  match ds:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      LR.and_mono(pendD(y, todo, lg), pendOk(rest, todo, lg), pendD(y, todo, e <> lg), pendOk(rest, todo, e <> lg), h,
        a => pendd_cons(y, todo, lg, e, a), b => pend_cons(rest, todo, lg, e, b))

def pend_pick(+x: Gll.Desc, +y: Gll.Desc, +rest: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.descEq(x, y) == True{} : Bool}, {Gll.descIn(x, rest) == True{} : Bool}>,
  +hy: {pendD(y, todo, lg) == True{} : Bool},
  later: {Gll.descIn(x, rest) == True{} : Bool} -> {pendD(x, todo, lg) == True{} : Bool}) -> {pendD(x, todo, lg) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      %Equal.sym(Gll.Desc, x, y, G.desc_eq_sound(x, y, e)) : {pendD(_, todo, lg) == True{} : Bool}
      hy
    case Inr{+m}:
      later(m)

law pend_at:
  for ds: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +lg: +List<Lg.Ev>
  for +x: Gll.Desc
  for +m: {Gll.descIn(x, ds) == True{} : Bool}
  for +h: {pendOk(ds, todo, lg) == True{} : Bool}
  {pendD(x, todo, lg) == True{} : Bool}

def pend_at(ds, todo, lg, x, m, h):
  match ds:
    case Nil{}:
      Empty.absurd({pendD(x, todo, lg) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+y, +rest}:
      pend_pick(x, y, rest, todo, lg, Lemma.or_true_cases(Gll.descEq(x, y), Gll.descIn(x, rest), m),
        Lemma.and_true_left(pendD(y, todo, lg), pendOk(rest, todo, lg), h),
        mr => pend_at(rest, todo, lg, x, mr, Lemma.and_true_right_side(pendD(y, todo, lg), pendOk(rest, todo, lg), h)))

def pendd_up(x: Gll.Desc, +todo: +List<Gll.Desc>, +todo2: +List<Gll.Desc>, +lg: +List<Lg.Ev>, +st: {Run.subDescs(todo, todo2) == True{} : Bool},
  +h: {pendD(x, todo, lg) == True{} : Bool}) -> {pendD(x, todo2, lg) == True{} : Bool}:
  match x:
    case Gll.Desc{+q, +d, +k, +i}:
      LR.or_mono(Gll.descIn(Gll.Desc{q, d, k, i}, todo), Lg.vIn(q, d, k, i, [], lg), Gll.descIn(Gll.Desc{q, d, k, i}, todo2), Lg.vIn(q, d, k, i, [], lg), h,
        a => C.desc_sub(todo, Gll.Desc{q, d, k, i}, todo2, a, st), v => v)

def pendd_todo(x: Gll.Desc, +todo: +List<Gll.Desc>, +lg: +List<Lg.Ev>, +h: {Gll.descIn(x, todo) == True{} : Bool}) -> {pendD(x, todo, lg) == True{} : Bool}:
  match x:
    case Gll.Desc{+q, +d, +k, +i}:
      Lemma.or_true_left_intro(Gll.descIn(Gll.Desc{q, d, k, i}, todo), Lg.vIn(q, d, k, i, [], lg), h)

def new_pick(+y: Gll.Desc, +seenS: +List<Gll.Desc>, +todoS: +List<Gll.Desc>, +todoT: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.descIn(y, seenS) == True{} : Bool}, {Gll.descIn(y, todoT) == True{} : Bool}>,
  +st: {Run.subDescs(todoS, todoT) == True{} : Bool},
  +h: {pendOk(seenS, todoS, lg) == True{} : Bool}) -> {pendD(y, todoT, lg) == True{} : Bool}:
  match cases:
    case Inl{+m}:
      pendd_up(y, todoS, todoT, lg, st, pend_at(seenS, todoS, lg, y, m, h))
    case Inr{+m}:
      pendd_todo(y, todoT, lg, m)

# An operation that keeps old to-dos and queues every new descriptor keeps them pending.
law pend_ops:
  for seenT: +List<Gll.Desc>
  for +seenS: +List<Gll.Desc>
  for +todoS: +List<Gll.Desc>
  for +todoT: +List<Gll.Desc>
  for +lg: +List<Lg.Ev>
  for +st: {Run.subDescs(todoS, todoT) == True{} : Bool}
  for +nq: {Run.newQueued(seenT, seenS, todoT) == True{} : Bool}
  for +h: {pendOk(seenS, todoS, lg) == True{} : Bool}
  {pendOk(seenT, todoT, lg) == True{} : Bool}

def pend_ops(seenT, seenS, todoS, todoT, lg, st, nq, h):
  match seenT:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Lemma.and_true_intro(pendD(y, todoT, lg), pendOk(rest, todoT, lg),
        new_pick(y, seenS, todoS, todoT, lg, Lemma.or_true_cases(Gll.descIn(y, seenS), Gll.descIn(y, todoT), Lemma.and_true_left(Bool.or(Gll.descIn(y, seenS), Gll.descIn(y, todoT)), Run.newQueued(rest, seenS, todoT), nq)), st, h),
        pend_ops(rest, seenS, todoS, todoT, lg, st, Lemma.and_true_right_side(Bool.or(Gll.descIn(y, seenS), Gll.descIn(y, todoT)), Run.newQueued(rest, seenS, todoT), nq), h))

law vin_here:
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +lg: +List<Lg.Ev>
  {Lg.vIn(q, d, k, i, os, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool}

def vin_here(q, d, k, i, os, lg):
  Lemma.or_true_left_intro(Bool.and(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Bool.and(Nat.is_eq(i, i), Lg.opensEq(os, os))))), Lg.vIn(q, d, k, i, os, lg),
    Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Bool.and(Nat.is_eq(i, i), Lg.opensEq(os, os)))), Lemma.nat_eq_refl(q),
      Lemma.and_true_intro(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Bool.and(Nat.is_eq(i, i), Lg.opensEq(os, os))), Lemma.nat_eq_refl(d),
        Lemma.and_true_intro(Nat.is_eq(k, k), Bool.and(Nat.is_eq(i, i), Lg.opensEq(os, os)), Lemma.nat_eq_refl(k),
          Lemma.and_true_intro(Nat.is_eq(i, i), Lg.opensEq(os, os), Lemma.nat_eq_refl(i), PW.opens_eq_refl(os))))))

def start_pick(+y: Gll.Desc, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +rest: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.descEq(y, Gll.Desc{q, d, k, i}) == True{} : Bool}, {Gll.descIn(y, rest) == True{} : Bool}>) -> {pendD(y, rest, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      %Equal.sym(Gll.Desc, y, Gll.Desc{q, d, k, i}, G.desc_eq_sound(y, Gll.Desc{q, d, k, i}, e)) : {pendD(_, rest, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool}
      Lemma.or_true_right_intro(Gll.descIn(Gll.Desc{q, d, k, i}, rest), Lg.vIn(q, d, k, i, [], Lg.V{q, d, k, i, []} <> lg), vin_here(q, d, k, i, [], lg))
    case Inr{+m}:
      pendd_todo(y, rest, Lg.V{q, d, k, i, []} <> lg, m)

def start_or(+q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +rest: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.descIn(Gll.Desc{q2, d2, k2, i2}, Gll.Desc{q, d, k, i} <> rest) == True{} : Bool}, {Lg.vIn(q2, d2, k2, i2, [], lg) == True{} : Bool}>) -> {pendD(Gll.Desc{q2, d2, k2, i2}, rest, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool}:
  match cases:
    case Inl{+m}:
      start_pick(Gll.Desc{q2, d2, k2, i2}, q, d, k, i, rest, lg, Lemma.or_true_cases(Gll.descEq(Gll.Desc{q2, d2, k2, i2}, Gll.Desc{q, d, k, i}), Gll.descIn(Gll.Desc{q2, d2, k2, i2}, rest), m))
    case Inr{+v}:
      Lemma.or_true_right_intro(Gll.descIn(Gll.Desc{q2, d2, k2, i2}, rest), Lg.vIn(q2, d2, k2, i2, [], Lg.V{q, d, k, i, []} <> lg), LR.vIn_cons(Lg.V{q, d, k, i, []}, q2, d2, k2, i2, [], lg, v))

def startd(y: Gll.Desc, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +rest: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  +h: {pendD(y, Gll.Desc{q, d, k, i} <> rest, lg) == True{} : Bool}) -> {pendD(y, rest, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool}:
  match y:
    case Gll.Desc{+q2, +d2, +k2, +i2}:
      +y2 = {Gll.Desc{q2, d2, k2, i2} : Gll.Desc}
      +v = {Lg.V{q, d, k, i, []} : Lg.Ev}
      start_or(q2, d2, k2, i2, q, d, k, i, rest, lg, Lemma.or_true_cases(Gll.descIn(y2, Gll.Desc{q, d, k, i} <> rest), Lg.vIn(q2, d2, k2, i2, [], lg), h))

# Taking a descriptor off the list, as its visit is logged.
law pend_start:
  for seen: +List<Gll.Desc>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +rest: +List<Gll.Desc>
  for +lg: +List<Lg.Ev>
  for +h: {pendOk(seen, Gll.Desc{q, d, k, i} <> rest, lg) == True{} : Bool}
  {pendOk(seen, rest, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool}

def pend_start(seen, q, d, k, i, rest, lg, h):
  match seen:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      LR.and_mono(pendD(y, Gll.Desc{q, d, k, i} <> rest, lg), pendOk(r, Gll.Desc{q, d, k, i} <> rest, lg), pendD(y, rest, Lg.V{q, d, k, i, []} <> lg), pendOk(r, rest, Lg.V{q, d, k, i, []} <> lg), h,
        a => startd(y, q, d, k, i, rest, lg, a), b => pend_start(r, q, d, k, i, rest, lg, b))

law pend_fin:
  for seen: +List<Gll.Desc>
  for +lg: +List<Lg.Ev>
  for +h: {pendOk(seen, [], lg) == True{} : Bool}
  {Lg.descsOk(seen, lg) == True{} : Bool}

def pend_fin(seen, lg, h):
  match seen:
    case Nil{}:
      {==}
    case Con{Gll.Desc{+q, +d, +k, +i}, +r}:
      LR.and_mono(Lg.vIn(q, d, k, i, [], lg), pendOk(r, [], lg), Lg.vIn(q, d, k, i, [], lg), Lg.descsOk(r, lg), h, v => v, b => pend_fin(r, lg, b))

# ======== STAMPS ARE LOGGED ========

def stampsIn(ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Lz.Stamp{+x, +at}, rest}:
      Bool.and(Lg.sIn(x, at, lg), stampsIn(rest, lg))

law stamps_in_cons:
  for ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +e: Lg.Ev
  for +h: {stampsIn(ss, lg) == True{} : Bool}
  {stampsIn(ss, e <> lg) == True{} : Bool}

def stamps_in_cons(ss, lg, e, h):
  match ss:
    case Nil{}:
      {==}
    case Con{Lz.Stamp{+x, +at}, +rest}:
      LR.and_mono(Lg.sIn(x, at, lg), stampsIn(rest, lg), Lg.sIn(x, at, e <> lg), stampsIn(rest, e <> lg), h,
        a => LR.sIn_cons(e, x, at, lg, a), b => stamps_in_cons(rest, lg, e, b))

def stamp_pick(+x: Nat, +i: Nat, +y: Nat, +j: Nat, +rest: +List<Lz.Stamp>, +lg: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(x, y), Nat.is_eq(i, j)) == True{} : Bool}, {Lz.stamped(x, i, rest) == True{} : Bool}>,
  +hy: {Lg.sIn(y, j, lg) == True{} : Bool},
  later: {Lz.stamped(x, i, rest) == True{} : Bool} -> {Lg.sIn(x, i, lg) == True{} : Bool}) -> {Lg.sIn(x, i, lg) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      %Equal.sym(Nat, x, y, Lemma.nat_eq_sound(x, y, Lemma.and_true_left(Nat.is_eq(x, y), Nat.is_eq(i, j), e))) : {Lg.sIn(_, i, lg) == True{} : Bool}
      %Equal.sym(Nat, i, j, Lemma.nat_eq_sound(i, j, Lemma.and_true_right_side(Nat.is_eq(x, y), Nat.is_eq(i, j), e))) : {Lg.sIn(y, _, lg) == True{} : Bool}
      hy
    case Inr{+m}:
      later(m)

law stamped_in:
  for ss: +List<Lz.Stamp>
  for +x: Nat
  for +i: Nat
  for +lg: +List<Lg.Ev>
  for +hs: {Lz.stamped(x, i, ss) == True{} : Bool}
  for +h: {stampsIn(ss, lg) == True{} : Bool}
  {Lg.sIn(x, i, lg) == True{} : Bool}

def stamped_in(ss, x, i, lg, hs, h):
  match ss:
    case Nil{}:
      Empty.absurd({Lg.sIn(x, i, lg) == True{} : Bool}, Lemma.false_is_not_true(hs))
    case Con{Lz.Stamp{+y, +j}, +rest}:
      stamp_pick(x, i, y, j, rest, lg, Lemma.or_true_cases(Bool.and(Nat.is_eq(x, y), Nat.is_eq(i, j)), Lz.stamped(x, i, rest), hs),
        Lemma.and_true_left(Lg.sIn(y, j, lg), stampsIn(rest, lg), h),
        m => stamped_in(rest, x, i, lg, m, Lemma.and_true_right_side(Lg.sIn(y, j, lg), stampsIn(rest, lg), h)))

# ======== THE INVARIANTS ========

def LF(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>) -> +List<Lg.Ev>:
  Lg.V{q, d, k, i, os} <> lg

# At an item about to be visited: (q, d) in a node that started at k, at position i, under os.
def Inv(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState) -> Type:
  St.SInv(g, input, s) &
  {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool} &
  {stampsIn(ss, lg) == True{} : Bool} &
  {idsLt(lg, nid) == True{} : Bool} &
  {LR.stampsClosed(lg, os) == True{} : Bool} &
  {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool} &
  {stackLt(os, nid) == True{} : Bool} &
  {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool} &
  {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool} &
  {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool} &
  OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg)

# Between inline runs.
def Bnd(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +ss: +List<Lz.Stamp>, +s: Gll.GState, +lg: +List<Lg.Ev>, +nid: Nat) -> Type:
  St.SInv(g, input, s) &
  {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool} &
  {pendOk(Check.seenOf(s), Run.todoOf(s), lg) == True{} : Bool} &
  {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool} &
  {Lg.stampsOk(lg, lg) == True{} : Bool} &
  {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool} &
  {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool} &
  {stampsIn(ss, lg) == True{} : Bool} &
  {idsLt(lg, nid) == True{} : Bool} &
  {LR.stampsClosed(lg, []) == True{} : Bool} &
  {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool}

def OkL(r: Lg.LazyL, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey) -> Type:
  match r:
    case Lg.L{fr, +ss, +s, +lg, +nid}:
      Bnd(pred, g, input, root, ss, s, lg, nid)
    case Lg.CutL{s, lg}:
      Unit

def occ_head(os: +List<Lg.OpenI>, +q: Nat, +k: Nat, +i: Nat, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>,
  o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)) -> {LR.headFree(os, Check.clustersOf(s)) == True{} : Bool} & OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF):
  match os:
    case Nil{}:
      ({==}, o)
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, rest))):
          (not_of_false(Gll.keyIn(Gll.CKey{x, st}, Check.clustersOf(s)), a3), {(a1, (a2, (a3, rest))) : OccT(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, q, k, i, nid, pred, g, input, s, lg, lgF)})

def step_cs_pick(known: Bool, +y: Core.Bsr, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>)
  -> {Check.clustersOf(Gll.stepPick(known, y, Gll.GState{seen, todo, cs, rs, ps, ys})) == cs : +List<Gll.CKey>}:
  match known:
    case True{}:
      {==}
    case False{}:
      {==}

law step_cs:
  for +y: Core.Bsr
  for s: Gll.GState
  {Check.clustersOf(Gll.withStep(y, s)) == Check.clustersOf(s) : +List<Gll.CKey>}

def step_cs(y, s):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      step_cs_pick(Core.member(y, ys), y, seen, todo, cs, rs, ps, ys)

def SInvParts(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> Type:
  {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool} & St.SInv(g, input, s)

def sinv_rk(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, p: St.SInv(g, input, s)) -> SInvParts(g, input, s):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +hk = {h12 : {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}}
      (hk, {(h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, hk)))))))) : St.SInv(g, input, s)})

def adv_step2(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +i2: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +s2: Gll.GState,
  +hi: {Nat.is_le(i, i2) == True{} : Bool},
  +hi2: {Nat.is_le(i2, List.length(&2, Nat, input)) == True{} : Bool},
  +ec: {Check.clustersOf(s2) == Check.clustersOf(s) : +List<Gll.CKey>},
  +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q), d)) == False{} : Bool},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  p2: St.SInv(g, input, s2),
  +gr: {Run.grows(s, s2) == True{} : Bool},
  +st: {Run.subDescs(Run.todoOf(s), Run.todoOf(s2)) == True{} : Bool},
  +nq: {Run.newQueued(Check.seenOf(s2), Check.seenOf(s), Run.todoOf(s2)) == True{} : Bool},
  +hr: {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s2, Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +hsr: {Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s2, Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +pr: {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s2, Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +hf: {LR.headFree(os, Check.clustersOf(s)) == True{} : Bool},
  h16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg))
  -> Inv(pred, g, input, root, q, 1n+d, k, i2, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, s2):
    +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
    +nx = {Lg.V{q, 1n+d, k, i2, os} : Lg.Ev}
    +l2 = {nx <> l1 : +List<Lg.Ev>}
    +item = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
    o1 = occ_misc(os, q, k, i, i, nid, nid, pred, g, input, s, s2, lg, l1, Lemma.le_refl(i), Lemma.le_refl(nid), gr, ec, h16)
    o2 = occ_F(os, q, k, i, nid, pred, g, input, s2, lg, l1, nx, o1)
    o3 = occ_cur_ne(os, q, k, i, nid, pred, g, input, s2, lg, l2, q, d, k, os, ne, pr, o2)
    o4 = occ_misc(os, q, k, i, i2, nid, nid, pred, g, input, s2, s2, l1, l2, hi, Lemma.le_refl(nid), R.grows_refl(s2), {==}, o3)
    (p2,
     (Lemma.and_true_intro(Lg.itemRule(item, pred, g, input, q, d, k, i, os, s2, l2), Lg.itemsOk(lg, pred, g, input, s2, l2), hr,
        LR.items_grow(lg, pred, g, input, s, s2, l2, gr, LR.items_pre(lg, nx, pred, g, input, s, l1, h2))),
      (pend_ops(Check.seenOf(s2), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s2), l2, st, nq, pend_cons(Check.seenOf(s), Run.todoOf(s), l1, nx, h3)),
       (St.cok_to(pred, g, input, s2, l2, Check.clustersOf(s2), Check.clustersOf(s), ec,
          LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s2, l2, gr, LR.clusters_preV(Check.clustersOf(s), pred, g, input, s, l1, q, 1n+d, k, i2, os, hk, hf, h4))),
        (LR.stamps_preV(lg, l1, q, 1n+d, k, i2, os, h10, h5),
         (Lemma.and_true_intro(Lg.splitRule(item, pred, g, input, q, d, k, i, os, s2, l2), Lg.splitsOk(lg, pred, g, input, s2, l2), hsr,
            LR.splits_grow(lg, pred, g, input, s, s2, l2, gr, LR.splits_pre(lg, nx, pred, g, input, s, l1, h6))),
          (LR.s78_grow(lg, pred, g, input, s, s2, l2, gr, LR.s78_preV(lg, pred, g, input, s, l1, q, 1n+d, k, i2, os, h10, h7)),
           (stamps_in_cons(ss, lg, Lg.V{q, d, k, i, os}, h8),
            (Lemma.and_true_intro(stackLt(os, nid), idsLt(lg, nid), h12, h9),
             (h10,
              (R.key_grow(s, s2, root, gr, h11),
               (h12, (h13, (h14, (hi2, o4)))))))))))))))

# ======== A CALL IN PLACE (PUSH) ========

def onlyif_key(a: Bool, b: Bool, c: Bool, +ds: +List<Gll.Desc>, +p: Nat,
  +h: {Lz.onlyIf(Bool.or(a, Bool.or(b, c)), ds) == Some{p} : Maybe<&2, Nat>}) -> {b == False{} : Bool}:
  match a b:
    case True{} +b0:
      Empty.absurd({b0 == False{} : Bool}, B.none_not_some(p, h))
    case False{} True{}:
      Empty.absurd({True{} == False{} : Bool}, B.none_not_some(p, h))
    case False{} False{}:
      {==}

law fast_here:
  for +p: Nat
  for +x: Nat
  for +i: Nat
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +os: +List<Lg.OpenI>
  for +n: Nat
  for +lg: +List<Lg.Ev>
  {Lg.topIn(p, x, i, q, d, k, os, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, n} <> os} <> lg) == True{} : Bool}

def fast_here(p, x, i, q, d, k, os, n, lg):
  +ti = {Lg.topIs(Lg.OpenI{x, i, Gll.Edge{q, d, k}, n} <> os, x, i, q, d, k, os) : Bool}
  Lemma.or_true_left_intro(Bool.and(Nat.is_eq(p, p), Bool.and(Nat.is_eq(0n, 0n), Bool.and(Nat.is_eq(i, i), Bool.and(Nat.is_eq(i, i), ti)))),
    Lg.topIn(p, x, i, q, d, k, os, lg),
    Lemma.and_true_intro(Nat.is_eq(p, p), Bool.and(Nat.is_eq(0n, 0n), Bool.and(Nat.is_eq(i, i), Bool.and(Nat.is_eq(i, i), ti))), Lemma.nat_eq_refl(p),
      Lemma.and_true_intro(Nat.is_eq(0n, 0n), Bool.and(Nat.is_eq(i, i), Bool.and(Nat.is_eq(i, i), ti)), {==},
        Lemma.and_true_intro(Nat.is_eq(i, i), Bool.and(Nat.is_eq(i, i), ti), Lemma.nat_eq_refl(i),
          Lemma.and_true_intro(Nat.is_eq(i, i), ti, Lemma.nat_eq_refl(i),
            Lemma.and_true_intro(Nat.is_eq(x, x), Bool.and(Nat.is_eq(i, i), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, Gll.Edge{q, d, k}), Lg.opensEq(os, os))), Lemma.nat_eq_refl(x),
              Lemma.and_true_intro(Nat.is_eq(i, i), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, Gll.Edge{q, d, k}), Lg.opensEq(os, os)), Lemma.nat_eq_refl(i),
                Lemma.and_true_intro(Check.edgeEq(Gll.Edge{q, d, k}, Gll.Edge{q, d, k}), Lg.opensEq(os, os), R.edge_eq_refl(Gll.Edge{q, d, k}), PW.opens_eq_refl(os)))))))))

def split_by(f: Bool, +s0: Bool, +r: Bool, +hf: {f == True{} : Bool}) -> {Lg.implies(Bool.and(Bool.not(f), Bool.not(s0)), r) == True{} : Bool}:
  match f:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Lg.implies(Bool.and(Bool.not(False{}), Bool.not(s0)), r) == True{} : Bool}, Lemma.false_is_not_true(hf))

def split_by_s(+f: Bool, s0: Bool, +r: Bool, +hs: {s0 == True{} : Bool}) -> {Lg.implies(Bool.and(Bool.not(f), Bool.not(s0)), r) == True{} : Bool}:
  match s0:
    case True{}:
      implies_f(Bool.and(Bool.not(f), False{}), r, LR.and_false_r(Bool.not(f), False{}, {==}))
    case False{}:
      Empty.absurd({Lg.implies(Bool.and(Bool.not(f), Bool.not(False{})), r) == True{} : Bool}, Lemma.false_is_not_true(hs))

# The three rules of a call that went in place, with the visit of its first item next.
def FastRules(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +it: Maybe<&2, Core.Sym>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg2: +List<Lg.Ev>) -> Type:
  {Lg.itemRule(it, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool} &
  {Lg.splitRule(it, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool} &
  {Lg.pinRule(it, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool} &
  {Lg.isNoneSym(it) == False{} : Bool}

def fast_rules(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +need: Core.Need, +p: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +n: Nat, +lg: +List<Lg.Ev>,
  +eone: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)) == Some{p} : Maybe<&2, Nat>})
  -> FastRules(pred, g, input, Some{Core.Nonterminal{x, need}}, q, d, k, i, os, s, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, n} <> os} <> lg):
  +l2 = {Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, n} <> os} <> lg : +List<Lg.Ev>}
  +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
  +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, l2) : Bool}
  +so = {Lg.stpOk(g, x, q, d, k, i, os, s, l2) : Bool}
  +hf = {(%Equal.sym(Maybe<&2, Nat>, Lz.onlyOne(ds), Some{p}, eone) : {Lg.fastRule(_, x, i, q, d, k, os, l2) == True{} : Bool} fast_here(p, x, i, q, d, k, os, n, lg)) : {fo == True{} : Bool}}
  +hp = Lemma.or_true_left_intro(fo, so, hf)
  (Lemma.or_true_right_intro(Lg.realOk(x, q, d, k, i, s), Bool.or(fo, so), hp), (split_by(fo, so, Lg.opensReg(os, s), hf), (hp, {==})))

def fr_to(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +a: Maybe<&2, Core.Sym>, +b: Maybe<&2, Core.Sym>, +e: {a == b : Maybe<&2, Core.Sym>},
  +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg2: +List<Lg.Ev>,
  h: FastRules(pred, g, input, b, q, d, k, i, os, s, lg2)) -> FastRules(pred, g, input, a, q, d, k, i, os, s, lg2):
  %Equal.sym(Maybe<&2, Core.Sym>, a, b, e) : FastRules(pred, g, input, _, q, d, k, i, os, s, lg2)
  h

def ds_of(+g: +List<Core.Production>, +pred: Gll.Pred, +input: +List<Nat>, +x: Nat, +i: Nat) -> +List<Gll.Desc>:
  Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)

def adv_push3(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +x: Nat, +need: Core.Need, +p: Nat,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +eone: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)) == Some{p} : Maybe<&2, Nat>},
  +nk: {Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)) == False{} : Bool},
  +hl: {x == Gll.lhsOf(g, p) : Nat},
  +hq: {Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  p1: St.SInv(g, input, s),
  +hr: {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +hsr: {Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +pr: {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os} <> Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q), d)) == False{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  h16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg))
  -> Inv(pred, g, input, root, p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, ss, Lg.V{q, d, k, i, os} <> lg, 1n+nid, s):
  +o = {Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} : Lg.OpenI}
  +t = {o <> os : +List<Lg.OpenI>}
  +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
  +nx = {Lg.V{p, 0n, i, i, t} : Lg.Ev}
  +l2 = {nx <> l1 : +List<Lg.Ev>}
  +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
  +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
  +cl = closed_push(lg, os, x, i, Gll.Edge{q, d, k}, nid, h9, h10)
  +ids0 = Lemma.and_true_intro(stackLt(os, nid), idsLt(lg, nid), h12, h9)
  +st0 = {(%Equal.sym(Maybe<&2, Nat>, Lz.onlyOne(ds), Some{p}, eone) : {occStart(_, g, i, t, l1, l2) == True{} : Bool}
           Lemma.and_true_intro(Lg.vIn(p, 0n, i, i, t, l2), Bool.not(Lg.endsUnder(p, g, i, t, l1)), vin_here(p, 0n, i, i, t, l1),
             not_of_false(Lg.endsUnder(p, g, i, t, l1), fresh_ends(l1, p, g, x, i, Gll.Edge{q, d, k}, nid, os, ids0)))) : {occStart(Lz.onlyOne(ds), g, i, t, l1, l2) == True{} : Bool}}
  +eb = Lemma.and_true_intro(Nat.is_le(1n+q, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_le(k, List.length(&2, Nat, input))), h13,
    Lemma.and_true_intro(Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_le(k, List.length(&2, Nat, input)), R.nth_lt(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, e), h14))
  o16 = occ_misc(os, q, k, i, i, nid, 1n+nid, pred, g, input, s, s, l1, l2, Lemma.le_refl(i), B.le_succ_self(nid), R.grows_refl(s), {==},
    occ_cur_ne(os, q, k, i, nid, pred, g, input, s, lg, l2, q, d, k, os, ne, pr, occ_F(os, q, k, i, nid, pred, g, input, s, lg, l1, nx, h16)))
  (p1,
   (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, os, s, l2), Lg.itemsOk(lg, pred, g, input, s, l2), hr, LR.items_pre(lg, nx, pred, g, input, s, l1, h2)),
    (pend_cons(Check.seenOf(s), Run.todoOf(s), l1, nx, h3),
     (LR.clusters_preV(Check.clustersOf(s), pred, g, input, s, l1, p, 0n, i, i, t, hk, not_of_false(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), nk), h4),
      (LR.stamps_preV(lg, l1, p, 0n, i, i, t, cl, h5),
       (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, os, s, l2), Lg.splitsOk(lg, pred, g, input, s, l2), hsr, LR.splits_pre(lg, nx, pred, g, input, s, l1, h6)),
        (LR.s78_preV(lg, pred, g, input, s, l1, p, 0n, i, i, t, cl, h7),
         (stamps_in_cons(ss, lg, Lg.V{q, d, k, i, os}, h8),
          (ids_lt_up(l1, nid, 1n+nid, B.le_succ_self(nid), ids0),
           (cl,
            (h11,
             (Lemma.and_true_intro(Nat.is_le(1n+nid, 1n+nid), stackLt(os, 1n+nid), Lemma.le_refl(1n+nid), stack_lt_up(os, nid, 1n+nid, B.le_succ_self(nid), h12)),
              (hq, (h15, (h15,
               (hl, ({==}, (nk, (st0, (Lemma.le_refl(i), (fresh_allin(l1, x, i, Gll.Edge{q, d, k}, nid, os, i, i, ids0),
                 (fresh_pin(l1, x, i, Gll.Edge{q, d, k}, nid, os, pred, g, input, s, l2, ids0), (Lemma.le_refl(1n+nid), (h12, (eb, o16)))))))))))))))))))))))))

# ---- A step in the same node, wrapped ----

def L2(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +i2: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>) -> +List<Lg.Ev>:
  Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg

def with_d(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +i2: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +y: Core.Bsr,
  +hi: {Nat.is_le(i, i2) == True{} : Bool}, +hi2: {Nat.is_le(i2, List.length(&2, Nat, input)) == True{} : Bool},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}, +hf: {LR.headFree(os, Check.clustersOf(s)) == True{} : Bool},
  p2: St.SInv(g, input, Gll.withStep(y, s)),
  +gr: {Run.grows(s, Gll.withStep(y, s)) == True{} : Bool},
  +st: {Run.subDescs(Run.todoOf(s), Run.todoOf(Gll.withStep(y, s))) == True{} : Bool},
  +nq: {Run.newQueued(Check.seenOf(Gll.withStep(y, s)), Check.seenOf(s), Run.todoOf(Gll.withStep(y, s))) == True{} : Bool},
  rl: FastRules(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  h16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg))
  -> Inv(pred, g, input, root, q, 1n+d, k, i2, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(y, s)):
  match rl:
    case (+hr, (+hsr, (+pr, ne))):
      adv_step2(pred, g, input, root, q, d, k, i, i2, os, ss, lg, nid, s, Gll.withStep(y, s), hi, hi2, step_cs(y, s), ne, hk, p2, gr, st, nq, hr, hsr, pr,
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hf, h16)

def with_c(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +i2: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +y: Core.Bsr,
  +hi: {Nat.is_le(i, i2) == True{} : Bool}, +hi2: {Nat.is_le(i2, List.length(&2, Nat, input)) == True{} : Bool},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}, +hf: {LR.headFree(os, Check.clustersOf(s)) == True{} : Bool},
  op: St.StOut(g, input, s, Gll.withStep(y, s), Check.stepIn(y, Gll.withStep(y, s))),
  mk: {Check.stepIn(y, Gll.withStep(y, s)) == True{} : Bool} -> FastRules(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  h16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg))
  -> Inv(pred, g, input, root, q, 1n+d, k, i2, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(y, s)):
  match op:
    case (p2, (+post, (+gr, (+st, nq)))):
      with_d(pred, g, input, root, q, d, k, i, i2, os, ss, lg, nid, s, y, hi, hi2, hk, hf, p2, gr, st, nq, mk(post),
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16)

def with_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +i2: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +y: Core.Bsr,
  +hi: {Nat.is_le(i, i2) == True{} : Bool}, +hi2: {Nat.is_le(i2, List.length(&2, Nat, input)) == True{} : Bool},
  mk: {Check.stepIn(y, Gll.withStep(y, s)) == True{} : Bool} -> FastRules(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg),
  rp: SInvParts(g, input, s),
  oh: {LR.headFree(os, Check.clustersOf(s)) == True{} : Bool} & OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool})
  -> Inv(pred, g, input, root, q, 1n+d, k, i2, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(y, s)):
  match rp:
    case (+hk, p1):
      match oh:
        case (+hf, o16):
          with_c(pred, g, input, root, q, d, k, i, i2, os, ss, lg, nid, s, y, hi, hi2, hk, hf, St.step_ok(g, input, y, s, p1), mk,
            h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, o16)

# A step in the same node: record y, move to the next item at i2.
law adv_with:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +i2: Nat
  for +os: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +y: Core.Bsr
  for +hi: {Nat.is_le(i, i2) == True{} : Bool}
  for +hi2: {Nat.is_le(i2, List.length(&2, Nat, input)) == True{} : Bool}
  for mk: {Check.stepIn(y, Gll.withStep(y, s)) == True{} : Bool} -> FastRules(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, 1n+d, k, i2, os} <> Lg.V{q, d, k, i, os} <> lg)
  for iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)
  Inv(pred, g, input, root, q, 1n+d, k, i2, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(y, s))

def adv_with(pred, g, input, root, q, d, k, i, i2, os, ss, lg, nid, s, y, hi, hi2, mk, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      with_b(pred, g, input, root, q, d, k, i, i2, os, ss, lg, nid, s, y, hi, hi2, mk, sinv_rk(g, input, s, p1), occ_head(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg, h16),
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14)

# The rules of a token read.
def tok_rules(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +t: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s2: Gll.GState, +lg: +List<Lg.Ev>,
  +post: {Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s2) == True{} : Bool})
  -> FastRules(pred, g, input, Some{Core.Terminal{t}}, q, d, k, i, os, s2, Lg.V{q, 1n+d, k, 1n+i, os} <> lg):
  (implies_t(Core.tokIs(Core.tokAt(input, i), t), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s2), Lg.vIn(q, 1n+d, k, 1n+i, os, Lg.V{q, 1n+d, k, 1n+i, os} <> lg)),
     Lemma.and_true_intro(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s2), Lg.vIn(q, 1n+d, k, 1n+i, os, Lg.V{q, 1n+d, k, 1n+i, os} <> lg), post, vin_here(q, 1n+d, k, 1n+i, os, lg))),
   ({==}, ({==}, {==})))

# The rules of a stamped call whose node ends where it starts.
def hit_rules(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +need: Core.Need, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s2: Gll.GState, +lg: +List<Lg.Ev>,
  +hs: {Lg.sIn(x, i, lg) == True{} : Bool},
  +post: {Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s2) == True{} : Bool})
  -> FastRules(pred, g, input, Some{Core.Nonterminal{x, need}}, q, d, k, i, os, s2, Lg.V{q, 1n+d, k, i, os} <> lg):
  +l2 = {Lg.V{q, 1n+d, k, i, os} <> lg : +List<Lg.Ev>}
  +so = {Lg.stpOk(g, x, q, d, k, i, os, s2, l2) : Bool}
  +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, l2) : Bool}
  +hso = {Lemma.and_true_intro(Lg.sIn(x, i, l2), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s2), Lg.vIn(q, 1n+d, k, i, os, l2))), hs,
    implies_t(Gll.needHolds(Gll.needAt(g, q, d), i, i), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s2), Lg.vIn(q, 1n+d, k, i, os, l2)),
      Lemma.and_true_intro(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s2), Lg.vIn(q, 1n+d, k, i, os, l2), post, vin_here(q, 1n+d, k, i, os, lg)))) : {so == True{} : Bool}}
  +hp = Lemma.or_true_right_intro(fo, so, hso)
  (Lemma.or_true_right_intro(Lg.realOk(x, q, d, k, i, s2), Bool.or(fo, so), hp), (split_by_s(fo, so, Lg.opensReg(os, s2), hso), (hp, {==})))

def push_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +x: Nat, +need: Core.Need, +p: Nat,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +eone: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)) == Some{p} : Maybe<&2, Nat>},
  +nk: {Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)) == False{} : Bool},
  +hl: {x == Gll.lhsOf(g, p) : Nat},
  +hq: {Nat.is_le(1n+p, List.length(&2, Core.Production, g)) == True{} : Bool},
  rp: SInvParts(g, input, s),
  rl: FastRules(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), q, d, k, i, os, s, Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os} <> Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  h16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg))
  -> Inv(pred, g, input, root, p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, ss, Lg.V{q, d, k, i, os} <> lg, 1n+nid, s):
  match rp:
    case (+hk, p1):
      match rl:
        case (+hr, (+hsr, (+pr, ne))):
          adv_push3(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, p, e, eone, nk, hl, hq, hk, p1, hr, hsr, pr, ne,
            h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16)

# A call that went in place: the next visit is the first item of its production, under a fresh call.
law adv_push:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +x: Nat
  for +need: Core.Need
  for +p: Nat
  for +pf: Nat
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}
  for +em: {Lz.only(pf, pred, g, input, x, i, Lg.erase(os), s) == Some{p} : Maybe<&2, Nat>}
  for iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)
  Inv(pred, g, input, root, p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, ss, Lg.V{q, d, k, i, os} <> lg, 1n+nid, s)

def adv_push(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, p, pf, e, em, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      +blk = {Bool.or(Bool.not(Nat.is_le(pf, i)), Bool.or(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Lz.openAt(x, i, Lg.erase(os)))) : Bool}
      +eone = B.onlyif_one(blk, ds, p, em)
      +nk = onlyif_key(Bool.not(Nat.is_le(pf, i)), Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Lz.openAt(x, i, Lg.erase(os)), ds, p, em)
      +hl = Equal.sym(Nat, Gll.lhsOf(g, p), x, B.one_lhs(ds, p, g, x, i, eone,
        R.seeds_keyed(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, [Gll.CKey{x, i}], {==},
          Lemma.or_true_left_intro(Gll.keyEq(Gll.CKey{x, i}, Gll.CKey{x, i}), Gll.keyIn(Gll.CKey{x, i}, []), R.key_eq_refl(Gll.CKey{x, i})))))
      +hq = B.one_bound(ds, p, g, input, eone, R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, {==}, h15))
      +l2 = {Lg.V{p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os} <> Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      push_b(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, p, e, eone, nk, hl, hq, sinv_rk(g, input, s, p1),
        fr_to(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), Some{Core.Nonterminal{x, need}}, e, q, d, k, i, os, s, l2,
          fast_rules(pred, g, input, x, need, p, q, d, k, i, os, s, nid, Lg.V{q, d, k, i, os} <> lg, eone)),
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16)

# ======== EXITS ========

# A path that dies here (a token that does not match, a stamped call whose need fails).
law exit_dead:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +hr: {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool}
  for +hsr: {Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool}
  for iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)
  Bnd(pred, g, input, root, ss, s, Lg.V{q, d, k, i, os} <> lg, nid)

def exit_dead(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, hr, hsr, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      (p1, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, os, s, l1), Lg.itemsOk(lg, pred, g, input, s, l1), hr, h2),
        (h3, (h4, (h5, (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, os, s, l1), Lg.splitsOk(lg, pred, g, input, s, l1), hsr, h6),
          (h7, (stamps_in_cons(ss, lg, Lg.V{q, d, k, i, os}, h8), (Lemma.and_true_intro(stackLt(os, nid), idsLt(lg, nid), h12, h9),
            (closed_nil(lg, os, h10), h11))))))))))

def rule_to(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +a: Maybe<&2, Core.Sym>, +b: Maybe<&2, Core.Sym>, +e: {a == b : Maybe<&2, Core.Sym>},
  +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg2: +List<Lg.Ev>,
  +h: {Lg.itemRule(b, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}) -> {Lg.itemRule(a, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, a, b, e) : {Lg.itemRule(_, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}
  h

def srule_to(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +a: Maybe<&2, Core.Sym>, +b: Maybe<&2, Core.Sym>, +e: {a == b : Maybe<&2, Core.Sym>},
  +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg2: +List<Lg.Ev>,
  +h: {Lg.splitRule(b, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}) -> {Lg.splitRule(a, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, a, b, e) : {Lg.splitRule(_, pred, g, input, q, d, k, i, os, s, lg2) == True{} : Bool}
  h

# ---- Clusters are not touched by steps, descriptors, resumes or pops ----

def desc_cs_pick(known: Bool, +dd: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>)
  -> {Check.clustersOf(Gll.descPick(known, dd, Gll.GState{seen, todo, cs, rs, ps, ys})) == cs : +List<Gll.CKey>}:
  match known:
    case True{}:
      {==}
    case False{}:
      {==}

law desc_cs:
  for +dd: Gll.Desc
  for s: Gll.GState
  {Check.clustersOf(Gll.withDesc(dd, s)) == Check.clustersOf(s) : +List<Gll.CKey>}

def desc_cs(dd, s):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      desc_cs_pick(Gll.descIn(dd, seen), dd, seen, todo, cs, rs, ps, ys)

def rpick_cs(ok: Bool, +index: Nat, +dot: Nat, +k: Nat, +kc: Nat, +j: Nat, +s: Gll.GState) -> {Check.clustersOf(Gll.resumePick(ok, index, dot, k, kc, j, s)) == Check.clustersOf(s) : +List<Gll.CKey>}:
  match ok:
    case True{}:
      +s1 = {Gll.withDesc(Gll.Desc{index, 1n+dot, k, j}, s) : Gll.GState}
      Equal.trans(+List<Gll.CKey>, Check.clustersOf(Gll.withStep(Core.Bsr{index, 1n+dot, k, kc, j}, s1)), Check.clustersOf(s1), Check.clustersOf(s),
        step_cs(Core.Bsr{index, 1n+dot, k, kc, j}, s1), desc_cs(Gll.Desc{index, 1n+dot, k, j}, s))
    case False{}:
      {==}

def rif_cs(hit: Bool, +g: +List<Core.Production>, edge: Gll.Edge, +kc: Nat, +j: Nat, +s: Gll.GState) -> {Check.clustersOf(Gll.resumeIf(hit, g, edge, kc, j, s)) == Check.clustersOf(s) : +List<Gll.CKey>}:
  match hit edge:
    case True{} Gll.Edge{+index, +dot, +k}:
      rpick_cs(Gll.needHolds(Gll.needAt(g, index, dot), kc, j), index, dot, k, kc, j, s)
    case False{} +e:
      {==}

law rall_cs:
  for rets: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for key: Gll.CKey
  for +j: Nat
  for +s: Gll.GState
  {Check.clustersOf(Gll.resumeAll(rets, g, key, j, s)) == Check.clustersOf(s) : +List<Gll.CKey>}

def rall_cs(rets, g, key, j, s):
  match rets key:
    case Nil{} +key0:
      {==}
    case Con{Gll.Ret{+k2, +e2}, +rest} Gll.CKey{+x, +kc}:
      +s1 = {Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, k2), g, e2, kc, j, s) : Gll.GState}
      Equal.trans(+List<Gll.CKey>, Check.clustersOf(Gll.resumeAll(rest, g, Gll.CKey{x, kc}, j, s1)), Check.clustersOf(s1), Check.clustersOf(s),
        rall_cs(rest, g, Gll.CKey{x, kc}, j, s1), rif_cs(Gll.keyEq(Gll.CKey{x, kc}, k2), g, e2, kc, j, s))

def lpick_cs(known: Bool, +g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>)
  -> {Check.clustersOf(Gll.leavePick(known, g, key, j, Gll.GState{seen, todo, cs, rs, ps, ys})) == cs : +List<Gll.CKey>}:
  match known:
    case True{}:
      {==}
    case False{}:
      rall_cs(rs, g, key, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys})

law leave_cs:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for s: Gll.GState
  {Check.clustersOf(Gll.leave(g, key, j, s)) == Check.clustersOf(s) : +List<Gll.CKey>}

def leave_cs(g, key, j, s):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      lpick_cs(Gll.popIn(key, j, ps), g, key, j, seen, todo, cs, rs, ps, ys)

def empty_cs(dot: Nat, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> {Check.clustersOf(Gll.emptyIf(dot, q, k, i, s)) == Check.clustersOf(s) : +List<Gll.CKey>}:
  match dot:
    case 0n:
      step_cs(Core.Bsr{q, 0n, k, i, i}, s)
    case 1n+(+e):
      {==}

# ---- Leaving the descriptor's own node ----

def leave_c(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +s1: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +gr1: {Run.grows(s, s1) == True{} : Bool}, +st1: {Run.subDescs(Run.todoOf(s), Run.todoOf(s1)) == True{} : Bool},
  +nq1: {Run.newQueued(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s1)) == True{} : Bool},
  +pe: {Check.emptyOk(d, q, k, i, s1) == True{} : Bool},
  +ec1: {Check.clustersOf(s1) == Check.clustersOf(s) : +List<Gll.CKey>},
  op: St.StOut(g, input, s1, Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, s1), Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), k}, i, Check.popsOf(Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, s1)))),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, []) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool})
  -> Bnd(pred, g, input, root, ss, Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, s1), Lg.V{q, d, k, i, []} <> lg, nid):
  match op:
    case (p3, (+pp, (+gr2, (+st2, nq2)))):
      +key = {Gll.CKey{Gll.lhsOf(g, q), k} : Gll.CKey}
      +s2 = {Gll.leave(g, key, i, s1) : Gll.GState}
      +l1 = {Lg.V{q, d, k, i, []} <> lg : +List<Lg.Ev>}
      +gr = R.grows_trans(s, s1, s2, gr1, gr2)
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +ec = Equal.trans(+List<Gll.CKey>, Check.clustersOf(s2), Check.clustersOf(s1), Check.clustersOf(s), leave_cs(g, key, i, s1), ec1)
      +hr = rule_to(pred, g, input, it, None{}, e, q, d, k, i, [], s2, l1,
        Lemma.and_true_intro(Check.emptyOk(d, q, k, i, s2), Gll.popIn(key, i, Check.popsOf(s2)), LR.empty_grow(d, q, k, i, s1, s2, gr2, pe), pp))
      (p3, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, [], s2, l1), Lg.itemsOk(lg, pred, g, input, s2, l1), hr, LR.items_grow(lg, pred, g, input, s, s2, l1, gr, h2)),
        (pend_ops(Check.seenOf(s2), Check.seenOf(s1), Run.todoOf(s1), Run.todoOf(s2), l1, st2, nq2, pend_ops(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s1), l1, st1, nq1, h3)),
         (St.cok_to(pred, g, input, s2, l1, Check.clustersOf(s2), Check.clustersOf(s), ec, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s2, l1, gr, h4)),
          (h5, (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, [], s2, l1), Lg.splitsOk(lg, pred, g, input, s2, l1),
                  srule_to(pred, g, input, it, None{}, e, q, d, k, i, [], s2, l1, {==}), LR.splits_grow(lg, pred, g, input, s, s2, l1, gr, h6)),
            (LR.s78_grow(lg, pred, g, input, s, s2, l1, gr, h7), (stamps_in_cons(ss, lg, Lg.V{q, d, k, i, []}, h8),
              (Lemma.and_true_intro(stackLt([], nid), idsLt(lg, nid), {==}, h9), (h10, R.key_grow(s, s2, root, gr, h11)))))))))))

def leave_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  op: St.StOut(g, input, s, Gll.emptyIf(d, q, k, i, s), Check.emptyOk(d, q, k, i, Gll.emptyIf(d, q, k, i, s))),
  +kk: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, Check.clustersOf(s)) == True{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, []} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, []) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool})
  -> Bnd(pred, g, input, root, ss, Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, Gll.emptyIf(d, q, k, i, s)), Lg.V{q, d, k, i, []} <> lg, nid):
  match op:
    case (p2, (+pe, (+gr1, (+st1, nq1)))):
      +s1 = {Gll.emptyIf(d, q, k, i, s) : Gll.GState}
      +key = {Gll.CKey{Gll.lhsOf(g, q), k} : Gll.CKey}
      leave_c(pred, g, input, root, q, d, k, i, ss, lg, nid, s, s1, e, gr1, st1, nq1, pe, empty_cs(d, q, k, i, s),
        St.leave_ok(g, input, key, i, s1, R.key_grow(s, s1, key, gr1, kk), h15, h14, p2),
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11)

# The end of the descriptor's own node: an empty step if any, and a pop.
law exit_leave:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>}
  for iv: Inv(pred, g, input, root, q, d, k, i, [], ss, lg, nid, s)
  Bnd(pred, g, input, root, ss, Gll.leave(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, Gll.emptyIf(d, q, k, i, s)), Lg.V{q, d, k, i, []} <> lg, nid)

def exit_leave(pred, g, input, root, q, d, k, i, ss, lg, nid, s, e, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      leave_b(pred, g, input, root, q, d, k, i, ss, lg, nid, s, e, St.empty_ok(d, g, input, q, k, i, s, p1), h16,
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h14, h15)

# ---- Calling by GLL: the open path is registered ----

def ExitPre(os: +List<Lg.OpenI>, +g: +List<Core.Production>, +input: +List<Nat>, +cs: +List<Gll.CKey>, +u: +List<Gll.CKey>, +q: Nat, +k: Nat) -> Type:
  {St.freeKeys(Lg.erase(os), cs) == True{} : Bool} & {St.opensB(Lg.erase(os), g, input) == True{} : Bool} &
  {St.callersIn(Lg.erase(os), g, u) == True{} : Bool} & {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, u) == True{} : Bool}

def key_to2(+x: Nat, +st: Nat, +x2: Nat, +st2: Nat, +u: +List<Gll.CKey>, +e1: {x == x2 : Nat}, +e2: {st == st2 : Nat},
  +h: {Gll.keyIn(Gll.CKey{x, st}, u) == True{} : Bool}) -> {Gll.keyIn(Gll.CKey{x2, st2}, u) == True{} : Bool}:
  %e1 : {Gll.keyIn(Gll.CKey{_, st2}, u) == True{} : Bool}
  %e2 : {Gll.keyIn(Gll.CKey{x, _}, u) == True{} : Bool}
  h

def occ_pre2(+x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>, +q: Nat, +k: Nat, +i: Nat, +nid: Nat,
  +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +lgF: +List<Lg.Ev>, +u: +List<Gll.CKey>,
  +kh: {Gll.keyIn(Gll.CKey{x, st}, u) == True{} : Bool},
  +a1: {x == Gll.lhsOf(g, q) : Nat}, +a2: {st == k : Nat},
  +a3: {Gll.keyIn(Gll.CKey{x, st}, Check.clustersOf(s)) == False{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, lgF) == True{} : Bool},
  +a5: {Nat.is_le(st, i) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, lgF) == True{} : Bool},
  +a8: {Nat.is_le(1n+id, nid) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool},
  rec: ExitPre(r, g, input, Check.clustersOf(s), u, cq, ck) & OccT(r, cq, ck, i, nid, pred, g, input, s, lg, lgF))
  -> ExitPre(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, g, input, Check.clustersOf(s), u, q, k) & OccT(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, q, k, i, nid, pred, g, input, s, lg, lgF):
  match rec:
    case ((+f1, (+f2, (+f3, f4))), o11):
      ((Lemma.and_true_intro(Bool.not(Gll.keyIn(Gll.CKey{x, st}, Check.clustersOf(s))), St.freeKeys(Lg.erase(r), Check.clustersOf(s)), not_of_false(Gll.keyIn(Gll.CKey{x, st}, Check.clustersOf(s)), a3), f1),
        (Lemma.and_true_intro(Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input), St.opensB(Lg.erase(r), g, input), a10, f2),
         (Lemma.and_true_intro(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, cq), ck}, u), St.callersIn(Lg.erase(r), g, u), f4, f3),
          key_to2(x, st, Gll.lhsOf(g, q), k, u, a1, a2, kh)))),
       {(a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, o11)))))))))) : OccT(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, q, k, i, nid, pred, g, input, s, lg, lgF)})

law occ_pre:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +lgF: +List<Lg.Ev>
  for +u: +List<Gll.CKey>
  for +sk: {Run.subKeys(Check.clustersOf(s), u) == True{} : Bool}
  for +ka: {St.keysAll(Lg.erase(os), u) == True{} : Bool}
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)
  ExitPre(os, g, input, Check.clustersOf(s), u, q, k) & OccT(os, q, k, i, nid, pred, g, input, s, lg, lgF)

def occ_pre(os, q, k, i, nid, pred, g, input, s, lg, lgF, u, sk, ka, o):
  match os:
    case Nil{}:
      +o2 = {o : {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, Check.clustersOf(s)) == True{} : Bool}}
      (({==}, ({==}, ({==}, R.key_sub(Check.clustersOf(s), Gll.CKey{Gll.lhsOf(g, q), k}, u, o2, sk)))), o2)
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          occ_pre2(x, st, cq, cd, ck, id, r, q, k, i, nid, pred, g, input, s, lg, lgF, u,
            Lemma.and_true_left(Gll.keyIn(Gll.CKey{x, st}, u), St.keysAll(Lg.erase(r), u), ka), a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
            occ_pre(r, cq, ck, i, nid, pred, g, input, s, lg, lgF, u, sk, Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{x, st}, u), St.keysAll(Lg.erase(r), u), ka), a11))

def eq_flip(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == True{} : Bool}:
  %Lemma.nat_eq_symm(a, b) : {_ == True{} : Bool}
  h

def sf_head(+p: Nat, +st: Nat, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +ot: +List<Lg.OpenI>, +x: Nat, +g: +List<Core.Production>, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +hh: {Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2))))) == True{} : Bool},
  +hvl: {Lg.vIn(p, 0n, st, st, ot, lg) == True{} : Bool},
  +hs: {Lg.splitStart(ot, x, st, p, g, t, lg) == True{} : Bool})
  -> {Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st)))), Bool.and(Lg.vIn(p, 0n, st, st, os2, lg), Lg.splitStart(os2, x, st, p, g, t, lg))) == True{} : Bool}:
  +r1 = Lemma.and_true_right_side(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2)))), hh)
  +r2 = Lemma.and_true_right_side(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2))), r1)
  +r3 = Lemma.and_true_right_side(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2)), r2)
  +eo = PW.opens_eq_sound(ot, os2, Lemma.and_true_right_side(Nat.is_eq(st, i2), Lg.opensEq(ot, os2), r3))
  Lemma.and_true_intro(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st)))), Bool.and(Lg.vIn(p, 0n, st, st, os2, lg), Lg.splitStart(os2, x, st, p, g, t, lg)),
    Lemma.and_true_intro(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st))),
      eq_flip(p, q2, Lemma.and_true_left(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2)))), hh)),
      Lemma.and_true_intro(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st)),
        eq_flip(0n, d2, Lemma.and_true_left(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2))), r1)),
        Lemma.and_true_intro(Nat.is_eq(k2, st), Nat.is_eq(i2, st),
          eq_flip(st, k2, Lemma.and_true_left(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2)), r2)),
          eq_flip(st, i2, Lemma.and_true_left(Nat.is_eq(st, i2), Lg.opensEq(ot, os2), r3))))),
    Lemma.and_true_intro(Lg.vIn(p, 0n, st, st, os2, lg), Lg.splitStart(os2, x, st, p, g, t, lg),
      {(%eo : {Lg.vIn(p, 0n, st, st, _, lg) == True{} : Bool} hvl) : {Lg.vIn(p, 0n, st, st, os2, lg) == True{} : Bool}},
      {(%eo : {Lg.splitStart(_, x, st, p, g, t, lg) == True{} : Bool} hs) : {Lg.splitStart(os2, x, st, p, g, t, lg) == True{} : Bool}}))

def sf_pick(+p: Nat, +st: Nat, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>, +ot: +List<Lg.OpenI>, +x: Nat, +g: +List<Core.Production>, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +hvl: {Lg.vIn(p, 0n, st, st, ot, lg) == True{} : Bool},
  +hs: {Lg.splitStart(ot, x, st, p, g, t, lg) == True{} : Bool},
  cases: Either<{Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2))))) == True{} : Bool}, {Lg.vIn(p, 0n, st, st, ot, rest) == True{} : Bool}>,
  later: {Lg.vIn(p, 0n, st, st, ot, rest) == True{} : Bool} -> {Lg.splitFrom(rest, x, st, p, g, t, lg) == True{} : Bool})
  -> {Lg.splitFrom(Lg.V{q2, d2, k2, i2, os2} <> rest, x, st, p, g, t, lg) == True{} : Bool}:
  match cases:
    case Inl{+hh}:
      +hd = {Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st)))), Bool.and(Lg.vIn(p, 0n, st, st, os2, lg), Lg.splitStart(os2, x, st, p, g, t, lg))) : Bool}
      Lemma.or_true_left_intro(hd, Lg.splitFrom(rest, x, st, p, g, t, lg), sf_head(p, st, q2, d2, k2, i2, os2, ot, x, g, t, lg, hh, hvl, hs))
    case Inr{+m}:
      +hd = {Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, st), Nat.is_eq(i2, st)))), Bool.and(Lg.vIn(p, 0n, st, st, os2, lg), Lg.splitStart(os2, x, st, p, g, t, lg))) : Bool}
      Lemma.or_true_right_intro(hd, Lg.splitFrom(rest, x, st, p, g, t, lg), later(m))

# A visited start of a split run, under a stack that the split registered, is a split's start.
law sf_of_vin:
  for evs: +List<Lg.Ev>
  for +x: Nat
  for +st: Nat
  for +p: Nat
  for +g: +List<Core.Production>
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +ot: +List<Lg.OpenI>
  for +hv: {Lg.vIn(p, 0n, st, st, ot, evs) == True{} : Bool}
  for +hvl: {Lg.vIn(p, 0n, st, st, ot, lg) == True{} : Bool}
  for +hs: {Lg.splitStart(ot, x, st, p, g, t, lg) == True{} : Bool}
  {Lg.splitFrom(evs, x, st, p, g, t, lg) == True{} : Bool}

def sf_of_vin(evs, x, st, p, g, t, lg, ot, hv, hvl, hs):
  match evs:
    case Nil{}:
      Empty.absurd({Lg.splitFrom([], x, st, p, g, t, lg) == True{} : Bool}, Lemma.false_is_not_true(hv))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      sf_pick(p, st, q2, d2, k2, i2, os2, rest, ot, x, g, t, lg, hvl, hs,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(st, k2), Bool.and(Nat.is_eq(st, i2), Lg.opensEq(ot, os2))))), Lg.vIn(p, 0n, st, st, ot, rest), hv),
        m => sf_of_vin(rest, x, st, p, g, t, lg, ot, m, hvl, hs))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      sf_of_vin(rest, x, st, p, g, t, lg, ot, hv, hvl, hs)

def splitsAllK(os: +List<Lg.OpenI>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +t: Gll.GState, +lg: +List<Lg.Ev>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lg.OpenI{+x, +st, e, id}, rest}:
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
      Bool.and(Bool.or(Check.allSeen(ds, t), Lg.splitOk(Lz.onlyOne(ds), x, st, g, t, lg)), splitsAllK(rest, pred, g, input, t, lg))

def addk_ok(b: Bool, +x: Nat, +st: Nat, +cs: +List<Gll.CKey>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +hc: {Lg.clustersOk(cs, pred, g, input, t, lg) == True{} : Bool},
  +hh: {Bool.or(Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st), t), Lg.splitOk(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), x, st, g, t, lg)) == True{} : Bool})
  -> {Lg.clustersOk(View.addKey(b, Gll.CKey{x, st}, cs), pred, g, input, t, lg) == True{} : Bool}:
  match b:
    case True{}:
      hc
    case False{}:
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
      Lemma.and_true_intro(Bool.or(Check.allSeen(ds, t), Lg.splitOk(Lz.onlyOne(ds), x, st, g, t, lg)), Lg.clustersOk(cs, pred, g, input, t, lg), hh, hc)

law cok_up:
  for os: +List<Lg.OpenI>
  for +cs: +List<Gll.CKey>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hc: {Lg.clustersOk(cs, pred, g, input, t, lg) == True{} : Bool}
  for +hs: {splitsAllK(os, pred, g, input, t, lg) == True{} : Bool}
  {Lg.clustersOk(St.keysUp(Lg.erase(os), cs), pred, g, input, t, lg) == True{} : Bool}

def cok_up(os, cs, pred, g, input, t, lg, hc, hs):
  match os:
    case Nil{}:
      hc
    case Con{Lg.OpenI{+x, +st, +e, +id}, +r}:
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
      +hd = {Bool.or(Check.allSeen(ds, t), Lg.splitOk(Lz.onlyOne(ds), x, st, g, t, lg)) : Bool}
      cok_up(r, View.addKey(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs), pred, g, input, t, lg,
        addk_ok(Gll.keyIn(Gll.CKey{x, st}, cs), x, st, cs, pred, g, input, t, lg, hc, Lemma.and_true_left(hd, splitsAllK(r, pred, g, input, t, lg), hs)),
        Lemma.and_true_right_side(hd, splitsAllK(r, pred, g, input, t, lg), hs))

law cs_up:
  for os: +List<Lz.Open>
  for s: Gll.GState
  {Check.clustersOf(Lz.openUp(os, s)) == St.keysUp(os, Check.clustersOf(s)) : +List<Gll.CKey>}

def cs_up(os, s):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      %Equal.sym(Gll.GState, Lz.openUp(os, Gll.GState{seen, todo, cs, rs, ps, ys}), Gll.GState{seen, todo, St.keysUp(os, cs), St.retsUp(os, rs), ps, ys}, St.openup_shape(os, seen, todo, cs, rs, ps, ys)) : {Check.clustersOf(_) == St.keysUp(os, cs) : +List<Gll.CKey>}
      {==}

law reg_lg:
  for os: +List<Lg.OpenI>
  for +t: Gll.GState
  for +h: {St.regAll(Lg.erase(os), Check.returnsOf(t)) == True{} : Bool}
  {Lg.opensReg(os, t) == True{} : Bool}

def reg_lg(os, t, h):
  match os:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x, +st, +e, +id}, +r}:
      Lemma.and_true_intro(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), Lg.opensReg(r, t), Lemma.and_true_left(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), St.regAll(Lg.erase(r), Check.returnsOf(t)), h),
        reg_lg(r, t, Lemma.and_true_right_side(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), St.regAll(Lg.erase(r), Check.returnsOf(t)), h)))

def split1(m: Maybe<&2, Nat>, +ds: +List<Gll.Desc>, +x: Nat, +st: Nat, +e: Gll.Edge, +id: Nat, +r: +List<Lg.OpenI>, +g: +List<Core.Production>, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +hret: {Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)) == True{} : Bool},
  +h: {occStart(m, g, st, Lg.OpenI{x, st, e, id} <> r, lg, lg) == True{} : Bool})
  -> {Bool.or(Check.allSeen(ds, t), Lg.splitOk(m, x, st, g, t, lg)) == True{} : Bool}:
  match m:
    case Some{+p}:
      +ot = {Lg.OpenI{x, st, e, id} <> r : +List<Lg.OpenI>}
      +hv = Lemma.and_true_left(Lg.vIn(p, 0n, st, st, ot, lg), Bool.not(Lg.endsUnder(p, g, st, ot, lg)), h)
      +hn = Lemma.and_true_right_side(Lg.vIn(p, 0n, st, st, ot, lg), Bool.not(Lg.endsUnder(p, g, st, ot, lg)), h)
      +hss = Lemma.and_true_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(st, st)), Bool.and(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), Bool.not(Lg.endsUnder(p, g, st, ot, lg))),
        Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(st, st), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(st)),
        Lemma.and_true_intro(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), Bool.not(Lg.endsUnder(p, g, st, ot, lg)), hret, hn))
      Lemma.or_true_right_intro(Check.allSeen(ds, t), Lg.splitOk(Some{p}, x, st, g, t, lg), sf_of_vin(lg, x, st, p, g, t, lg, ot, hv, hv, hss))
    case None{}:
      Empty.absurd({Bool.or(Check.allSeen(ds, t), Lg.splitOk(None{}, x, st, g, t, lg)) == True{} : Bool}, Lemma.false_is_not_true(h))

# Every call open at a split started its one production, did not end, and is registered now.
law split_of_occ:
  for os: +List<Lg.OpenI>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +q0: Nat
  for +d0: Nat
  for +k0: Nat
  for +i0: Nat
  for +t: +List<Lg.OpenI>
  for +ne: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q0), d0)) == False{} : Bool}
  for +su: Gll.GState
  for +hr: {St.regAll(Lg.erase(os), Check.returnsOf(su)) == True{} : Bool}
  for o: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q0, d0, k0, i0, t} <> lg)
  {splitsAllK(os, pred, g, input, su, Lg.V{q0, d0, k0, i0, t} <> lg) == True{} : Bool}

def split_of_occ(os, q, k, i, nid, pred, g, input, s, lg, q0, d0, k0, i0, t, ne, su, hr, o):
  match os:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      match o:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
          +l1 = {Lg.V{q0, d0, k0, i0, t} <> lg : +List<Lg.Ev>}
          +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
          +hret = Lemma.and_true_left(Check.retIn(Gll.CKey{x, st}, Gll.Edge{cq, cd, ck}, Check.returnsOf(su)), St.regAll(Lg.erase(r), Check.returnsOf(su)), hr)
          +sc = start_cur(Lz.onlyOne(ds), g, st, ot, lg, l1, q0, d0, k0, i0, t, +p => ef_ne(p, g, st, ot, q0, d0, k0, t, ne), a4)
          Lemma.and_true_intro(Bool.or(Check.allSeen(ds, su), Lg.splitOk(Lz.onlyOne(ds), x, st, g, su, l1)), splitsAllK(r, pred, g, input, su, l1),
            split1(Lz.onlyOne(ds), ds, x, st, Gll.Edge{cq, cd, ck}, id, r, g, su, l1, hret, sc),
            split_of_occ(r, cq, ck, i, nid, pred, g, input, s, lg, q0, d0, k0, i0, t, ne, su, Lemma.and_true_right_side(Check.retIn(Gll.CKey{x, st}, Gll.Edge{cq, cd, ck}, Check.returnsOf(su)), St.regAll(Lg.erase(r), Check.returnsOf(su)), hr), a11))

def ne_nt(+g: +List<Core.Production>, +q: Nat, +d: Nat, +x: Nat, +need: Core.Need,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}) -> {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q), d)) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), d), Some{Core.Nonterminal{x, need}}, e) : {Lg.isNoneSym(_) == False{} : Bool}
  {==}

def edge_b(+g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool}) -> {Run.edgeBound(Gll.Edge{q, d, k}, g, input) == True{} : Bool}:
  Lemma.and_true_intro(Nat.is_le(1n+q, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_le(k, List.length(&2, Nat, input))), h13,
    Lemma.and_true_intro(Nat.is_le(1n+d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_le(k, List.length(&2, Nat, input)), R.nth_lt(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, e), h14))

def call_d(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +x: Nat, +need: Core.Need, +su: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +gru: {Run.grows(s, su) == True{} : Bool}, +stu: {Run.subDescs(Run.todoOf(s), Run.todoOf(su)) == True{} : Bool},
  +nqu: {Run.newQueued(Check.seenOf(su), Check.seenOf(s), Run.todoOf(su)) == True{} : Bool},
  +hregs: {St.regAll(Lg.erase(os), Check.returnsOf(su)) == True{} : Bool},
  opc: St.CallSt(pred, g, input, su, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, su), x, i, q, d, k, Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool})
  -> Bnd(pred, g, input, root, ss, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, su), Lg.V{q, d, k, i, os} <> lg, nid):
  match opc:
    case ((p3, (+postC, (+grc, (+stc, nqc)))), hcl):
      +s2 = {Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, su) : Gll.GState}
      +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      +gr = R.grows_trans(s, su, s2, gru, grc)
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +nt = {Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}
      +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, l1) : Bool}
      +so = {Lg.stpOk(g, x, q, d, k, i, os, s2, l1) : Bool}
      +hr = rule_to(pred, g, input, it, nt, e, q, d, k, i, os, s2, l1, Lemma.or_true_left_intro(Lg.realOk(x, q, d, k, i, s2), Bool.or(fo, so), postC))
      +hsr = srule_to(pred, g, input, it, nt, e, q, d, k, i, os, s2, l1,
        implies_t(Bool.and(Bool.not(fo), Bool.not(so)), Lg.opensReg(os, s2), LR.regs_grow(os, su, s2, grc, reg_lg(os, su, hregs))))
      (p3, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, os, s2, l1), Lg.itemsOk(lg, pred, g, input, s2, l1), hr, LR.items_grow(lg, pred, g, input, s, s2, l1, gr, h2)),
        (pend_ops(Check.seenOf(s2), Check.seenOf(su), Run.todoOf(su), Run.todoOf(s2), l1, stc, nqc, pend_ops(Check.seenOf(su), Check.seenOf(s), Run.todoOf(s), Run.todoOf(su), l1, stu, nqu, h3)),
         (hcl, (h5, (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, os, s2, l1), Lg.splitsOk(lg, pred, g, input, s2, l1), hsr, LR.splits_grow(lg, pred, g, input, s, s2, l1, gr, h6)),
           (LR.s78_grow(lg, pred, g, input, s, s2, l1, gr, h7), (stamps_in_cons(ss, lg, Lg.V{q, d, k, i, os}, h8),
             (Lemma.and_true_intro(stackLt(os, nid), idsLt(lg, nid), h12, h9), (closed_nil(lg, os, h10), R.key_grow(s, s2, root, gr, h11)))))))))))

def call_c(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +x: Nat, +need: Core.Need,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  opup: St.OpenSt(Lg.erase(os), g, input, s),
  +kt: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, St.keysUp(Lg.erase(os), Check.clustersOf(s))) == True{} : Bool},
  o16: OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool})
  -> Bnd(pred, g, input, root, ss, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(Lg.erase(os), s)), Lg.V{q, d, k, i, os} <> lg, nid):
  match opup:
    case (pu, (+postU, (+gru, (+stu, nqu)))):
      +su = {Lz.openUp(Lg.erase(os), s) : Gll.GState}
      +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      +u = {St.keysUp(Lg.erase(os), Check.clustersOf(s)) : +List<Gll.CKey>}
      +ecu = cs_up(Lg.erase(os), s)
      +hregs = Lemma.and_true_right_side(St.keysAll(Lg.erase(os), Check.clustersOf(su)), St.regAll(Lg.erase(os), Check.returnsOf(su)), postU)
      +spl = split_of_occ(os, q, k, i, nid, pred, g, input, s, lg, q, d, k, i, os, ne_nt(g, q, d, x, need, e), su, hregs, o16)
      +hcu = St.cok_to(pred, g, input, su, l1, Check.clustersOf(su), u, ecu,
        cok_up(os, Check.clustersOf(s), pred, g, input, su, l1, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, su, l1, gru, h4), spl))
      call_d(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, su, e, gru, stu, nqu, hregs,
        St.call_ok(pred, g, input, x, i, q, d, k, su, l1, R.key_moved(Gll.CKey{Gll.lhsOf(g, q), k}, Check.clustersOf(su), u, ecu, kt), edge_b(g, input, q, d, k, x, need, e, h13, h14), h15, hcu, pu),
        h2, h3, h5, h6, h7, h8, h9, h10, h11, h12)

def call_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +x: Nat, +need: Core.Need,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  p1: St.SInv(g, input, s),
  pre: ExitPre(os, g, input, Check.clustersOf(s), St.keysUp(Lg.erase(os), Check.clustersOf(s)), q, k) & OccT(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, os} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, os) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(os, nid) == True{} : Bool},
  +h13: {Nat.is_le(1n+q, List.length(&2, Core.Production, g)) == True{} : Bool},
  +h14: {Nat.is_le(k, List.length(&2, Nat, input)) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool})
  -> Bnd(pred, g, input, root, ss, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(Lg.erase(os), s)), Lg.V{q, d, k, i, os} <> lg, nid):
  match pre:
    case ((+fk, (+ob, (+ck, kt))), o16):
      call_c(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, e, St.openup_ok(Lg.erase(os), g, input, s, fk, ck, ob, p1), kt, o16,
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15)

# A call by GLL: the open path becomes clusters with return edges, then x is called at i.
law exit_call:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +x: Nat
  for +need: Core.Need
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}
  for iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)
  Bnd(pred, g, input, root, ss, Gll.call(pred, g, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(Lg.erase(os), s)), Lg.V{q, d, k, i, os} <> lg, nid)

def exit_call(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, e, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      +u = {St.keysUp(Lg.erase(os), Check.clustersOf(s)) : +List<Gll.CKey>}
      call_b(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, e, p1,
        occ_pre(os, q, k, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, os} <> lg, u, St.ku_sub(Lg.erase(os), Check.clustersOf(s)), St.ku_all(Lg.erase(os), Check.clustersOf(s)), h16),
        h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15)

# ======== THE END OF A CALL IN PLACE (POP) ========

def prule_none(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>}) -> {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), d), None{}, e) : {Lg.pinRule(_, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}
  {==}

def le_to(+a: Nat, +b: Nat, +c: Nat, +e: {b == c : Nat}, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  h

law allat_of:
  for lg: +List<Lg.Ev>
  for +ot: +List<Lg.OpenI>
  for +st: Nat
  for +i: Nat
  for +heq: {Nat.is_eq(st, i) == True{} : Bool}
  for +h: {allIn(lg, ot, st, i) == True{} : Bool}
  {Lg.allAt(lg, st, ot) == True{} : Bool}

def allat_of(lg, ot, st, i, heq, h):
  match lg:
    case Nil{}:
      {==}
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +ei = Equal.sym(Nat, st, i, Lemma.nat_eq_sound(st, i, heq))
      LR.and_mono(Lg.implies(Lg.isTail(ot, os2), Bool.and(Nat.is_le(st, i2), Nat.is_le(i2, i))), allIn(rest, ot, st, i),
        Lg.implies(Lg.isTail(ot, os2), Nat.is_eq(i2, st)), Lg.allAt(rest, st, ot), h,
        a => LR.implies_mono(Lg.isTail(ot, os2), Bool.and(Nat.is_le(st, i2), Nat.is_le(i2, i)), Nat.is_eq(i2, st), a,
          +b => le_antisym(i2, st, le_to(i2, i, st, ei, Lemma.and_true_right_side(Nat.is_le(st, i2), Nat.is_le(i2, i), b)), Lemma.and_true_left(Nat.is_le(st, i2), Nat.is_le(i2, i), b))),
        r => allat_of(rest, ot, st, i, heq, r))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      allat_of(rest, ot, st, i, heq, h)

def st_start(m: Maybe<&2, Nat>, +x: Nat, +st: Nat, +e: Gll.Edge, +id: Nat, +r: +List<Lg.OpenI>, +g: +List<Core.Production>, +lg: +List<Lg.Ev>, +l1: +List<Lg.Ev>, +lx: +List<Lg.Ev>,
  hvx: @+p: Nat -> {Lg.vIn(p, 0n, st, st, Lg.OpenI{x, st, e, id} <> r, l1) == True{} : Bool} -> {Lg.vIn(p, 0n, st, st, Lg.OpenI{x, st, e, id} <> r, lx) == True{} : Bool},
  +h: {occStart(m, g, st, Lg.OpenI{x, st, e, id} <> r, lg, l1) == True{} : Bool}) -> {Lg.stampStart(m, x, st, Lg.OpenI{x, st, e, id} <> r, lx) == True{} : Bool}:
  match m:
    case Some{+p}:
      +ot = {Lg.OpenI{x, st, e, id} <> r : +List<Lg.OpenI>}
      Lemma.and_true_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(st, st)), Lg.vIn(p, 0n, st, st, ot, lx),
        Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(st, st), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(st)),
        hvx(p, Lemma.and_true_left(Lg.vIn(p, 0n, st, st, ot, l1), Bool.not(Lg.endsUnder(p, g, st, ot, lg)), h)))
    case None{}:
      Empty.absurd({Lg.stampStart(None{}, x, st, Lg.OpenI{x, st, e, id} <> r, lx) == True{} : Bool}, Lemma.false_is_not_true(h))

def sin_head(+x: Nat, +st: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>) -> {Lg.sIn(x, st, Lg.S{x, st, os} <> lg) == True{} : Bool}:
  Lemma.or_true_left_intro(Bool.and(Nat.is_eq(x, x), Nat.is_eq(st, st)), Lg.sIn(x, st, lg), Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(st, st), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(st)))

def end_rule_f(+g: +List<Core.Production>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +pred: Gll.Pred, +input: +List<Nat>, +s1: Gll.GState, +lx: +List<Lg.Ev>,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +pe: {Check.emptyOk(d, q, k, i, s1) == True{} : Bool},
  +eok: {Gll.needHolds(Gll.needAt(g, cq, cd), st, i) == False{} : Bool})
  -> {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, s1, lx) == True{} : Bool}:
  rule_to(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), None{}, e, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, s1, lx,
    Lemma.and_true_intro(Check.emptyOk(d, q, k, i, s1), Lg.endRule(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, g, q, k, i, s1, lx), pe,
      implies_f(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s1), Lg.vIn(cq, 1n+cd, ck, i, r, lx)), eok)))

# The pop's path dies (its need fails): the run ends, with the stamp if it ended where it began.
def popf_b(b: Bool, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +s1: Gll.GState,
  +eb: {Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)) == b : Bool},
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +eok: {Gll.needHolds(Gll.needAt(g, cq, cd), st, i) == False{} : Bool},
  p2: St.SInv(g, input, s1),
  +pe: {Check.emptyOk(d, q, k, i, s1) == True{} : Bool},
  +gr1: {Run.grows(s, s1) == True{} : Bool}, +st1: {Run.subDescs(Run.todoOf(s), Run.todoOf(s1)) == True{} : Bool},
  +nq1: {Run.newQueued(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s1)) == True{} : Bool},
  +ec1: {Check.clustersOf(s1) == Check.clustersOf(s) : +List<Gll.CKey>},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool})
  -> Bnd(pred, g, input, root, Lz.stampIf(b, x, st, ss), s1, Lg.stampEv(b, x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid):
  match b:
    case True{}:
      +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
      +cur = {Lg.V{q, d, k, i, ot} : Lg.Ev}
      +l1 = {cur <> lg : +List<Lg.Ev>}
      +sv = {Lg.S{x, st, ot} : Lg.Ev}
      +l2 = {sv <> l1 : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +heq = Lemma.and_true_right_side(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i), eb)
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
      +hcl = Lemma.and_true_intro(Bool.not(Lg.isTail(ot, r)), LR.stampsClosed(lg, r), not_of_false(Lg.isTail(ot, r), fresh_tail(r, x, st, Gll.Edge{cq, cd, ck}, id, r, a9)), closed_pop(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id}, r, h10))
      +allc = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, ot), Nat.is_eq(i, st)), Lg.allAt(lg, st, ot), implies_t(Lg.isTail(ot, ot), Nat.is_eq(i, st), eq_flip(st, i, heq)), allat_of(lg, ot, st, i, heq, a6))
      +pinc = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, ot), Lg.pinRule(it, pred, g, input, q, d, k, i, ot, s1, l2)), Lg.pinAll(lg, ot, pred, g, input, s1, l2),
        implies_t(Lg.isTail(ot, ot), Lg.pinRule(it, pred, g, input, q, d, k, i, ot, s1, l2), prule_none(pred, g, input, q, d, k, i, ot, s1, l2, e)),
        LR.pinall_grow(lg, ot, pred, g, input, s, s1, l2, gr1, LR.pinall_ref(lg, ot, sv, pred, g, input, s, l1, a7)))
      +sst = st_start(Lz.onlyOne(ds), x, st, Gll.Edge{cq, cd, ck}, id, r, g, lg, l1, l2, +p => +v => LR.vIn_cons(sv, p, 0n, st, st, ot, l1, v), a4)
      (p2, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, ot, s1, l2), Lg.itemsOk(lg, pred, g, input, s1, l2),
              end_rule_f(g, q, d, k, i, x, st, cq, cd, ck, id, r, pred, input, s1, l2, e, pe, eok), LR.items_grow(lg, pred, g, input, s, s1, l2, gr1, LR.items_pre(lg, sv, pred, g, input, s, l1, h2))),
        (pend_ops(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s1), l2, st1, nq1, pend_cons(Check.seenOf(s), Run.todoOf(s), l1, sv, h3)),
         (St.cok_to(pred, g, input, s1, l2, Check.clustersOf(s1), Check.clustersOf(s), ec1, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s1, l2, gr1, LR.clusters_preS(Check.clustersOf(s), pred, g, input, s, l1, x, st, ot, h4))),
          (Lemma.and_true_intro(Lg.allAt(l2, st, ot), Lg.stampsOk(l1, l2), allc, LR.stamps_preS(lg, l1, x, st, ot, h5)),
           (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, ot, s1, l2), Lg.splitsOk(lg, pred, g, input, s1, l2),
              srule_to(pred, g, input, it, None{}, e, q, d, k, i, ot, s1, l2, {==}), LR.splits_grow(lg, pred, g, input, s, s1, l2, gr1, LR.splits_pre(lg, sv, pred, g, input, s, l1, h6))),
            (Lemma.and_true_intro(Bool.and(Lg.pinAll(l2, ot, pred, g, input, s1, l2), Lg.stampStart(Lz.onlyOne(ds), x, st, ot, l2)), Lg.stamps78(l1, pred, g, input, s1, l2),
               Lemma.and_true_intro(Lg.pinAll(l2, ot, pred, g, input, s1, l2), Lg.stampStart(Lz.onlyOne(ds), x, st, ot, l2), pinc, sst),
               LR.s78_grow(lg, pred, g, input, s, s1, l2, gr1, LR.s78_preS(lg, pred, g, input, s, l1, x, st, ot, h7))),
             (Lemma.and_true_intro(Lg.sIn(x, st, l2), stampsIn(ss, l2), sin_head(x, st, ot, l1), stamps_in_cons(ss, l1, sv, stamps_in_cons(ss, lg, cur, h8))),
              (Lemma.and_true_intro(stackLt(ot, nid), idsLt(l1, nid), h12, Lemma.and_true_intro(stackLt(ot, nid), idsLt(lg, nid), h12, h9)),
               (closed_nil(l2, r, hcl), R.key_grow(s, s1, root, gr1, h11)))))))))))
    case False{}:
      +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
      +cur = {Lg.V{q, d, k, i, ot} : Lg.Ev}
      +l1 = {cur <> lg : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      (p2, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, ot, s1, l1), Lg.itemsOk(lg, pred, g, input, s1, l1),
              end_rule_f(g, q, d, k, i, x, st, cq, cd, ck, id, r, pred, input, s1, l1, e, pe, eok), LR.items_grow(lg, pred, g, input, s, s1, l1, gr1, h2)),
        (pend_ops(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s1), l1, st1, nq1, h3),
         (St.cok_to(pred, g, input, s1, l1, Check.clustersOf(s1), Check.clustersOf(s), ec1, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s1, l1, gr1, h4)),
          (h5,
           (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, ot, s1, l1), Lg.splitsOk(lg, pred, g, input, s1, l1),
              srule_to(pred, g, input, it, None{}, e, q, d, k, i, ot, s1, l1, {==}), LR.splits_grow(lg, pred, g, input, s, s1, l1, gr1, h6)),
            (LR.s78_grow(lg, pred, g, input, s, s1, l1, gr1, h7),
             (stamps_in_cons(ss, lg, cur, h8),
              (Lemma.and_true_intro(stackLt(ot, nid), idsLt(lg, nid), h12, h9),
               (closed_nil(lg, ot, h10), R.key_grow(s, s1, root, gr1, h11)))))))))))

def end_rule_t(+g: +List<Core.Production>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +pred: Gll.Pred, +input: +List<Nat>, +s1: Gll.GState, +s2: Gll.GState, +lx: +List<Lg.Ev>,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +gr2: {Run.grows(s1, s2) == True{} : Bool},
  +pe: {Check.emptyOk(d, q, k, i, s1) == True{} : Bool},
  +py: {Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s2) == True{} : Bool})
  -> {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, s2, Lg.V{cq, 1n+cd, ck, i, r} <> lx) == True{} : Bool}:
  +l3 = {Lg.V{cq, 1n+cd, ck, i, r} <> lx : +List<Lg.Ev>}
  rule_to(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), None{}, e, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, s2, l3,
    Lemma.and_true_intro(Check.emptyOk(d, q, k, i, s2), Lg.endRule(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, g, q, k, i, s2, l3), LR.empty_grow(d, q, k, i, s1, s2, gr2, pe),
      implies_t(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s2), Lg.vIn(cq, 1n+cd, ck, i, r, l3)),
        Lemma.and_true_intro(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s2), Lg.vIn(cq, 1n+cd, ck, i, r, l3), py, vin_here(cq, 1n+cd, ck, i, r, lx)))))

# The pop's path goes on: the caller's next item, on the stack below, after the step.
def popt_b(b: Bool, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, +s1: Gll.GState, +s2: Gll.GState,
  +eb: {Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)) == b : Bool},
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  p3: St.SInv(g, input, s2),
  +py: {Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s2) == True{} : Bool},
  +pe: {Check.emptyOk(d, q, k, i, s1) == True{} : Bool},
  +gr1: {Run.grows(s, s1) == True{} : Bool}, +st1: {Run.subDescs(Run.todoOf(s), Run.todoOf(s1)) == True{} : Bool},
  +nq1: {Run.newQueued(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s1)) == True{} : Bool},
  +gr2: {Run.grows(s1, s2) == True{} : Bool}, +st2: {Run.subDescs(Run.todoOf(s1), Run.todoOf(s2)) == True{} : Bool},
  +nq2: {Run.newQueued(Check.seenOf(s2), Check.seenOf(s1), Run.todoOf(s2)) == True{} : Bool},
  +ec: {Check.clustersOf(s2) == Check.clustersOf(s) : +List<Gll.CKey>},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  +hf: {LR.headFree(r, Check.clustersOf(s)) == True{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool},
  o11: OccT(r, cq, ck, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg))
  -> Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(b, x, st, ss), Lg.stampEv(b, x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, s2):
  match b:
    case True{}:
      +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
      +cur = {Lg.V{q, d, k, i, ot} : Lg.Ev}
      +l1 = {cur <> lg : +List<Lg.Ev>}
      +sv = {Lg.S{x, st, ot} : Lg.Ev}
      +l2 = {sv <> l1 : +List<Lg.Ev>}
      +nx = {Lg.V{cq, 1n+cd, ck, i, r} : Lg.Ev}
      +l3 = {nx <> l2 : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +it2 = {Gll.nthSym(Core.rhsOf(g, cq), 1n+cd) : Maybe<&2, Core.Sym>}
      +gr = R.grows_trans(s, s1, s2, gr1, gr2)
      +heq = Lemma.and_true_right_side(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i), eb)
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st) : +List<Gll.Desc>}
      +ft = fresh_tail(r, x, st, Gll.Edge{cq, cd, ck}, id, r, a9)
      +cp = closed_pop(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id}, r, h10)
      +hcl = Lemma.and_true_intro(Bool.not(Lg.isTail(ot, r)), LR.stampsClosed(lg, r), not_of_false(Lg.isTail(ot, r), ft), cp)
      +allc = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, ot), Nat.is_eq(i, st)), Lg.allAt(lg, st, ot), implies_t(Lg.isTail(ot, ot), Nat.is_eq(i, st), eq_flip(st, i, heq)), allat_of(lg, ot, st, i, heq, a6))
      +pinc = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, ot), Lg.pinRule(it, pred, g, input, q, d, k, i, ot, s2, l3)), Lg.pinAll(lg, ot, pred, g, input, s2, l3),
        implies_t(Lg.isTail(ot, ot), Lg.pinRule(it, pred, g, input, q, d, k, i, ot, s2, l3), prule_none(pred, g, input, q, d, k, i, ot, s2, l3, e)),
        LR.pinall_grow(lg, ot, pred, g, input, s, s2, l3, gr, LR.pinall_ref(lg, ot, nx, pred, g, input, s, l2, LR.pinall_ref(lg, ot, sv, pred, g, input, s, l1, a7))))
      +pin3 = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, r), Lg.pinRule(it2, pred, g, input, cq, 1n+cd, ck, i, r, s2, l3)), Lg.pinAll(l2, ot, pred, g, input, s2, l3),
        implies_f(Lg.isTail(ot, r), Lg.pinRule(it2, pred, g, input, cq, 1n+cd, ck, i, r, s2, l3), ft), pinc)
      +all3 = Lemma.and_true_intro(Lg.implies(Lg.isTail(ot, r), Nat.is_eq(i, st)), Lg.allAt(l2, st, ot), implies_f(Lg.isTail(ot, r), Nat.is_eq(i, st), ft), allc)
      +sst = st_start(Lz.onlyOne(ds), x, st, Gll.Edge{cq, cd, ck}, id, r, g, lg, l1, l3, +p => +v => LR.vIn_cons(nx, p, 0n, st, st, ot, l2, LR.vIn_cons(sv, p, 0n, st, st, ot, l1, v)), a4)
      o16 = occ_misc(r, cq, ck, i, i, nid, nid, pred, g, input, s, s2, l2, l3, Lemma.le_refl(i), Lemma.le_refl(nid), gr, ec,
        occ_S(r, cq, ck, i, nid, pred, g, input, s, l1, l3, x, st, ot,
          occ_cur_end(r, cq, ck, i, nid, pred, g, input, s, lg, l3, q, d, k, x, st, Gll.Edge{cq, cd, ck}, id, r, a9, prule_none(pred, g, input, q, d, k, i, ot, s, l3, e),
            occ_F(r, cq, ck, i, nid, pred, g, input, s, lg, l2, nx, occ_F(r, cq, ck, i, nid, pred, g, input, s, lg, l1, sv, o11)))))
      (p3, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, ot, s2, l3), Lg.itemsOk(lg, pred, g, input, s2, l3),
              end_rule_t(g, q, d, k, i, x, st, cq, cd, ck, id, r, pred, input, s1, s2, l2, e, gr2, pe, py),
              LR.items_grow(lg, pred, g, input, s, s2, l3, gr, LR.items_pre(lg, nx, pred, g, input, s, l2, LR.items_pre(lg, sv, pred, g, input, s, l1, h2)))),
        (pend_ops(Check.seenOf(s2), Check.seenOf(s1), Run.todoOf(s1), Run.todoOf(s2), l3, st2, nq2,
           pend_ops(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s1), l3, st1, nq1, pend_cons(Check.seenOf(s), Run.todoOf(s), l2, nx, pend_cons(Check.seenOf(s), Run.todoOf(s), l1, sv, h3)))),
         (St.cok_to(pred, g, input, s2, l3, Check.clustersOf(s2), Check.clustersOf(s), ec, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s2, l3, gr,
            LR.clusters_preV(Check.clustersOf(s), pred, g, input, s, l2, cq, 1n+cd, ck, i, r, hk, hf, LR.clusters_preS(Check.clustersOf(s), pred, g, input, s, l1, x, st, ot, h4)))),
          (Lemma.and_true_intro(Lg.allAt(l3, st, ot), Lg.stampsOk(l1, l3), all3, LR.stamps_preV(lg, l2, cq, 1n+cd, ck, i, r, cp, LR.stamps_preS(lg, l1, x, st, ot, h5))),
           (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, ot, s2, l3), Lg.splitsOk(lg, pred, g, input, s2, l3),
              srule_to(pred, g, input, it, None{}, e, q, d, k, i, ot, s2, l3, {==}),
              LR.splits_grow(lg, pred, g, input, s, s2, l3, gr, LR.splits_pre(lg, nx, pred, g, input, s, l2, LR.splits_pre(lg, sv, pred, g, input, s, l1, h6)))),
            (Lemma.and_true_intro(Bool.and(Lg.pinAll(l3, ot, pred, g, input, s2, l3), Lg.stampStart(Lz.onlyOne(ds), x, st, ot, l3)), Lg.stamps78(l1, pred, g, input, s2, l3),
               Lemma.and_true_intro(Lg.pinAll(l3, ot, pred, g, input, s2, l3), Lg.stampStart(Lz.onlyOne(ds), x, st, ot, l3), pin3, sst),
               LR.s78_grow(lg, pred, g, input, s, s2, l3, gr, LR.s78_preV(lg, pred, g, input, s, l2, cq, 1n+cd, ck, i, r, cp, LR.s78_preS(lg, pred, g, input, s, l1, x, st, ot, h7)))),
             (Lemma.and_true_intro(Lg.sIn(x, st, l2), stampsIn(ss, l2), sin_head(x, st, ot, l1), stamps_in_cons(ss, l1, sv, stamps_in_cons(ss, lg, cur, h8))),
              (Lemma.and_true_intro(stackLt(ot, nid), idsLt(l1, nid), h12, Lemma.and_true_intro(stackLt(ot, nid), idsLt(lg, nid), h12, h9)),
               (hcl, (R.key_grow(s, s2, root, gr, h11),
                (Lemma.and_true_right_side(Nat.is_le(1n+id, nid), stackLt(r, nid), h12),
                 (Lemma.and_true_left(Nat.is_le(1n+cq, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input))), a10),
                  (Lemma.and_true_right_side(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input)),
                     Lemma.and_true_right_side(Nat.is_le(1n+cq, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input))), a10)),
                   (h15, o16)))))))))))))))
    case False{}:
      +ot = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r : +List<Lg.OpenI>}
      +cur = {Lg.V{q, d, k, i, ot} : Lg.Ev}
      +l1 = {cur <> lg : +List<Lg.Ev>}
      +nx = {Lg.V{cq, 1n+cd, ck, i, r} : Lg.Ev}
      +l3 = {nx <> l1 : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +gr = R.grows_trans(s, s1, s2, gr1, gr2)
      +cp = closed_pop(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id}, r, h10)
      o16 = occ_misc(r, cq, ck, i, i, nid, nid, pred, g, input, s, s2, l1, l3, Lemma.le_refl(i), Lemma.le_refl(nid), gr, ec,
        occ_cur_end(r, cq, ck, i, nid, pred, g, input, s, lg, l3, q, d, k, x, st, Gll.Edge{cq, cd, ck}, id, r, a9, prule_none(pred, g, input, q, d, k, i, ot, s, l3, e),
          occ_F(r, cq, ck, i, nid, pred, g, input, s, lg, l1, nx, o11)))
      (p3, (Lemma.and_true_intro(Lg.itemRule(it, pred, g, input, q, d, k, i, ot, s2, l3), Lg.itemsOk(lg, pred, g, input, s2, l3),
              end_rule_t(g, q, d, k, i, x, st, cq, cd, ck, id, r, pred, input, s1, s2, l1, e, gr2, pe, py),
              LR.items_grow(lg, pred, g, input, s, s2, l3, gr, LR.items_pre(lg, nx, pred, g, input, s, l1, h2))),
        (pend_ops(Check.seenOf(s2), Check.seenOf(s1), Run.todoOf(s1), Run.todoOf(s2), l3, st2, nq2,
           pend_ops(Check.seenOf(s1), Check.seenOf(s), Run.todoOf(s), Run.todoOf(s1), l3, st1, nq1, pend_cons(Check.seenOf(s), Run.todoOf(s), l1, nx, h3))),
         (St.cok_to(pred, g, input, s2, l3, Check.clustersOf(s2), Check.clustersOf(s), ec, LR.clusters_grow(Check.clustersOf(s), pred, g, input, s, s2, l3, gr,
            LR.clusters_preV(Check.clustersOf(s), pred, g, input, s, l1, cq, 1n+cd, ck, i, r, hk, hf, h4))),
          (LR.stamps_preV(lg, l1, cq, 1n+cd, ck, i, r, cp, h5),
           (Lemma.and_true_intro(Lg.splitRule(it, pred, g, input, q, d, k, i, ot, s2, l3), Lg.splitsOk(lg, pred, g, input, s2, l3),
              srule_to(pred, g, input, it, None{}, e, q, d, k, i, ot, s2, l3, {==}),
              LR.splits_grow(lg, pred, g, input, s, s2, l3, gr, LR.splits_pre(lg, nx, pred, g, input, s, l1, h6))),
            (LR.s78_grow(lg, pred, g, input, s, s2, l3, gr, LR.s78_preV(lg, pred, g, input, s, l1, cq, 1n+cd, ck, i, r, cp, h7)),
             (stamps_in_cons(ss, lg, cur, h8),
              (Lemma.and_true_intro(stackLt(ot, nid), idsLt(lg, nid), h12, h9),
               (cp, (R.key_grow(s, s2, root, gr, h11),
                (Lemma.and_true_right_side(Nat.is_le(1n+id, nid), stackLt(r, nid), h12),
                 (Lemma.and_true_left(Nat.is_le(1n+cq, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input))), a10),
                  (Lemma.and_true_right_side(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input)),
                     Lemma.and_true_right_side(Nat.is_le(1n+cq, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(1n+cd, List.length(&2, Core.Sym, Core.rhsOf(g, cq))), Nat.is_le(ck, List.length(&2, Nat, input))), a10)),
                   (h15, o16)))))))))))))))

def popt_w4(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  op2: St.StOut(g, input, Gll.emptyIf(d, q, k, i, s), Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)), Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)))),
  +pe: {Check.emptyOk(d, q, k, i, Gll.emptyIf(d, q, k, i, s)) == True{} : Bool},
  +gr1: {Run.grows(s, Gll.emptyIf(d, q, k, i, s)) == True{} : Bool}, +st1: {Run.subDescs(Run.todoOf(s), Run.todoOf(Gll.emptyIf(d, q, k, i, s))) == True{} : Bool},
  +nq1: {Run.newQueued(Check.seenOf(Gll.emptyIf(d, q, k, i, s)), Check.seenOf(s), Run.todoOf(Gll.emptyIf(d, q, k, i, s))) == True{} : Bool},
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  +hf: {LR.headFree(r, Check.clustersOf(s)) == True{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool},
  o11: OccT(r, cq, ck, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg))
  -> Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))):
  match op2:
    case (p3, (+py, (+gr2, (+st2, nq2)))):
      +ec = Equal.trans(+List<Gll.CKey>, Check.clustersOf(Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))), Check.clustersOf(Gll.emptyIf(d, q, k, i, s)), Check.clustersOf(s), step_cs(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)), empty_cs(d, q, k, i, s))
      popt_b(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, Gll.emptyIf(d, q, k, i, s), Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)), {==}, e, p3, py, pe, gr1, st1, nq1, gr2, st2, nq2, ec, hk, hf, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, a4, a6, a7, a9, a10, o11)

def popt_w3(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  op1: St.StOut(g, input, s, Gll.emptyIf(d, q, k, i, s), Check.emptyOk(d, q, k, i, Gll.emptyIf(d, q, k, i, s))),
  +hk: {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  +hf: {LR.headFree(r, Check.clustersOf(s)) == True{} : Bool},
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool},
  o11: OccT(r, cq, ck, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg))
  -> Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))):
  match op1:
    case (p2, (+pe, (+gr1, (+st1, nq1)))):
      popt_w4(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, St.step_ok(g, input, Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s), p2), pe, gr1, st1, nq1, hk, hf, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, a4, a6, a7, a9, a10, o11)

def popt_w2(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  rp: SInvParts(g, input, s),
  oh: {LR.headFree(r, Check.clustersOf(s)) == True{} : Bool} & OccT(r, cq, ck, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool})
  -> Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))):
  match rp:
    case (+hk, p1):
      match oh:
        case (+hf, o11):
          popt_w3(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, St.empty_ok(d, g, input, q, k, i, s, p1), hk, hf, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, a4, a6, a7, a9, a10, o11)

# The end of a call in place whose need holds: the run goes on at its caller's next item.
law pop_true:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +x: Nat
  for +st: Nat
  for +cq: Nat
  for +cd: Nat
  for +ck: Nat
  for +id: Nat
  for +r: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>}
  for iv: Inv(pred, g, input, root, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, ss, lg, nid, s)
  Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)))

def pop_true(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      match h16:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          popt_w2(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, sinv_rk(g, input, s, p1), occ_head(r, cq, ck, i, nid, pred, g, input, s, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg, a11), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, a4, a6, a7, a9, a10)

def popf_w2(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +eok: {Gll.needHolds(Gll.needAt(g, cq, cd), st, i) == False{} : Bool},
  op1: St.StOut(g, input, s, Gll.emptyIf(d, q, k, i, s), Check.emptyOk(d, q, k, i, Gll.emptyIf(d, q, k, i, s))),
  +h2: {Lg.itemsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h3: {pendOk(Check.seenOf(s), Run.todoOf(s), Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r) == True{} : Bool},
  +h11: {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool},
  +h12: {stackLt(Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, nid) == True{} : Bool},
  +h15: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +a4: {occStart(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, st), x, 0n, st)), g, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, lg, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a6: {allIn(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, st, i) == True{} : Bool},
  +a7: {Lg.pinAll(lg, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, pred, g, input, s, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg) == True{} : Bool},
  +a9: {stackLt(r, id) == True{} : Bool},
  +a10: {Run.edgeBound(Gll.Edge{cq, cd, ck}, g, input) == True{} : Bool})
  -> Bnd(pred, g, input, root, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Gll.emptyIf(d, q, k, i, s), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid):
  match op1:
    case (p2, (+pe, (+gr1, (+st1, nq1)))):
      popf_b(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, Gll.emptyIf(d, q, k, i, s), {==}, e, eok, p2, pe, gr1, st1, nq1, empty_cs(d, q, k, i, s), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, a4, a6, a7, a9)

# The end of a call in place whose need fails: the run ends.
law pop_false:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +x: Nat
  for +st: Nat
  for +cq: Nat
  for +cd: Nat
  for +ck: Nat
  for +id: Nat
  for +r: +List<Lg.OpenI>
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>}
  for +eok: {Gll.needHolds(Gll.needAt(g, cq, cd), st, i) == False{} : Bool}
  for iv: Inv(pred, g, input, root, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, ss, lg, nid, s)
  Bnd(pred, g, input, root, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Gll.emptyIf(d, q, k, i, s), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid)

def pop_false(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, eok, iv):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      match h16:
        case (+a1, (+a2, (+a3, (+a4, (+a5, (+a6, (+a7, (+a8, (+a9, (+a10, a11)))))))))):
          popf_w2(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, eok, St.empty_ok(d, g, input, q, k, i, s, p1), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, a4, a6, a7, a9, a10)


# ======== THE INLINE RUN ========

def inv_peek(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState, iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s))
  -> {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool} & {stampsIn(ss, lg) == True{} : Bool} & Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s):
  match iv:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, (+h11, (+h12, (+h13, (+h14, (+h15, h16))))))))))))))):
      (h15, (h8, {(p1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, (h11, (h12, (h13, (h14, (h15, h16))))))))))))))) : Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)}))

def tok_case(b: Bool, +f2: Nat, +t: Nat, +os: +List<Lg.OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Terminal{t}} : Maybe<&2, Core.Sym>},
  +eb: {Core.tokIs(Core.tokAt(input, i), t) == b : Bool},
  iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s),
  rec: {Core.tokIs(Core.tokAt(input, i), t) == True{} : Bool} -> Inv(pred, g, input, root, q, 1n+d, k, 1n+i, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s)) -> OkL(Lg.inlineL(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s)), pred, g, input, root))
  -> OkL(Lg.inlineL(1n+f2, Lz.Token{b}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, d, k, i, s), pred, g, input, root):
  match b:
    case True{}:
      +y = {Core.Bsr{q, 1n+d, k, i, 1n+i} : Core.Bsr}
      +l2 = {Lg.V{q, 1n+d, k, 1n+i, os} <> Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      rec(eb, adv_with(pred, g, input, root, q, d, k, i, 1n+i, os, ss, lg, nid, s, y, B.le_succ_self(i), R.tok_lt(input, i, t, eb),
        post => fr_to(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), Some{Core.Terminal{t}}, e, q, d, k, i, os, Gll.withStep(y, s), l2,
          tok_rules(pred, g, input, t, q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, d, k, i, os} <> lg, post)), iv))
    case False{}:
      +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      exit_dead(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s,
        rule_to(pred, g, input, it, Some{Core.Terminal{t}}, e, q, d, k, i, os, s, l1,
          implies_f(Core.tokIs(Core.tokAt(input, i), t), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, l1)), eb)),
        srule_to(pred, g, input, it, Some{Core.Terminal{t}}, e, q, d, k, i, os, s, l1, {==}), iv)

def hit_t(+f3: Nat, +x: Nat, +need: Core.Need, +os: +List<Lg.OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +eh: {Lz.stamped(x, i, ss) == True{} : Bool},
  pk: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool} & {stampsIn(ss, lg) == True{} : Bool} & Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s),
  rec: Inv(pred, g, input, root, q, 1n+d, k, i, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s)) -> OkL(Lg.inlineL(f3, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s)), pred, g, input, root))
  -> OkL(Lg.inlineL(f3, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s)), pred, g, input, root):
  match pk:
    case (+hi, (+h8, iv)):
      +y = {Core.Bsr{q, 1n+d, k, i, i} : Core.Bsr}
      +l2 = {Lg.V{q, 1n+d, k, i, os} <> Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      rec(adv_with(pred, g, input, root, q, d, k, i, i, os, ss, lg, nid, s, y, Lemma.le_refl(i), hi,
        post => fr_to(pred, g, input, Gll.nthSym(Core.rhsOf(g, q), d), Some{Core.Nonterminal{x, need}}, e, q, d, k, i, os, Gll.withStep(y, s), l2,
          hit_rules(pred, g, input, x, need, q, d, k, i, os, Gll.withStep(y, s), Lg.V{q, d, k, i, os} <> lg, stamped_in(ss, x, i, lg, eh, h8), post)), iv))

def hit_f(+x: Nat, +need: Core.Need, +os: +List<Lg.OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +eh: {Lz.stamped(x, i, ss) == True{} : Bool},
  +eb: {Gll.needHolds(Gll.needAt(g, q, d), i, i) == False{} : Bool},
  pk: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool} & {stampsIn(ss, lg) == True{} : Bool} & Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s))
  -> Bnd(pred, g, input, root, ss, s, Lg.V{q, d, k, i, os} <> lg, nid):
  match pk:
    case (+hi, (+h8, iv)):
      +l1 = {Lg.V{q, d, k, i, os} <> lg : +List<Lg.Ev>}
      +it = {Gll.nthSym(Core.rhsOf(g, q), d) : Maybe<&2, Core.Sym>}
      +nt = {Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}
      +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, l1) : Bool}
      +so = {Lg.stpOk(g, x, q, d, k, i, os, s, l1) : Bool}
      +hso = {Lemma.and_true_intro(Lg.sIn(x, i, l1), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, l1))),
        stamped_in(ss, x, i, lg, eh, h8), implies_f(Gll.needHolds(Gll.needAt(g, q, d), i, i), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, l1)), eb)) : {so == True{} : Bool}}
      exit_dead(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s,
        rule_to(pred, g, input, it, nt, e, q, d, k, i, os, s, l1, Lemma.or_true_right_intro(Lg.realOk(x, q, d, k, i, s), Bool.or(fo, so), Lemma.or_true_right_intro(fo, so, hso))),
        srule_to(pred, g, input, it, nt, e, q, d, k, i, os, s, l1, split_by_s(fo, so, Lg.opensReg(os, s), hso)), iv)

# A stamped call: it returns at once, if the occurrence's need holds over nothing read.
def ret_hit(b: Bool, +f3: Nat, +x: Nat, +need: Core.Need, +os: +List<Lg.OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +eb: {Gll.needHolds(Gll.needAt(g, q, d), i, i) == b : Bool},
  +eh: {Lz.stamped(x, i, ss) == True{} : Bool},
  iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s),
  rec: Inv(pred, g, input, root, q, 1n+d, k, i, os, ss, Lg.V{q, d, k, i, os} <> lg, nid, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s)) -> OkL(Lg.inlineL(f3, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), 1n+d)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s)), pred, g, input, root))
  -> OkL(Lg.inlineL(1n+f3, Lz.Return{b, i}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, d, k, i, s), pred, g, input, root):
  match b:
    case True{}:
      hit_t(f3, x, need, os, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, eh, inv_peek(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, iv), rec)
    case False{}:
      hit_f(x, need, os, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, eh, eb, inv_peek(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, iv))

def call_case(m: Maybe<&2, Nat>, hh: Bool, +f2: Nat, +x: Nat, +need: Core.Need, +os: +List<Lg.OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +em: {Lz.only(pf, pred, g, input, x, i, Lg.erase(os), s) == m : Maybe<&2, Nat>},
  +eh: {Lz.stamped(x, i, ss) == hh : Bool},
  iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s),
  push: @+p: Nat -> {Lz.only(pf, pred, g, input, x, i, Lg.erase(os), s) == Some{p} : Maybe<&2, Nat>} -> Inv(pred, g, input, root, p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, ss, Lg.V{q, d, k, i, os} <> lg, 1n+nid, s) -> OkL(Lg.inlineL(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, p), 0n)}, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, pf, Nat.max(fr, 1n+i), ss, Lg.V{q, d, k, i, os} <> lg, 1n+nid, pred, g, input, p, 0n, i, i, s), pred, g, input, root),
  hit: {Lz.stamped(x, i, ss) == True{} : Bool} -> Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s) -> OkL(Lg.inlineL(f2, Lz.Return{Gll.needHolds(Gll.needAt(g, q, d), i, i), i}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, d, k, i, s), pred, g, input, root))
  -> OkL(Lg.inlineL(1n+f2, Lz.Call{x, m, hh}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, g, input, q, d, k, i, s), pred, g, input, root):
  match m hh:
    case None{} +h0:
      exit_call(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, e, iv)
    case Some{+p} False{}:
      push(p, em, adv_push(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s, x, need, p, pf, e, em, iv))
    case Some{+p} True{}:
      hit(eh, iv)

def ret_pop(b: Bool, +f2: Nat, +pf: Nat, +fr: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +x: Nat, +st: Nat, +cq: Nat, +cd: Nat, +ck: Nat, +id: Nat, +r: +List<Lg.OpenI>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat, +s: Gll.GState,
  +e: {Gll.nthSym(Core.rhsOf(g, q), d) == None{} : Maybe<&2, Core.Sym>},
  +eb: {Gll.needHolds(Gll.needAt(g, cq, cd), st, i) == b : Bool},
  iv: Inv(pred, g, input, root, q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, ss, lg, nid, s),
  rec: Inv(pred, g, input, root, cq, 1n+cd, ck, i, r, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))) -> OkL(Lg.inlineL(f2, Lz.Item{Gll.nthSym(Core.rhsOf(g, cq), 1n+cd)}, r, pf, fr, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, pred, g, input, cq, 1n+cd, ck, i, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s))), pred, g, input, root))
  -> OkL(Lg.inlineL(1n+f2, Lz.Return{b, st}, r, pf, fr, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, pred, g, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s)), pred, g, input, root):
  match b:
    case True{}:
      rec(pop_true(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, iv))
    case False{}:
      pop_false(pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, eb, iv)

# Every inline run, from an item where the invariant holds, ends where the run's invariant holds
# (or runs out of fuel).
law inline_ok:
  for fuel: Nat
  for item: Maybe<&2, Core.Sym>
  for os: +List<Lg.OpenI>
  for +pf: Nat
  for +fr: Nat
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for +e: {Gll.nthSym(Core.rhsOf(g, q), d) == item : Maybe<&2, Core.Sym>}
  for iv: Inv(pred, g, input, root, q, d, k, i, os, ss, lg, nid, s)
  OkL(Lg.inlineL(fuel, Lz.Item{item}, os, pf, fr, ss, lg, nid, pred, g, input, q, d, k, i, s), pred, g, input, root)

def inline_ok(fuel, item, os, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, iv):
  match fuel item os:
    case 0n +it +o:
      Unit{}
    case 1n+0n Some{Core.Terminal{+t}} +o:
      Unit{}
    case 1n+(1n+(+f2)) Some{Core.Terminal{+t}} +o:
      tok_case(Core.tokIs(Core.tokAt(input, i), t), f2, t, o, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, {==}, iv,
        eb => iv2 => inline_ok(f2, Gll.nthSym(Core.rhsOf(g, q), 1n+d), o, pf, fr, ss, Lg.V{q, d, k, i, o} <> lg, nid, pred, g, input, root, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), {==}, iv2))
    case 1n+0n Some{Core.Nonterminal{+x, +need}} +o:
      Unit{}
    case 1n+(1n+0n) Some{Core.Nonterminal{+x, +need}} +o:
      call_case(Lz.only(pf, pred, g, input, x, i, Lg.erase(o), s), Lz.stamped(x, i, ss), 0n, x, need, o, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, {==}, {==}, iv,
        +p => em => iv2 => Unit{}, eh => iv2 => Unit{})
    case 1n+(1n+(1n+(+f3))) Some{Core.Nonterminal{+x, +need}} +o:
      call_case(Lz.only(pf, pred, g, input, x, i, Lg.erase(o), s), Lz.stamped(x, i, ss), 1n+f3, x, need, o, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, {==}, {==}, iv,
        +p => em => iv2 => inline_ok(1n+f3, Gll.nthSym(Core.rhsOf(g, p), 0n), Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> o, pf, Nat.max(fr, 1n+i), ss, Lg.V{q, d, k, i, o} <> lg, 1n+nid, pred, g, input, root, p, 0n, i, i, s, {==}, iv2),
        +eh => iv2 => ret_hit(Gll.needHolds(Gll.needAt(g, q, d), i, i), f3, x, need, o, pf, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s, e, {==}, eh, iv2,
          iv3 => inline_ok(f3, Gll.nthSym(Core.rhsOf(g, q), 1n+d), o, pf, fr, ss, Lg.V{q, d, k, i, o} <> lg, nid, pred, g, input, root, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, i}, s), {==}, iv3)))
    case 1n+(+f) None{} Nil{}:
      exit_leave(pred, g, input, root, q, d, k, i, ss, lg, nid, s, e, iv)
    case 1n+0n None{} Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      Unit{}
    case 1n+(1n+(+f2)) None{} Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +id}, +r}:
      ret_pop(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), f2, pf, fr, pred, g, input, root, q, d, k, i, x, st, cq, cd, ck, id, r, ss, lg, nid, s, e, {==}, iv,
        iv2 => inline_ok(f2, Gll.nthSym(Core.rhsOf(g, cq), 1n+cd), r, pf, fr, Lz.stampIf(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, ss), Lg.stampEv(Bool.and(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Nat.is_eq(st, i)), x, st, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r, Lg.V{q, d, k, i, Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, id} <> r} <> lg), nid, pred, g, input, root, cq, 1n+cd, ck, i, Gll.withStep(Core.Bsr{cq, 1n+cd, ck, st, i}, Gll.emptyIf(d, q, k, i, s)), {==}, iv2))

# ======== THE RUN ========

def start_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +seen: +List<Gll.Desc>, +rest: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat,
  p1: St.SInv(g, input, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}),
  +h2: {Lg.itemsOk(lg, pred, g, input, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}, lg) == True{} : Bool},
  +h3: {pendOk(seen, Gll.Desc{q, d, k, i} <> rest, lg) == True{} : Bool},
  +h4: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}, lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}, lg) == True{} : Bool},
  +h8: {stampsIn(ss, lg) == True{} : Bool},
  +h9: {idsLt(lg, nid) == True{} : Bool},
  +h10: {LR.stampsClosed(lg, []) == True{} : Bool},
  +h11: {Gll.keyIn(root, cs) == True{} : Bool})
  -> Inv(pred, g, input, root, q, d, k, i, [], ss, lg, nid, Gll.GState{seen, rest, cs, rs, ps, ys}):
  match p1:
    case (+r3, (+r4, (+r5, (+r6, (+r7, (+r8, (+r9, (+r10, r12x)))))))):
      +r12 = {r12x : {LR.retKeysIn(rs, cs) == True{} : Bool}}
      +dd = {Gll.Desc{q, d, k, i} : Gll.Desc}
      +s0 = {Gll.GState{seen, dd <> rest, cs, rs, ps, ys} : Gll.GState}
      +s1 = {Gll.GState{seen, rest, cs, rs, ps, ys} : Gll.GState}
      +v = {Lg.V{q, d, k, i, []} : Lg.Ev}
      +l1 = {v <> lg : +List<Lg.Ev>}
      +gr = Lemma.and_true_intro(Run.subDescs(seen, seen), Bool.and(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys)))), C.desc_refl(seen),
        Lemma.and_true_intro(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys))), R.key_refl(cs),
          Lemma.and_true_intro(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys)), R.ret_refl(rs),
            Lemma.and_true_intro(Run.subPops(ps, ps), Core.allIn(ys, ys), R.pop_refl(ps), C.step_refl(ys)))))
      +md = Lemma.and_true_left(Gll.descIn(dd, seen), Run.subDescs(rest, seen), r7)
      +nn = {List.length(&2, Nat, input) : Nat}
      +bd = R.bounded_at(seen, g, input, dd, md, r8)
      +b2 = Lemma.and_true_right_side(Nat.is_le(1n+q, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Bool.and(Nat.is_le(k, nn), Nat.is_le(i, nn))), bd)
      +b3 = Lemma.and_true_right_side(Nat.is_le(d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Bool.and(Nat.is_le(k, nn), Nat.is_le(i, nn)), b2)
      ((R.returns_grow(rs, g, input, ps, s0, s1, gr, r3), (r4, (r5, (r6, (Lemma.and_true_right_side(Gll.descIn(dd, seen), Run.subDescs(rest, seen), r7), (r8, (r9, (r10, r12)))))))),
       (LR.items_grow(lg, pred, g, input, s0, s1, l1, gr, LR.items_pre(lg, v, pred, g, input, s0, lg, h2)),
        (pend_start(seen, q, d, k, i, rest, lg, h3),
         (LR.clusters_grow(cs, pred, g, input, s0, s1, l1, gr, LR.clusters_preV(cs, pred, g, input, s0, lg, q, d, k, i, [], r12, {==}, h4)),
          (LR.stamps_preV(lg, lg, q, d, k, i, [], h10, h5),
           (LR.splits_grow(lg, pred, g, input, s0, s1, l1, gr, LR.splits_pre(lg, v, pred, g, input, s0, lg, h6)),
            (LR.s78_grow(lg, pred, g, input, s0, s1, l1, gr, LR.s78_preV(lg, pred, g, input, s0, lg, q, d, k, i, [], h10, h7)),
             (h8, (h9, (h10, (h11, ({==},
              (Lemma.and_true_left(Nat.is_le(1n+q, List.length(&2, Core.Production, g)), Bool.and(Nat.is_le(d, List.length(&2, Core.Sym, Core.rhsOf(g, q))), Bool.and(Nat.is_le(k, nn), Nat.is_le(i, nn))), bd),
               (Lemma.and_true_left(Nat.is_le(k, nn), Nat.is_le(i, nn), b3),
                (Lemma.and_true_right_side(Nat.is_le(k, nn), Nat.is_le(i, nn), b3),
                 R.keyed_at(seen, g, input, cs, dd, md, r5))))))))))))))))

def start_inv(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey, +q: Nat, +d: Nat, +k: Nat, +i: Nat,
  +seen: +List<Gll.Desc>, +rest: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat,
  b: Bnd(pred, g, input, root, ss, Gll.GState{seen, Gll.Desc{q, d, k, i} <> rest, cs, rs, ps, ys}, lg, nid))
  -> Inv(pred, g, input, root, q, d, k, i, [], ss, lg, nid, Gll.GState{seen, rest, cs, rs, ps, ys}):
  match b:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h11)))))))))):
      start_b(pred, g, input, root, q, d, k, i, seen, rest, cs, rs, ps, ys, ss, lg, nid, p1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11)

def RunOk(r: Lg.RunL, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey) -> Type:
  match r:
    case Lg.Fin{+s, +lg}:
      {Lg.checks(pred, g, input, s, lg) == True{} : Bool} & {Gll.keyIn(root, Check.clustersOf(s)) == True{} : Bool}
    case Lg.Bust{s}:
      Unit

def fin_b(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey,
  +seen: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +lg: +List<Lg.Ev>,
  p1: St.SInv(g, input, Gll.GState{seen, [], cs, rs, ps, ys}),
  +h2: {Lg.itemsOk(lg, pred, g, input, Gll.GState{seen, [], cs, rs, ps, ys}, lg) == True{} : Bool},
  +h3: {pendOk(seen, [], lg) == True{} : Bool},
  +h4: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, [], cs, rs, ps, ys}, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool},
  +h6: {Lg.splitsOk(lg, pred, g, input, Gll.GState{seen, [], cs, rs, ps, ys}, lg) == True{} : Bool},
  +h7: {Lg.stamps78(lg, pred, g, input, Gll.GState{seen, [], cs, rs, ps, ys}, lg) == True{} : Bool},
  +h11: {Gll.keyIn(root, cs) == True{} : Bool})
  -> RunOk(Lg.Fin{Gll.GState{seen, [], cs, rs, ps, ys}, lg}, pred, g, input, root):
  match p1:
    case (+r3, rest):
      +s = {Gll.GState{seen, [], cs, rs, ps, ys} : Gll.GState}
      +c7 = {Lg.stamps78(lg, pred, g, input, s, lg) : Bool}
      +c6 = {Bool.and(Lg.splitsOk(lg, pred, g, input, s, lg), c7) : Bool}
      +c5 = {Bool.and(Lg.stampsOk(lg, lg), c6) : Bool}
      +c4 = {Bool.and(Lg.clustersOk(cs, pred, g, input, s, lg), c5) : Bool}
      +c3 = {Bool.and(Check.allReturns(rs, g, ps, s), c4) : Bool}
      +c2 = {Bool.and(Lg.descsOk(seen, lg), c3) : Bool}
      (Lemma.and_true_intro(Lg.itemsOk(lg, pred, g, input, s, lg), c2, h2,
        Lemma.and_true_intro(Lg.descsOk(seen, lg), c3, pend_fin(seen, lg, h3),
          Lemma.and_true_intro(Check.allReturns(rs, g, ps, s), c4, r3,
            Lemma.and_true_intro(Lg.clustersOk(cs, pred, g, input, s, lg), c5, h4,
              Lemma.and_true_intro(Lg.stampsOk(lg, lg), c6, h5,
                Lemma.and_true_intro(Lg.splitsOk(lg, pred, g, input, s, lg), c7, h6, h7)))))), h11)

def fin_ok(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +root: Gll.CKey,
  +seen: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +ss: +List<Lz.Stamp>, +lg: +List<Lg.Ev>, +nid: Nat,
  b: Bnd(pred, g, input, root, ss, Gll.GState{seen, [], cs, rs, ps, ys}, lg, nid))
  -> RunOk(Lg.Fin{Gll.GState{seen, [], cs, rs, ps, ys}, lg}, pred, g, input, root):
  match b:
    case (p1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h11)))))))))):
      fin_b(pred, g, input, root, seen, cs, rs, ps, ys, lg, p1, h2, h3, h4, h5, h6, h7, h11)

# Whenever the logged run finishes, its log passes the checks and the root is a cluster.
law run_ok:
  for fuel: Nat
  for +depth: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +root: Gll.CKey
  for r: Lg.LazyL
  for h: OkL(r, pred, g, input, root)
  RunOk(Lg.runL(fuel, depth, pred, g, input, r), pred, g, input, root)

def run_ok(fuel, depth, pred, g, input, root, r, h):
  match fuel r:
    case 0n Lg.L{+fr, +ss, +s, +lg, +nid}:
      Unit{}
    case +f Lg.CutL{+s, +lg}:
      Unit{}
    case 1n+(+f) Lg.L{+fr, +ss, Gll.GState{+seen, Nil{}, +cs, +rs, +ps, +ys}, +lg, +nid}:
      fin_ok(pred, g, input, root, seen, cs, rs, ps, ys, ss, lg, nid, h)
    case 1n+(+f) Lg.L{+fr, +ss, Gll.GState{+seen, Con{Gll.Desc{+q, +d, +k, +i}, +rest}, +cs, +rs, +ps, +ys}, +lg, +nid}:
      +s1 = {Gll.GState{seen, rest, cs, rs, ps, ys} : Gll.GState}
      run_ok(f, depth, pred, g, input, root, Lg.inlineL(depth, Lz.Item{Gll.nthSym(Core.rhsOf(g, q), d)}, [], fr, fr, ss, lg, nid, pred, g, input, q, d, k, i, s1),
        inline_ok(depth, Gll.nthSym(Core.rhsOf(g, q), d), [], fr, fr, ss, lg, nid, pred, g, input, root, q, d, k, i, s1, {==},
          start_inv(pred, g, input, root, q, d, k, i, seen, rest, cs, rs, ps, ys, ss, lg, nid, h)))

# ======== THE START, AND THE THEOREM ========

def init_c(+pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +t: Gll.GState,
  op: St.StOut(g, input, Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}, t, True{}),
  +ec: {Check.clustersOf(t) == [Gll.CKey{start, 0n}] : +List<Gll.CKey>},
  +hs: {Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), t) == True{} : Bool})
  -> Bnd(pred, g, input, Gll.CKey{start, 0n}, [], t, [], 0n):
  match op:
    case (p2, (+post, (+gr, (+st, nq)))):
      +root = {Gll.CKey{start, 0n} : Gll.CKey}
      +ds = {Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n) : +List<Gll.Desc>}
      (p2, ({==}, (pend_ops(Check.seenOf(t), [], [], Run.todoOf(t), [], st, nq, {==}),
        (St.cok_to(pred, g, input, t, [], Check.clustersOf(t), [root], ec,
           Lemma.and_true_intro(Bool.or(Check.allSeen(ds, t), Lg.splitOk(Lz.onlyOne(ds), start, 0n, g, t, [])), Lg.clustersOk([], pred, g, input, t, []),
             Lemma.or_true_left_intro(Check.allSeen(ds, t), Lg.splitOk(Lz.onlyOne(ds), start, 0n, g, t, []), hs), {==})),
         ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, R.key_moved(root, Check.clustersOf(t), [root], ec, R.key_here(root, []))))))))))))

def init_b(+pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  a: R.Adds(g, input, Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}, Run.initial(pred, g, start, input)) & {Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), Run.initial(pred, g, start, input)) == True{} : Bool})
  -> Bnd(pred, g, input, Gll.CKey{start, 0n}, [], Run.initial(pred, g, start, input), [], 0n):
  match a:
    case ((+b0, (+ec, (+er, ep))), hs):
      +s0 = {Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []} : Gll.GState}
      +t = {Run.initial(pred, g, start, input) : Gll.GState}
      init_c(pred, g, start, input, t,
        St.sinv_adds(g, input, s0, t, True{}, {(b0, (ec, (er, ep))) : R.Adds(g, input, s0, t)}, {==}, {({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))) : St.SInv(g, input, s0)}),
        ec, hs)

law init_bnd:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  Bnd(pred, g, input, Gll.CKey{start, 0n}, [], Run.initial(pred, g, start, input), [], 0n)

def init_bnd(pred, g, start, input):
  +root = {Gll.CKey{start, 0n} : Gll.CKey}
  init_b(pred, g, start, input,
    R.with_descs(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), g, input, Gll.GState{[], [], [root], [], [], []},
      R.seeds_keyed(g, 0n, g, input, pred, Core.tokAt(input, 0n), start, 0n, [root], {==}, R.key_here(root, [])),
      R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, 0n), start, 0n, {==}, Lemma.zero_le(List.length(&2, Nat, input)))))

# The logged run, when it finishes, passes the eight checks, and the start is a cluster.
law lazy_checks:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +e: {Lg.runL(fuel, fuel, pred, g, input, Lg.L{0n, [], Run.initial(pred, g, start, input), [], 0n}) == Lg.Fin{s, lg} : Lg.RunL}
  {Lg.checks(pred, g, input, s, lg) == True{} : Bool} & {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool}

def lazy_checks(fuel, pred, g, start, input, s, lg, e):
  +root = {Gll.CKey{start, 0n} : Gll.CKey}
  {(%e : RunOk(_, pred, g, input, root) run_ok(fuel, fuel, pred, g, input, root, Lg.L{0n, [], Run.initial(pred, g, start, input), [], 0n}, init_bnd(pred, g, start, input))) : RunOk(Lg.Fin{s, lg}, pred, g, input, root)}

def lc_fin(tree: Core.Tree, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +st: {s == t : Gll.GState},
  hc: {Lg.checks(pred, g, input, s, lg) == True{} : Bool} & {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool},
  +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool}) -> {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(t)) == True{} : Bool}:
  match hc:
    case (+h1, h2):
      %st : {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(_)) == True{} : Bool}
      PW.lazy_walk_complete(tree, pred, g, start, input, s, lg, h1, h2, rr, ad)

def lc_pick(r: Lg.RunL, tree: Core.Tree, +fuel: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +t: Gll.GState,
  +er: {Lg.runL(fuel, fuel, pred, g, input, Lg.L{0n, [], Run.initial(pred, g, start, input), [], 0n}) == r : Lg.RunL},
  +es: {LR.projR(r) == Gll.GDone{t} : Gll.GRun},
  +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool}) -> {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(t)) == True{} : Bool}:
  match r:
    case Lg.Fin{+s, +lg}:
      lc_fin(tree, pred, g, start, input, s, t, lg, Equal.cong(Gll.GRun, Gll.GState, v => R.runState(v), Gll.GDone{s}, Gll.GDone{t}, es),
        lazy_checks(fuel, pred, g, start, input, s, lg, er), rr, ad)
    case Lg.Bust{+s}:
      Empty.absurd({Core.allIn(Core.steps([tree], 0n), Check.stepsOf(t)) == True{} : Bool},
        Lemma.false_is_not_true(Equal.cong(Gll.GRun, Bool, v => R.isDone(v), Gll.OutOfFuel{s}, Gll.GDone{t}, es)))

# LAZY CNP IS COMPLETE. Every parse tree of the input that the predictor admits has all its steps
# in the state lazy CNP finishes with: no step check, no fallback.
law lazy_complete:
  for tree: Core.Tree
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +t: Gll.GState
  for +e: {Lz.parseWith(fuel, pred, g, start, input) == Gll.GDone{t} : Gll.GRun}
  for +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool}
  {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(t)) == True{} : Bool}

def lazy_complete(tree, fuel, pred, g, start, input, t, e, rr, ad):
  +l0 = {Lg.L{0n, [], Run.initial(pred, g, start, input), [], 0n} : Lg.LazyL}
  +rl = {Lg.runL(fuel, fuel, pred, g, input, l0) : Lg.RunL}
  lc_pick(rl, tree, fuel, pred, g, start, input, t, {==},
    Equal.trans(Gll.GRun, LR.projR(rl), Lz.run(fuel, fuel, pred, g, input, LR.projL(l0)), Gll.GDone{t}, LR.run_sim(fuel, fuel, pred, g, input, l0), e), rr, ad)
