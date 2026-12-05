import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./LAZY.bend as Lz
import ./LAZY_LOG.bend as Lg
import ./PROOF_GLL.bend as G
import ./PROOF_COUNT.bend as C

# THE LAZY PARSER'S RUN MISSES NOTHING, GIVEN ITS LOG'S CHECKS (LazyCNP.md, section 8, item 4,
# stage 2). PROOF_GLL's walk down a parse tree, through what lazy CNP visited instead of through
# a closed state: each tree position is a visited item, under the open calls above it; a call
# made in place is walked under one more open call, and its end returns to the caller there (by
# the tree: a run in place follows the tree because the tree's production is the one admitted);
# a call made by GLL, or a run in place cut by a split, ends in a real pop that the caller's real
# return edge meets. A stamped call is walked under the stamped run, which reads nothing.

# ======== EQUALITY ========

law opens_eq_sound:
  for a: +List<Lg.OpenI>
  for b: +List<Lg.OpenI>
  for +h: {Lg.opensEq(a, b) == True{} : Bool}
  {a == b : +List<Lg.OpenI>}

def opens_eq_sound(a, b, h):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+o2, +r2}:
      Empty.absurd({[] == o2 <> r2 : +List<Lg.OpenI>}, Lemma.false_is_not_true(h))
    case Con{+o1, +r1} Nil{}:
      Empty.absurd({o1 <> r1 == [] : +List<Lg.OpenI>}, Lemma.false_is_not_true(h))
    case Con{Lg.OpenI{+x1, +s1, +e1, +i1}, +r1} Con{Lg.OpenI{+x2, +s2, +e2, +i2}, +r2}:
      +a1 = {Nat.is_eq(x1, x2) : Bool}
      +a2 = {Nat.is_eq(s1, s2) : Bool}
      +a3 = {Check.edgeEq(e1, e2) : Bool}
      +a5 = {Nat.is_eq(i1, i2) : Bool}
      +a4 = {Lg.opensEq(r1, r2) : Bool}
      +h1 = Lemma.and_true_right_side(a1, Bool.and(a2, Bool.and(a3, Bool.and(a5, a4))), h)
      +h2 = Lemma.and_true_right_side(a2, Bool.and(a3, Bool.and(a5, a4)), h1)
      +h3 = Lemma.and_true_right_side(a3, Bool.and(a5, a4), h2)
      +ex = Lemma.nat_eq_sound(x1, x2, Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a5, a4))), h))
      +es = Lemma.nat_eq_sound(s1, s2, Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a5, a4)), h1))
      +ee = G.edge_eq_sound(e1, e2, Lemma.and_true_left(a3, Bool.and(a5, a4), h2))
      +ei = Lemma.nat_eq_sound(i1, i2, Lemma.and_true_left(a5, a4, h3))
      +er = opens_eq_sound(r1, r2, Lemma.and_true_right_side(a5, a4, h3))
      %ex : {Lg.OpenI{x1, s1, e1, i1} <> r1 == Lg.OpenI{_, s2, e2, i2} <> r2 : +List<Lg.OpenI>}
      %es : {Lg.OpenI{x1, s1, e1, i1} <> r1 == Lg.OpenI{x1, _, e2, i2} <> r2 : +List<Lg.OpenI>}
      %ee : {Lg.OpenI{x1, s1, e1, i1} <> r1 == Lg.OpenI{x1, s1, _, i2} <> r2 : +List<Lg.OpenI>}
      %ei : {Lg.OpenI{x1, s1, e1, i1} <> r1 == Lg.OpenI{x1, s1, e1, _} <> r2 : +List<Lg.OpenI>}
      %er : {Lg.OpenI{x1, s1, e1, i1} <> r1 == Lg.OpenI{x1, s1, e1, i1} <> _ : +List<Lg.OpenI>}
      {==}

law edge_eq_refl:
  for e: Gll.Edge
  {Check.edgeEq(e, e) == True{} : Bool}

def edge_eq_refl(e):
  match e:
    case Gll.Edge{+q, +d, +k}:
      Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Nat.is_eq(k, k)), Lemma.nat_eq_refl(q),
        Lemma.and_true_intro(Nat.is_eq(d, d), Nat.is_eq(k, k), Lemma.nat_eq_refl(d), Lemma.nat_eq_refl(k)))

law opens_eq_refl:
  for a: +List<Lg.OpenI>
  {Lg.opensEq(a, a) == True{} : Bool}

def opens_eq_refl(a):
  match a:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x, +st, +e, +id}, +r}:
      Lemma.and_true_intro(Nat.is_eq(x, x), Bool.and(Nat.is_eq(st, st), Bool.and(Check.edgeEq(e, e), Bool.and(Nat.is_eq(id, id), Lg.opensEq(r, r)))), Lemma.nat_eq_refl(x),
        Lemma.and_true_intro(Nat.is_eq(st, st), Bool.and(Check.edgeEq(e, e), Bool.and(Nat.is_eq(id, id), Lg.opensEq(r, r))), Lemma.nat_eq_refl(st),
          Lemma.and_true_intro(Check.edgeEq(e, e), Bool.and(Nat.is_eq(id, id), Lg.opensEq(r, r)), edge_eq_refl(e),
            Lemma.and_true_intro(Nat.is_eq(id, id), Lg.opensEq(r, r), Lemma.nat_eq_refl(id), opens_eq_refl(r)))))


# ======== FROM THE CHECKS TO SINGLE FACTS ========

def item_pick(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool}>,
  +here: {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg) == True{} : Bool},
  later: {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool} -> {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool})
  -> {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +b1 = {Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))) : Bool}
      +b3 = {Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), b1, h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(d, d2), b2, h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(k, k2), b3, h2)
      +eq = Lemma.nat_eq_sound(q, q2, Lemma.and_true_left(Nat.is_eq(q, q2), b1, h))
      +ed = Lemma.nat_eq_sound(d, d2, Lemma.and_true_left(Nat.is_eq(d, d2), b2, h1))
      +ek = Lemma.nat_eq_sound(k, k2, Lemma.and_true_left(Nat.is_eq(k, k2), b3, h2))
      +ei = Lemma.nat_eq_sound(i, i2, Lemma.and_true_left(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      +eo = opens_eq_sound(os, os2, Lemma.and_true_right_side(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      %Equal.sym(Nat, q, q2, eq) : {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, _), d), pred, grammar, input, _, d, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, d, d2, ed) : {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), _), pred, grammar, input, q2, _, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, k, k2, ek) : {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, _, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, i, i2, ei) : {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, _, os, s, lg) == True{} : Bool}
      %Equal.sym(+List<Lg.OpenI>, os, os2, eo) : {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, _, s, lg) == True{} : Bool}
      here
    case Inr{+m}:
      later(m)

# A visited item: its rule was done (P1).
law item_at:
  for evs: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hall: {Lg.itemsOk(evs, pred, grammar, input, s, lg) == True{} : Bool}
  for +hv: {Lg.vIn(q, d, k, i, os, evs) == True{} : Bool}
  {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}

def item_at(evs, q, d, k, i, os, pred, grammar, input, s, lg, hall, hv):
  match evs:
    case Nil{}:
      Empty.absurd({Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}, Lemma.false_is_not_true(hv))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +r = {Lg.itemRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg) : Bool}
      item_pick(q, d, k, i, os, q2, d2, k2, i2, os2, rest, pred, grammar, input, s, lg,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))), Lg.vIn(q, d, k, i, os, rest), hv),
        Lemma.and_true_left(r, Lg.itemsOk(rest, pred, grammar, input, s, lg), hall),
        m => item_at(rest, q, d, k, i, os, pred, grammar, input, s, lg, Lemma.and_true_right_side(r, Lg.itemsOk(rest, pred, grammar, input, s, lg), hall), m))
    case Con{Lg.S{+x, +at, +os2}, +rest}:
      item_at(rest, q, d, k, i, os, pred, grammar, input, s, lg, hall, hv)

def split_pick(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool}>,
  +here: {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg) == True{} : Bool},
  later: {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool} -> {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool})
  -> {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +b1 = {Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))) : Bool}
      +b3 = {Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), b1, h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(d, d2), b2, h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(k, k2), b3, h2)
      +eq = Lemma.nat_eq_sound(q, q2, Lemma.and_true_left(Nat.is_eq(q, q2), b1, h))
      +ed = Lemma.nat_eq_sound(d, d2, Lemma.and_true_left(Nat.is_eq(d, d2), b2, h1))
      +ek = Lemma.nat_eq_sound(k, k2, Lemma.and_true_left(Nat.is_eq(k, k2), b3, h2))
      +ei = Lemma.nat_eq_sound(i, i2, Lemma.and_true_left(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      +eo = opens_eq_sound(os, os2, Lemma.and_true_right_side(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      %Equal.sym(Nat, q, q2, eq) : {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, _), d), pred, grammar, input, _, d, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, d, d2, ed) : {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), _), pred, grammar, input, q2, _, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, k, k2, ek) : {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, _, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, i, i2, ei) : {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, _, os, s, lg) == True{} : Bool}
      %Equal.sym(+List<Lg.OpenI>, os, os2, eo) : {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, _, s, lg) == True{} : Bool}
      here
    case Inr{+m}:
      later(m)

# A visited call: by GLL only when its path was registered (P6).
law split_at:
  for evs: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hall: {Lg.splitsOk(evs, pred, grammar, input, s, lg) == True{} : Bool}
  for +hv: {Lg.vIn(q, d, k, i, os, evs) == True{} : Bool}
  {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}

def split_at(evs, q, d, k, i, os, pred, grammar, input, s, lg, hall, hv):
  match evs:
    case Nil{}:
      Empty.absurd({Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}, Lemma.false_is_not_true(hv))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +r = {Lg.splitRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg) : Bool}
      split_pick(q, d, k, i, os, q2, d2, k2, i2, os2, rest, pred, grammar, input, s, lg,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))), Lg.vIn(q, d, k, i, os, rest), hv),
        Lemma.and_true_left(r, Lg.splitsOk(rest, pred, grammar, input, s, lg), hall),
        m => split_at(rest, q, d, k, i, os, pred, grammar, input, s, lg, Lemma.and_true_right_side(r, Lg.splitsOk(rest, pred, grammar, input, s, lg), hall), m))
    case Con{Lg.S{+x, +at, +os2}, +rest}:
      split_at(rest, q, d, k, i, os, pred, grammar, input, s, lg, hall, hv)

# A descriptor, visited with no open call (P2).
def vDesc(dd: Gll.Desc, +lg: +List<Lg.Ev>) -> Bool:
  match dd:
    case Gll.Desc{+q, +d, +k, +i}:
      Lg.vIn(q, d, k, i, [], lg)

def desc_pick(+x: Gll.Desc, +y: Gll.Desc, +rest: +List<Gll.Desc>, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.descEq(x, y) == True{} : Bool}, {Gll.descIn(x, rest) == True{} : Bool}>,
  +here: {vDesc(y, lg) == True{} : Bool},
  later: {Gll.descIn(x, rest) == True{} : Bool} -> {vDesc(x, lg) == True{} : Bool}) -> {vDesc(x, lg) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      %Equal.sym(Gll.Desc, x, y, G.desc_eq_sound(x, y, e)) : {vDesc(_, lg) == True{} : Bool}
      here
    case Inr{+m}:
      later(m)

law desc_visit:
  for ds: +List<Gll.Desc>
  for +x: Gll.Desc
  for +lg: +List<Lg.Ev>
  for +hall: {Lg.descsOk(ds, lg) == True{} : Bool}
  for +hin: {Gll.descIn(x, ds) == True{} : Bool}
  {vDesc(x, lg) == True{} : Bool}

def desc_visit(ds, x, lg, hall, hin):
  match ds:
    case Nil{}:
      Empty.absurd({vDesc(x, lg) == True{} : Bool}, Lemma.false_is_not_true(hin))
    case Con{Gll.Desc{+q, +d, +k, +i}, +rest}:
      desc_pick(x, Gll.Desc{q, d, k, i}, rest, lg, Lemma.or_true_cases(Gll.descEq(x, Gll.Desc{q, d, k, i}), Gll.descIn(x, rest), hin),
        Lemma.and_true_left(Lg.vIn(q, d, k, i, [], lg), Lg.descsOk(rest, lg), hall),
        m => desc_visit(rest, x, lg, Lemma.and_true_right_side(Lg.vIn(q, d, k, i, [], lg), Lg.descsOk(rest, lg), hall), m))

# A cluster: its seeds, or made at a split (P4).
def cFact(key: Gll.CKey, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>) -> Bool:
  match key:
    case Gll.CKey{+x, +i}:
      Bool.or(Check.allSeen(Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i), s), Lg.splitOk(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i)), x, i, grammar, s, lg))

def key_pick(+x: Gll.CKey, +y: Gll.CKey, +rest: +List<Gll.CKey>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  cases: Either<{Gll.keyEq(x, y) == True{} : Bool}, {Gll.keyIn(x, rest) == True{} : Bool}>,
  +here: {cFact(y, pred, grammar, input, s, lg) == True{} : Bool},
  later: {Gll.keyIn(x, rest) == True{} : Bool} -> {cFact(x, pred, grammar, input, s, lg) == True{} : Bool}) -> {cFact(x, pred, grammar, input, s, lg) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      %Equal.sym(Gll.CKey, x, y, G.key_eq_sound(x, y, e)) : {cFact(_, pred, grammar, input, s, lg) == True{} : Bool}
      here
    case Inr{+m}:
      later(m)

law cluster_at:
  for cs: +List<Gll.CKey>
  for +key: Gll.CKey
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hall: {Lg.clustersOk(cs, pred, grammar, input, s, lg) == True{} : Bool}
  for +hin: {Gll.keyIn(key, cs) == True{} : Bool}
  {cFact(key, pred, grammar, input, s, lg) == True{} : Bool}

def cluster_at(cs, key, pred, grammar, input, s, lg, hall, hin):
  match cs:
    case Nil{}:
      Empty.absurd({cFact(key, pred, grammar, input, s, lg) == True{} : Bool}, Lemma.false_is_not_true(hin))
    case Con{Gll.CKey{+x, +i}, +rest}:
      +f = {cFact(Gll.CKey{x, i}, pred, grammar, input, s, lg) : Bool}
      key_pick(key, Gll.CKey{x, i}, rest, pred, grammar, input, s, lg, Lemma.or_true_cases(Gll.keyEq(key, Gll.CKey{x, i}), Gll.keyIn(key, rest), hin),
        Lemma.and_true_left(f, Lg.clustersOk(rest, pred, grammar, input, s, lg), hall),
        m => cluster_at(rest, key, pred, grammar, input, s, lg, Lemma.and_true_right_side(f, Lg.clustersOk(rest, pred, grammar, input, s, lg), hall), m))

# ---- The checks, one at a time ----

def ch_parts(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +h: {Lg.checks(pred, grammar, input, s, lg) == True{} : Bool})
  -> {Lg.itemsOk(lg, pred, grammar, input, s, lg) == True{} : Bool} & {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool} &
     {Check.allReturns(Check.returnsOf(s), grammar, Check.popsOf(s), s) == True{} : Bool} & {Lg.clustersOk(Check.clustersOf(s), pred, grammar, input, s, lg) == True{} : Bool} &
     {Lg.stampsOk(lg, lg) == True{} : Bool} & {Lg.splitsOk(lg, pred, grammar, input, s, lg) == True{} : Bool} & {Lg.stamps78(lg, pred, grammar, input, s, lg) == True{} : Bool}:
  +a = {Lg.itemsOk(lg, pred, grammar, input, s, lg) : Bool}
  +b = {Lg.descsOk(Check.seenOf(s), lg) : Bool}
  +c = {Check.allReturns(Check.returnsOf(s), grammar, Check.popsOf(s), s) : Bool}
  +d = {Lg.clustersOk(Check.clustersOf(s), pred, grammar, input, s, lg) : Bool}
  +e = {Lg.stampsOk(lg, lg) : Bool}
  +f = {Lg.splitsOk(lg, pred, grammar, input, s, lg) : Bool}
  +g = {Lg.stamps78(lg, pred, grammar, input, s, lg) : Bool}
  +r1 = Lemma.and_true_right_side(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, g))))), h)
  +r2 = Lemma.and_true_right_side(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, g)))), r1)
  +r3 = Lemma.and_true_right_side(c, Bool.and(d, Bool.and(e, Bool.and(f, g))), r2)
  +r4 = Lemma.and_true_right_side(d, Bool.and(e, Bool.and(f, g)), r3)
  +r5 = Lemma.and_true_right_side(e, Bool.and(f, g), r4)
  (Lemma.and_true_left(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, g))))), h),
   (Lemma.and_true_left(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, g)))), r1),
    (Lemma.and_true_left(c, Bool.and(d, Bool.and(e, Bool.and(f, g))), r2),
     (Lemma.and_true_left(d, Bool.and(e, Bool.and(f, g)), r3),
      (Lemma.and_true_left(e, Bool.and(f, g), r4),
       (Lemma.and_true_left(f, g, r5), Lemma.and_true_right_side(f, g, r5)))))))

# ======== THE TREE'S PRODUCTION IS THE ONE ADMITTED ========

def keep_in_here(b: Bool, +d: Gll.Desc, +ds: +List<Gll.Desc>, +eb: {b == True{} : Bool}) -> {Gll.descIn(d, Gll.keepDesc(b, d, ds)) == True{} : Bool}:
  match b:
    case True{}:
      Lemma.or_true_left_intro(Gll.descEq(d, d), Gll.descIn(d, ds), C.desc_eq_refl(d))
    case False{}:
      Empty.absurd({Gll.descIn(d, Gll.keepDesc(False{}, d, ds)) == True{} : Bool}, Lemma.false_is_not_true(eb))

def keep_in_rest(b: Bool, +d: Gll.Desc, +y: Gll.Desc, +ds: +List<Gll.Desc>, +h: {Gll.descIn(y, ds) == True{} : Bool}) -> {Gll.descIn(y, Gll.keepDesc(b, d, ds)) == True{} : Bool}:
  match b:
    case True{}:
      Lemma.or_true_right_intro(Gll.descEq(y, d), Gll.descIn(y, ds), h)
    case False{}:
      h

# A production of x that the predictor admits is among x's seeds.
law seed_in:
  for g: +List<Core.Production>
  for q: Nat
  for +x: Nat
  for +base: Nat
  for +i: Nat
  for +pred: Gll.Pred
  for +tok: Maybe<&2, Nat>
  for +h: {Core.lhsIs(g, q, x) == True{} : Bool}
  for +ha: {Gll.admits(pred, Nat.add(base, q), tok) == True{} : Bool}
  {Gll.descIn(Gll.Desc{Nat.add(base, q), 0n, i, i}, Gll.productionsOf(g, pred, tok, x, base, i)) == True{} : Bool}

def seed_in(g, q, x, base, i, pred, tok, h, ha):
  match g q:
    case Nil{} +q0:
      Empty.absurd({Gll.descIn(Gll.Desc{Nat.add(base, q0), 0n, i, i}, Gll.productionsOf([], pred, tok, x, base, i)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +ha0 = {(%Lemma.add_zero_right(base) : {Gll.admits(pred, _, tok) == True{} : Bool}
        ha) : {Gll.admits(pred, base, tok) == True{} : Bool}}
      %Equal.sym(Nat, Nat.add(base, 0n), base, Lemma.add_zero_right(base)) : {Gll.descIn(Gll.Desc{_, 0n, i, i}, Gll.productionsOf(Core.Production{lhs, rhs} <> rest, pred, tok, x, base, i)) == True{} : Bool}
      keep_in_here(Bool.and(Gll.admits(pred, base, tok), Nat.is_eq(lhs, x)), Gll.Desc{base, 0n, i, i}, Gll.productionsOf(rest, pred, tok, x, 1n+base, i),
        Lemma.and_true_intro(Gll.admits(pred, base, tok), Nat.is_eq(lhs, x), ha0, h))
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +ha1 = {(%Lemma.add_succ_right(base, n) : {Gll.admits(pred, _, tok) == True{} : Bool}
        ha) : {Gll.admits(pred, 1n+Nat.add(base, n), tok) == True{} : Bool}}
      %Equal.sym(Nat, Nat.add(base, 1n+n), 1n+Nat.add(base, n), Lemma.add_succ_right(base, n)) : {Gll.descIn(Gll.Desc{_, 0n, i, i}, Gll.productionsOf(Core.Production{lhs, rhs} <> rest, pred, tok, x, base, i)) == True{} : Bool}
      keep_in_rest(Bool.and(Gll.admits(pred, base, tok), Nat.is_eq(lhs, x)), Gll.Desc{base, 0n, i, i}, Gll.Desc{1n+Nat.add(base, n), 0n, i, i}, Gll.productionsOf(rest, pred, tok, x, 1n+base, i),
        seed_in(rest, n, x, 1n+base, i, pred, tok, h, ha1))

def descIdx(d: Gll.Desc) -> Nat:
  match d:
    case Gll.Desc{+q, dd, k, i}:
      q

def valOr(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{+v}:
      v
    case None{}:
      0n

def isSomeN(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{v}:
      True{}
    case None{}:
      False{}

def none_not_some(+p: Nat, +h: {None{} == Some{p} : Maybe<&2, Nat>}) -> Empty:
  Lemma.false_is_not_true(Equal.cong(Maybe<&2, Nat>, Bool, v => isSomeN(v), None{}, Some{p}, h))

def or_false(a: Bool, +h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))

# The one admitted production is any admitted one.
law one_is:
  for ds: +List<Gll.Desc>
  for +p: Nat
  for +y: Gll.Desc
  for +h: {Lz.onlyOne(ds) == Some{p} : Maybe<&2, Nat>}
  for +hin: {Gll.descIn(y, ds) == True{} : Bool}
  {descIdx(y) == p : Nat}

def one_is(ds, p, y, h, hin):
  match ds:
    case Nil{}:
      Empty.absurd({descIdx(y) == p : Nat}, none_not_some(p, h))
    case Con{Gll.Desc{+p2, +d2, +k2, +i2}, +rest}:
      match rest:
        case Nil{}:
          +ep = Equal.cong(Maybe<&2, Nat>, Nat, v => valOr(v), Some{p2}, Some{p}, h)
          +ey = G.desc_eq_sound(y, Gll.Desc{p2, d2, k2, i2}, or_false(Gll.descEq(y, Gll.Desc{p2, d2, k2, i2}), hin))
          %Equal.sym(Gll.Desc, y, Gll.Desc{p2, d2, k2, i2}, ey) : {descIdx(_) == p : Nat}
          ep
        case Con{+d3, +rest3}:
          Empty.absurd({descIdx(y) == p : Nat}, none_not_some(p, h))

# ======== A RUN'S END ========

def implies_use(a: Bool, b: Bool, +h: {Lg.implies(a, b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))
    case False{} +b0:
      Empty.absurd({b0 == True{} : Bool}, Lemma.false_is_not_true(ha))

# Some visit of production q's end (nothing after the dot), in a node from ks, at j, under os.
def endAt(+q: Nat, +grammar: +List<Core.Production>, +ks: Nat, +j: Nat, +os: +List<Lg.OpenI>, lg: +List<Lg.Ev>) -> Bool:
  match lg:
    case Nil{}:
      False{}
    case Con{Lg.V{q2, d2, k2, i2, os2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))), endAt(q, grammar, ks, j, os, rest))
    case Con{Lg.S{x, at, os2}, rest}:
      endAt(q, grammar, ks, j, os, rest)

def ea_pick(+q: Nat, +d: Nat, +ks: Nat, +j: Nat, +os: +List<Lg.OpenI>, +grammar: +List<Core.Production>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  +hn: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d)) == True{} : Bool},
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {Lg.vIn(q, d, ks, j, os, rest) == True{} : Bool}>,
  later: {Lg.vIn(q, d, ks, j, os, rest) == True{} : Bool} -> {endAt(q, grammar, ks, j, os, rest) == True{} : Bool})
  -> {endAt(q, grammar, ks, j, os, Lg.V{q2, d2, k2, i2, os2} <> rest) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +here = {Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))) : Bool}
      +b1 = {Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), b1, h)
      +ed = Lemma.nat_eq_sound(d, d2, Lemma.and_true_left(Nat.is_eq(d, d2), b2, h1))
      +hn2 = {(%ed : {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), _)) == True{} : Bool} hn) : {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)) == True{} : Bool}}
      Lemma.or_true_left_intro(here, endAt(q, grammar, ks, j, os, rest),
        Lemma.and_true_intro(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), b2), Lemma.and_true_left(Nat.is_eq(q, q2), b1, h),
          Lemma.and_true_intro(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), b2, hn2, Lemma.and_true_right_side(Nat.is_eq(d, d2), b2, h1))))
    case Inr{+m}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))), endAt(q, grammar, ks, j, os, rest), later(m))

# A visited end item is an end of the run.
law end_at_visit:
  for lg: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +ks: Nat
  for +j: Nat
  for +os: +List<Lg.OpenI>
  for +grammar: +List<Core.Production>
  for +hv: {Lg.vIn(q, d, ks, j, os, lg) == True{} : Bool}
  for +hn: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d)) == True{} : Bool}
  {endAt(q, grammar, ks, j, os, lg) == True{} : Bool}

def end_at_visit(lg, q, d, ks, j, os, grammar, hv, hn):
  match lg:
    case Nil{}:
      Empty.absurd({endAt(q, grammar, ks, j, os, []) == True{} : Bool}, Lemma.false_is_not_true(hv))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      ea_pick(q, d, ks, j, os, grammar, q2, d2, k2, i2, os2, rest, hn,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))), Lg.vIn(q, d, ks, j, os, rest), hv),
        m => end_at_visit(rest, q, d, ks, j, os, grammar, m, hn))
    case Con{Lg.S{+x, +at, +os2}, +rest}:
      end_at_visit(rest, q, d, ks, j, os, grammar, hv, hn)

def eu_pick(+q: Nat, +grammar: +List<Core.Production>, +ks: Nat, +j: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {endAt(q, grammar, ks, j, os, rest) == True{} : Bool}>,
  later: {endAt(q, grammar, ks, j, os, rest) == True{} : Bool} -> {Lg.endsUnder(q, grammar, ks, os, rest) == True{} : Bool})
  -> {Lg.endsUnder(q, grammar, ks, os, Lg.V{q2, d2, k2, i2, os2} <> rest) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +nn = {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)) : Bool}
      +here = {Bool.and(Nat.is_eq(q, q2), Bool.and(nn, Bool.and(Nat.is_eq(ks, k2), Lg.opensEq(os, os2)))) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), Bool.and(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)))), h)
      +h2 = Lemma.and_true_right_side(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))), h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)), h2)
      Lemma.or_true_left_intro(here, Lg.endsUnder(q, grammar, ks, os, rest),
        Lemma.and_true_intro(Nat.is_eq(q, q2), Bool.and(nn, Bool.and(Nat.is_eq(ks, k2), Lg.opensEq(os, os2))), Lemma.and_true_left(Nat.is_eq(q, q2), Bool.and(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)))), h),
          Lemma.and_true_intro(nn, Bool.and(Nat.is_eq(ks, k2), Lg.opensEq(os, os2)), Lemma.and_true_left(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))), h1),
            Lemma.and_true_intro(Nat.is_eq(ks, k2), Lg.opensEq(os, os2), Lemma.and_true_left(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)), h2),
              Lemma.and_true_right_side(Nat.is_eq(j, i2), Lg.opensEq(os, os2), h3)))))
    case Inr{+m}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Lg.opensEq(os, os2)))), Lg.endsUnder(q, grammar, ks, os, rest), later(m))

# An end of the run under os is what P4 says never happens for a cluster made at a split.
law end_under:
  for lg: +List<Lg.Ev>
  for +q: Nat
  for +grammar: +List<Core.Production>
  for +ks: Nat
  for +j: Nat
  for +os: +List<Lg.OpenI>
  for +h: {endAt(q, grammar, ks, j, os, lg) == True{} : Bool}
  {Lg.endsUnder(q, grammar, ks, os, lg) == True{} : Bool}

def end_under(lg, q, grammar, ks, j, os, h):
  match lg:
    case Nil{}:
      Empty.absurd({Lg.endsUnder(q, grammar, ks, os, []) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      eu_pick(q, grammar, ks, j, os, q2, d2, k2, i2, os2, rest,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))), endAt(q, grammar, ks, j, os, rest), h),
        m => end_under(rest, q, grammar, ks, j, os, m))
    case Con{Lg.S{+x, +at, +os2}, +rest}:
      end_under(rest, q, grammar, ks, j, os, h)

law tail_refl:
  for a: +List<Lg.OpenI>
  {Lg.isTail(a, a) == True{} : Bool}

def tail_refl(a):
  match a:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      Lemma.or_true_left_intro(Lg.opensEq(o <> rest, o <> rest), Lg.isTail(o <> rest, rest), opens_eq_refl(o <> rest))

def ep_pick(+q: Nat, +grammar: +List<Core.Production>, +ks: Nat, +j: Nat, +os: +List<Lg.OpenI>, +at: Nat, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {endAt(q, grammar, ks, j, os, rest) == True{} : Bool}>,
  +ha: {Lg.implies(Lg.isTail(os, os2), Nat.is_eq(i2, at)) == True{} : Bool},
  later: {endAt(q, grammar, ks, j, os, rest) == True{} : Bool} -> {j == at : Nat}) -> {j == at : Nat}:
  match cases:
    case Inl{+h}:
      +nn = {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), Bool.and(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)))), h)
      +h2 = Lemma.and_true_right_side(nn, Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))), h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2)), h2)
      +ej = Lemma.nat_eq_sound(j, i2, Lemma.and_true_left(Nat.is_eq(j, i2), Lg.opensEq(os, os2), h3))
      +eo = opens_eq_sound(os, os2, Lemma.and_true_right_side(Nat.is_eq(j, i2), Lg.opensEq(os, os2), h3))
      +tl = {(%eo : {Lg.isTail(os, _) == True{} : Bool} tail_refl(os)) : {Lg.isTail(os, os2) == True{} : Bool}}
      +ei = Lemma.nat_eq_sound(i2, at, implies_use(Lg.isTail(os, os2), Nat.is_eq(i2, at), ha, tl))
      %Equal.sym(Nat, j, i2, ej) : {_ == at : Nat}
      ei
    case Inr{+m}:
      later(m)

# Inside a stamped run every item is at the stamp's position, so is its end (P5).
law end_pos:
  for lg: +List<Lg.Ev>
  for +q: Nat
  for +grammar: +List<Core.Production>
  for +ks: Nat
  for +j: Nat
  for +os: +List<Lg.OpenI>
  for +at: Nat
  for +h: {endAt(q, grammar, ks, j, os, lg) == True{} : Bool}
  for +ha: {Lg.allAt(lg, at, os) == True{} : Bool}
  {j == at : Nat}

def end_pos(lg, q, grammar, ks, j, os, at, h, ha):
  match lg:
    case Nil{}:
      Empty.absurd({j == at : Nat}, Lemma.false_is_not_true(h))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +one = {Lg.implies(Lg.isTail(os, os2), Nat.is_eq(i2, at)) : Bool}
      ep_pick(q, grammar, ks, j, os, at, q2, d2, k2, i2, os2, rest,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Lg.isNoneSym(Gll.nthSym(Core.rhsOf(grammar, q), d2)), Bool.and(Nat.is_eq(ks, k2), Bool.and(Nat.is_eq(j, i2), Lg.opensEq(os, os2))))), endAt(q, grammar, ks, j, os, rest), h),
        Lemma.and_true_left(one, Lg.allAt(rest, at, os), ha),
        m => end_pos(rest, q, grammar, ks, j, os, at, m, Lemma.and_true_right_side(one, Lg.allAt(rest, at, os), ha)))
    case Con{Lg.S{+x, +at2, +os2}, +rest}:
      end_pos(rest, q, grammar, ks, j, os, at, h, ha)

# ======== WITNESSES ========

# A stamp at (x, i): the stamped run's open calls, inside which everything is at i (P5), no call
# went by GLL (P7), and which began with the one production of x (P8).
def StampW(+x: Nat, +i: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>) -> Type:
  &os: +List<Lg.OpenI> -> {Lg.allAt(lg, i, os) == True{} : Bool} & {Lg.pinAll(lg, os, pred, grammar, input, s, lg) == True{} : Bool} &
    {Lg.stampStart(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i)), x, i, os, lg) == True{} : Bool}

def sw_pick(+x: Nat, +i: Nat, +x2: Nat, +at2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, at2)) == True{} : Bool}, {Lg.sIn(x, i, rest) == True{} : Bool}>,
  +h5: {Lg.allAt(lg, at2, os2) == True{} : Bool},
  +h7: {Lg.pinAll(lg, os2, pred, grammar, input, s, lg) == True{} : Bool},
  +h8: {Lg.stampStart(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, at2), x2, 0n, at2)), x2, at2, os2, lg) == True{} : Bool},
  later: {Lg.sIn(x, i, rest) == True{} : Bool} -> StampW(x, i, pred, grammar, input, s, lg)) -> StampW(x, i, pred, grammar, input, s, lg):
  match cases:
    case Inl{+h}:
      +ex = Lemma.nat_eq_sound(x, x2, Lemma.and_true_left(Nat.is_eq(x, x2), Nat.is_eq(i, at2), h))
      +ei = Lemma.nat_eq_sound(i, at2, Lemma.and_true_right_side(Nat.is_eq(x, x2), Nat.is_eq(i, at2), h))
      %Equal.sym(Nat, x, x2, ex) : StampW(_, i, pred, grammar, input, s, lg)
      %Equal.sym(Nat, i, at2, ei) : StampW(x2, _, pred, grammar, input, s, lg)
      {(os2, (h5, (h7, h8))) : StampW(x2, at2, pred, grammar, input, s, lg)}
    case Inr{+m}:
      later(m)

law stamp_find:
  for evs: +List<Lg.Ev>
  for +x: Nat
  for +i: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hs: {Lg.sIn(x, i, evs) == True{} : Bool}
  for +h5: {Lg.stampsOk(evs, lg) == True{} : Bool}
  for +h78: {Lg.stamps78(evs, pred, grammar, input, s, lg) == True{} : Bool}
  StampW(x, i, pred, grammar, input, s, lg)

def stamp_find(evs, x, i, pred, grammar, input, s, lg, hs, h5, h78):
  match evs:
    case Nil{}:
      Empty.absurd(StampW(x, i, pred, grammar, input, s, lg), Lemma.false_is_not_true(hs))
    case Con{Lg.S{+x2, +at2, +os2}, +rest}:
      +a5 = {Lg.allAt(lg, at2, os2) : Bool}
      +a7 = {Lg.pinAll(lg, os2, pred, grammar, input, s, lg) : Bool}
      +a8 = {Lg.stampStart(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, at2), x2, 0n, at2)), x2, at2, os2, lg) : Bool}
      +h78a = Lemma.and_true_left(Bool.and(a7, a8), Lg.stamps78(rest, pred, grammar, input, s, lg), h78)
      sw_pick(x, i, x2, at2, os2, rest, pred, grammar, input, s, lg,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, at2)), Lg.sIn(x, i, rest), hs),
        Lemma.and_true_left(a5, Lg.stampsOk(rest, lg), h5), Lemma.and_true_left(a7, a8, h78a), Lemma.and_true_right_side(a7, a8, h78a),
        m => stamp_find(rest, x, i, pred, grammar, input, s, lg, m, Lemma.and_true_right_side(a5, Lg.stampsOk(rest, lg), h5),
          Lemma.and_true_right_side(Bool.and(a7, a8), Lg.stamps78(rest, pred, grammar, input, s, lg), h78)))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      stamp_find(rest, x, i, pred, grammar, input, s, lg, hs, h5, h78)

# A cluster made at a split: the cut run's open calls, whose first item was visited (P4).
def SplitW(+p: Nat, +x: Nat, +i: Nat, +grammar: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>) -> Type:
  &os: +List<Lg.OpenI> -> {Lg.vIn(p, 0n, i, i, os, lg) == True{} : Bool} & {Lg.splitStart(os, x, i, p, grammar, s, lg) == True{} : Bool}

def spw_pick(+p: Nat, +x: Nat, +i: Nat, +grammar: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  cases: Either<{Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))), Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, grammar, s, lg))) == True{} : Bool},
    {Lg.splitFrom(rest, x, i, p, grammar, s, lg) == True{} : Bool}>,
  later: {Lg.splitFrom(rest, x, i, p, grammar, s, lg) == True{} : Bool} -> SplitW(p, x, i, grammar, s, lg)) -> SplitW(p, x, i, grammar, s, lg):
  match cases:
    case Inl{+h}:
      +idx = {Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))) : Bool}
      +w = Lemma.and_true_right_side(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, grammar, s, lg)), h)
      {(os2, (Lemma.and_true_left(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, grammar, s, lg), w),
        Lemma.and_true_right_side(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, grammar, s, lg), w))) : SplitW(p, x, i, grammar, s, lg)}
    case Inr{+m}:
      later(m)

law split_find:
  for evs: +List<Lg.Ev>
  for +p: Nat
  for +x: Nat
  for +i: Nat
  for +grammar: +List<Core.Production>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h: {Lg.splitFrom(evs, x, i, p, grammar, s, lg) == True{} : Bool}
  SplitW(p, x, i, grammar, s, lg)

def split_find(evs, p, x, i, grammar, s, lg, h):
  match evs:
    case Nil{}:
      Empty.absurd(SplitW(p, x, i, grammar, s, lg), Lemma.false_is_not_true(h))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      spw_pick(p, x, i, grammar, s, lg, q2, d2, k2, i2, os2, rest,
        Lemma.or_true_cases(Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))), Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, grammar, s, lg))),
          Lg.splitFrom(rest, x, i, p, grammar, s, lg), h),
        m => split_find(rest, p, x, i, grammar, s, lg, m))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      split_find(rest, p, x, i, grammar, s, lg, h)

# A visited call inside a pinned (stamped) run: in place or as stamped (P7).
def pin_pick(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  +pl: +List<Lg.OpenI>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))) == True{} : Bool}, {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool}>,
  +here: {Lg.implies(Lg.isTail(pl, os2), Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg)) == True{} : Bool},
  +ht: {Lg.isTail(pl, os) == True{} : Bool},
  later: {Lg.vIn(q, d, k, i, os, rest) == True{} : Bool} -> {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool})
  -> {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      +b1 = {Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))) : Bool}
      +b3 = {Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2)) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(q, q2), b1, h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(d, d2), b2, h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(k, k2), b3, h2)
      +eq = Lemma.nat_eq_sound(q, q2, Lemma.and_true_left(Nat.is_eq(q, q2), b1, h))
      +ed = Lemma.nat_eq_sound(d, d2, Lemma.and_true_left(Nat.is_eq(d, d2), b2, h1))
      +ek = Lemma.nat_eq_sound(k, k2, Lemma.and_true_left(Nat.is_eq(k, k2), b3, h2))
      +ei = Lemma.nat_eq_sound(i, i2, Lemma.and_true_left(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      +eo = opens_eq_sound(os, os2, Lemma.and_true_right_side(Nat.is_eq(i, i2), Lg.opensEq(os, os2), h3))
      +ht2 = {(%eo : {Lg.isTail(pl, _) == True{} : Bool} ht) : {Lg.isTail(pl, os2) == True{} : Bool}}
      +r = implies_use(Lg.isTail(pl, os2), Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg), here, ht2)
      %Equal.sym(Nat, q, q2, eq) : {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, _), d), pred, grammar, input, _, d, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, d, d2, ed) : {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), _), pred, grammar, input, q2, _, k, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, k, k2, ek) : {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, _, i, os, s, lg) == True{} : Bool}
      %Equal.sym(Nat, i, i2, ei) : {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, _, os, s, lg) == True{} : Bool}
      %Equal.sym(+List<Lg.OpenI>, os, os2, eo) : {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, _, s, lg) == True{} : Bool}
      r
    case Inr{+m}:
      later(m)

law pin_at:
  for evs: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +pl: +List<Lg.OpenI>
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hall: {Lg.pinAll(evs, pl, pred, grammar, input, s, lg) == True{} : Bool}
  for +hv: {Lg.vIn(q, d, k, i, os, evs) == True{} : Bool}
  for +ht: {Lg.isTail(pl, os) == True{} : Bool}
  {Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}

def pin_at(evs, q, d, k, i, os, pl, pred, grammar, input, s, lg, hall, hv, ht):
  match evs:
    case Nil{}:
      Empty.absurd({Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg) == True{} : Bool}, Lemma.false_is_not_true(hv))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +r = {Lg.implies(Lg.isTail(pl, os2), Lg.pinRule(Gll.nthSym(Core.rhsOf(grammar, q2), d2), pred, grammar, input, q2, d2, k2, i2, os2, s, lg)) : Bool}
      pin_pick(q, d, k, i, os, q2, d2, k2, i2, os2, rest, pl, pred, grammar, input, s, lg,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))), Lg.vIn(q, d, k, i, os, rest), hv),
        Lemma.and_true_left(r, Lg.pinAll(rest, pl, pred, grammar, input, s, lg), hall), ht,
        m => pin_at(rest, q, d, k, i, os, pl, pred, grammar, input, s, lg, Lemma.and_true_right_side(r, Lg.pinAll(rest, pl, pred, grammar, input, s, lg), hall), m, ht))
    case Con{Lg.S{+x, +at, +os2}, +rest}:
      pin_at(rest, q, d, k, i, os, pl, pred, grammar, input, s, lg, hall, hv, ht)

# ======== THE WALK ========

def mOf(sw: Bool, +os: +List<Lg.OpenI>) -> +List<Lg.OpenI>:
  match sw:
    case True{}:
      []
    case False{}:
      os

def pinPick(pin: Bool, a: Bool, b: Bool) -> Bool:
  match pin:
    case True{}:
      b
    case False{}:
      Bool.or(a, b)

# Where a node under os ends at j: its pop (no open call); else its caller's step and next item
# there (the run in place returned), or, not pinned, its pop with the whole path registered.
def endOk(pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +j: Nat, os: +List<Lg.OpenI>) -> Bool:
  match os:
    case Nil{}:
      Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, j, Check.popsOf(s))
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      +o = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, oid} <> rest : +List<Lg.OpenI>}
      pinPick(pin, Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, j, Check.popsOf(s)), Lg.opensReg(o, s)),
        Bool.and(endAt(q, g, ks, j, o, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, cq, cd), st, j), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, j}, s), Lg.vIn(cq, 1n+cd, ck, j, rest, lg)))))

def Walked(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +f: +List<Core.Tree>, +d: Nat, +k: Nat, +pin: Bool, +os: +List<Lg.OpenI>) -> Type:
  {Core.allIn(Core.own(q, f, d, ks, k), Check.stepsOf(s)) == True{} : Bool} &
  {Core.allIn(Core.steps(f, k), Check.stepsOf(s)) == True{} : Bool} &
  {endOk(pin, g, s, lg, q, ks, G.endOf(f, k), os) == True{} : Bool}

def pinOk(pin: Bool, +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>) -> Bool:
  Lg.implies(pin, Bool.and(Bool.not(sw), Bool.and(Lg.pinAll(lg, pl, pred, g, input, s, lg), Lg.isTail(pl, os))))

# ---- The end of a node ----

def pin_fast(pin: Bool, a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {pinPick(pin, a, b) == True{} : Bool}:
  match pin:
    case True{}:
      h
    case False{}:
      Lemma.or_true_right_intro(a, b, h)

def end_open(pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +d: Nat, +ks: Nat, +k: Nat, os: +List<Lg.OpenI>,
  +hv: {Lg.vIn(q, d, ks, k, os, lg) == True{} : Bool},
  +hn: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q), d)) == True{} : Bool},
  +he: {Lg.endRule(os, g, q, ks, k, s, lg) == True{} : Bool})
  -> {endOk(pin, g, s, lg, q, ks, k, os) == True{} : Bool}:
  match os:
    case Nil{}:
      he
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      +o = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, oid} <> rest : +List<Lg.OpenI>}
      +fe = {Bool.and(endAt(q, g, ks, k, o, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, cq, cd), st, k), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, k}, s), Lg.vIn(cq, 1n+cd, ck, k, rest, lg)))) : Bool}
      +f = Lemma.and_true_intro(endAt(q, g, ks, k, o, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, cq, cd), st, k), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, k}, s), Lg.vIn(cq, 1n+cd, ck, k, rest, lg))),
        end_at_visit(lg, q, d, ks, k, o, g, hv, hn), he)
      pin_fast(pin, Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, k, Check.popsOf(s)), Lg.opensReg(o, s)), fe, f)

def end_real(pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +k: Nat, os: +List<Lg.OpenI>,
  +hp: {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, k, Check.popsOf(s)) == True{} : Bool},
  +hr: {Lg.opensReg(os, s) == True{} : Bool},
  +np: {pin == False{} : Bool})
  -> {endOk(pin, g, s, lg, q, ks, k, os) == True{} : Bool}:
  match pin os:
    case +p0 Nil{}:
      hp
    case False{} Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      +o = {Lg.OpenI{x, st, Gll.Edge{cq, cd, ck}, oid} <> rest : +List<Lg.OpenI>}
      Lemma.or_true_left_intro(Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, k, Check.popsOf(s)), Lg.opensReg(o, s)),
        Bool.and(endAt(q, g, ks, k, o, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, cq, cd), st, k), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, k}, s), Lg.vIn(cq, 1n+cd, ck, k, rest, lg)))),
        Lemma.and_true_intro(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q), ks}, k, Check.popsOf(s)), Lg.opensReg(o, s), hp, hr))
    case True{} Con{+o1, +rest}:
      Empty.absurd({endOk(True{}, g, s, lg, q, ks, k, o1 <> rest) == True{} : Bool}, Lemma.true_is_not_false(np))

# ---- Joining a node's walk ----

def wleaf_join(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +a: Nat, +ts: +List<Core.Tree>, +d: Nat, +k: Nat, +pin: Bool, +os: +List<Lg.OpenI>,
  +step: {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s) == True{} : Bool},
  rest: Walked(g, s, lg, q, ks, ts, 1n+d, 1n+k, pin, os)) -> Walked(g, s, lg, q, ks, Core.Leaf{a} <> ts, d, k, pin, os):
  match rest:
    case (o, (st, p)):
      +own = G.leaf_own(s, q, ks, a, ts, d, k, step, o)
      {(own, (st, p)) : Walked(g, s, lg, q, ks, Core.Leaf{a} <> ts, d, k, pin, os)}

def wnode_join(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +d: Nat, +k: Nat, +pin: Bool, +os: +List<Lg.OpenI>,
  +step: {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s) == True{} : Bool},
  +oc: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +sc: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool},
  rest: Walked(g, s, lg, q, ks, ts, 1n+d, Nat.add(k, Core.width(Core.Node{q2, ch})), pin, os)) -> Walked(g, s, lg, q, ks, Core.Node{q2, ch} <> ts, d, k, pin, os):
  match rest:
    case (o, (st, p)):
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +own = Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+d, ks, k, far}, Check.stepsOf(s)), Core.allIn(Core.own(q, ts, 1n+d, ks, far), Check.stepsOf(s)), step, o)
      +below = G.all_in_app(Core.own(q2, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, far)), Check.stepsOf(s), oc, G.all_in_app(Core.steps(ch, k), Core.steps(ts, far), Check.stepsOf(s), sc, st))
      {(own, (below, p)) : Walked(g, s, lg, q, ks, Core.Node{q2, ch} <> ts, d, k, pin, os)}

# ---- After a call: how the caller goes on ----

# The caller's step after the child, its next item (under its open calls, or with none after a
# split), the child's steps, and the path's registration once it has none.
def Next(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>) -> Type:
  &sw2: Bool -> {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s) == True{} : Bool} &
    {Lg.vIn(q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch})), mOf(sw2, os), lg) == True{} : Bool} &
    {Lg.implies(sw2, Lg.opensReg(os, s)) == True{} : Bool} & {pinOk(pin, sw2, pl, os, pred, g, input, s, lg) == True{} : Bool} &
    {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool} & {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool}

def WalkChild(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q2: Nat, +ch: +List<Core.Tree>, +k: Nat) -> Type:
  @+oc: +List<Lg.OpenI> -> @+pc: Bool -> @+plc: +List<Lg.OpenI> -> {Lg.vIn(q2, 0n, k, k, oc, lg) == True{} : Bool} -> {pinOk(pc, False{}, plc, oc, pred, g, input, s, lg) == True{} : Bool} -> Walked(g, s, lg, q2, k, ch, 0n, k, pc, oc)

def reg_of(sw: Bool, +os: +List<Lg.OpenI>, +s: Gll.GState, +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool}, +hm: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool}) -> {Lg.opensReg(os, s) == True{} : Bool}:
  match sw:
    case True{}:
      hsw
    case False{}:
      hm

# A real pop of the child's cluster meets the caller's real return edge: the caller resumes there.
def resume_real(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hp: {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, Nat.add(k, Core.width(Core.Node{q2, ch})), Check.popsOf(s)) == True{} : Bool})
  -> {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s) == True{} : Bool} & {Lg.vIn(q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch})), [], lg) == True{} : Bool}:
  +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
  +edge = {Gll.Edge{q, d, ks} : Gll.Edge}
  +pop = {(%G.lhs_of(g, q2, x, lhs) : {Gll.popIn(Gll.CKey{_, k}, far, Check.popsOf(s)) == True{} : Bool} hp) : {Gll.popIn(Gll.CKey{x, k}, far, Check.popsOf(s)) == True{} : Bool}}
  +ep = G.ret_ok(Check.returnsOf(s), Gll.CKey{x, k}, edge, g, Check.popsOf(s), s, h3, rt)
  +eo = G.pop_ok(Check.popsOf(s), x, k, edge, far, g, s, ep, pop)
  +nh = G.need_here(g, q, d, x, need, rest, k, Core.width(Core.Node{q2, ch}), ie, nk)
  +both = G.resume_parts(Gll.needHolds(Gll.needAt(g, q, d), k, far), q, d, ks, k, far, s, nh, eo)
  +seen = Lemma.and_true_left(Check.seenIn(Gll.Desc{q, 1n+d, ks, far}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), both)
  (Lemma.and_true_right_side(Check.seenIn(Gll.Desc{q, 1n+d, ks, far}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), both),
   desc_visit(Check.seenOf(s), Gll.Desc{q, 1n+d, ks, far}, lg, h2, seen))

# ---- The id of a call made in place ----

def TopW(+p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +evs: +List<Lg.Ev>) -> Type:
  &oid: Nat -> {Lg.vIn(p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, oid} <> os, evs) == True{} : Bool}

def top_lift(+p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  w: TopW(p, x, i, q, d, k, os, rest)) -> TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, os2} <> rest):
  match w:
    case (+oid, h):
      {(oid, Lemma.or_true_right_intro(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, oid} <> os, os2))))),
        Lg.vIn(p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, oid} <> os, rest), h)) : TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, os2} <> rest)}

def top_head(os2: +List<Lg.OpenI>, +p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +rest: +List<Lg.Ev>,
  +h: {Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.topIs(os2, x, i, q, d, k, os))))) == True{} : Bool})
  -> TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, os2} <> rest):
  match os2:
    case Nil{}:
      +b4 = {Bool.and(Nat.is_eq(i, i2), Lg.topIs([], x, i, q, d, k, os)) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), b4)), h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), b4), h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(i, k2), b4, h2)
      Empty.absurd(TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, []} <> rest), Lemma.false_is_not_true(Lemma.and_true_right_side(Nat.is_eq(i, i2), False{}, h3)))
    case Con{Lg.OpenI{+x2, +s2, +e2, +id2}, +r2}:
      +o2 = {Lg.OpenI{x2, s2, e2, id2} <> r2 : +List<Lg.OpenI>}
      +ti = {Bool.and(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2)))) : Bool}
      +h1 = Lemma.and_true_right_side(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti))), h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti)), h1)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti), h2)
      +t = Lemma.and_true_right_side(Nat.is_eq(i, i2), ti, h3)
      +t1 = Lemma.and_true_right_side(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2))), t)
      +t2 = Lemma.and_true_right_side(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2)), t1)
      +oe = Lemma.and_true_intro(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Bool.and(Nat.is_eq(id2, id2), Lg.opensEq(os, r2)))),
        Lemma.and_true_left(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2))), t),
        Lemma.and_true_intro(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Bool.and(Nat.is_eq(id2, id2), Lg.opensEq(os, r2))),
          Lemma.and_true_left(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2)), t1),
          Lemma.and_true_intro(Check.edgeEq(Gll.Edge{q, d, k}, e2), Bool.and(Nat.is_eq(id2, id2), Lg.opensEq(os, r2)),
            Lemma.and_true_left(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2), t2),
            Lemma.and_true_intro(Nat.is_eq(id2, id2), Lg.opensEq(os, r2), Lemma.nat_eq_refl(id2), Lemma.and_true_right_side(Check.edgeEq(Gll.Edge{q, d, k}, e2), Lg.opensEq(os, r2), t2)))))
      +hd = Lemma.and_true_intro(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, o2)))),
        Lemma.and_true_left(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti))), h),
        Lemma.and_true_intro(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, o2))),
          Lemma.and_true_left(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti)), h1),
          Lemma.and_true_intro(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, o2)),
            Lemma.and_true_left(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), ti), h2),
            Lemma.and_true_intro(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, o2), Lemma.and_true_left(Nat.is_eq(i, i2), ti, h3), oe))))
      {(id2, Lemma.or_true_left_intro(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, o2))))),
        Lg.vIn(p, 0n, i, i, Lg.OpenI{x, i, Gll.Edge{q, d, k}, id2} <> os, rest), hd)) : TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, o2} <> rest)}

def top_pick(+p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +q2: Nat, +d2: Nat, +k2: Nat, +i2: Nat, +os2: +List<Lg.OpenI>, +rest: +List<Lg.Ev>,
  cases: Either<{Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.topIs(os2, x, i, q, d, k, os))))) == True{} : Bool}, {Lg.topIn(p, x, i, q, d, k, os, rest) == True{} : Bool}>,
  later: {Lg.topIn(p, x, i, q, d, k, os, rest) == True{} : Bool} -> TopW(p, x, i, q, d, k, os, rest))
  -> TopW(p, x, i, q, d, k, os, Lg.V{q2, d2, k2, i2, os2} <> rest):
  match cases:
    case Inl{+h}:
      top_head(os2, p, x, i, q, d, k, os, q2, d2, k2, i2, rest, h)
    case Inr{+m}:
      top_lift(p, x, i, q, d, k, os, q2, d2, k2, i2, os2, rest, later(m))

law top_find:
  for evs: +List<Lg.Ev>
  for +p: Nat
  for +x: Nat
  for +i: Nat
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +os: +List<Lg.OpenI>
  for +h: {Lg.topIn(p, x, i, q, d, k, os, evs) == True{} : Bool}
  TopW(p, x, i, q, d, k, os, evs)

def top_find(evs, p, x, i, q, d, k, os, h):
  match evs:
    case Nil{}:
      Empty.absurd(TopW(p, x, i, q, d, k, os, []), Lemma.false_is_not_true(h))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      top_pick(p, x, i, q, d, k, os, q2, d2, k2, i2, os2, rest,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.topIs(os2, x, i, q, d, k, os))))), Lg.topIn(p, x, i, q, d, k, os, rest), h),
        m => top_find(rest, p, x, i, q, d, k, os, m))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      top_find(rest, p, x, i, q, d, k, os, h)

# ---- A call made in place ----

def pin_push(pin: Bool, sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>, +o: Lg.OpenI, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool}) -> {pinOk(pin, False{}, pl, o <> mOf(sw, os), pred, g, input, s, lg) == True{} : Bool}:
  match pin sw:
    case False{} +s0:
      {==}
    case True{} True{}:
      Empty.absurd({pinOk(True{}, False{}, pl, o <> mOf(True{}, os), pred, g, input, s, lg) == True{} : Bool}, Lemma.false_is_not_true(hp))
    case True{} False{}:
      +a = {Lg.pinAll(lg, pl, pred, g, input, s, lg) : Bool}
      Lemma.and_true_intro(a, Lg.isTail(pl, o <> os), Lemma.and_true_left(a, Lg.isTail(pl, os), hp),
        Lemma.or_true_right_intro(Lg.opensEq(pl, o <> os), Lg.isTail(pl, os), Lemma.and_true_right_side(a, Lg.isTail(pl, os), hp)))

def fast_ret(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +o: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +st: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool},
  +fe: {Bool.and(endAt(q2, g, k, Nat.add(k, Core.width(Core.Node{q2, ch})), Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), lg),
    Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, Nat.add(k, Core.width(Core.Node{q2, ch}))), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s), Lg.vIn(q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch})), mOf(sw, os), lg)))) == True{} : Bool})
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
  +sv = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), Lg.vIn(q, 1n+d, ks, far, mOf(sw, os), lg)) : Bool}
  +nh = G.need_here(g, q, d, x, need, rest, k, Core.width(Core.Node{q2, ch}), ie, nk)
  +both = implies_use(Gll.needHolds(Gll.needAt(g, q, d), k, far), sv, Lemma.and_true_right_side(endAt(q2, g, k, far, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, far), sv), fe), nh)
  {(sw, (Lemma.and_true_left(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), Lg.vIn(q, 1n+d, ks, far, mOf(sw, os), lg), both),
    (Lemma.and_true_right_side(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), Lg.vIn(q, 1n+d, ks, far, mOf(sw, os), lg), both), (hsw, (hp, (o, st)))))) : Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os)}

# A real pop of the child's cluster, with the whole path registered: the caller resumes by GLL.
def real_ret(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  sv: {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s) == True{} : Bool} & {Lg.vIn(q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch})), [], lg) == True{} : Bool},
  +o: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +st: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool})
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match sv:
    case (step, vis):
      {(True{}, (step, (vis, (reg_of(sw, os, s, hsw, hreg), ({==}, (o, st)))))) : Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os)}

def CommonEnd(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +sw: Bool, +os: +List<Lg.OpenI>) -> Bool:
  Bool.and(endAt(q2, g, k, Nat.add(k, Core.width(Core.Node{q2, ch})), Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), lg),
    Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, Nat.add(k, Core.width(Core.Node{q2, ch}))), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s), Lg.vIn(q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch})), mOf(sw, os), lg))))

def RealEnd(+g: +List<Core.Production>, +s: Gll.GState, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +sw: Bool, +os: +List<Lg.OpenI>) -> Bool:
  Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, Nat.add(k, Core.width(Core.Node{q2, ch})), Check.popsOf(s)), Lg.opensReg(Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), s))

# The child, run in place, ended: its caller's step and next item, or (not pinned) a real pop.
def fe_pick(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(False{}, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +o: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +st: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool},
  cases: Either<{RealEnd(g, s, q, ks, q2, ch, d, k, x, oid, sw, os) == True{} : Bool}, {CommonEnd(g, s, lg, q, ks, q2, ch, d, k, x, oid, sw, os) == True{} : Bool}>)
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match cases:
    case Inl{+re}:
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +pop = Lemma.and_true_left(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, far, Check.popsOf(s)), Lg.opensReg(Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), s), re)
      +reg = Lemma.and_true_right_side(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, far, Check.popsOf(s)), Lg.opensReg(Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), s), re)
      +rt = Lemma.and_true_left(Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), Lg.opensReg(mOf(sw, os), s), reg)
      +rm = Lemma.and_true_right_side(Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), Lg.opensReg(mOf(sw, os), s), reg)
      real_ret(g, s, lg, pred, input, q, ks, q2, ch, d, k, sw, pl, os, hsw, rm, resume_real(g, s, lg, q, ks, q2, ch, d, k, x, need, rest, h2, h3, ie, lhs, nk, rt, pop), o, st)
    case Inr{+fe}:
      fast_ret(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, oid, need, rest, sw, False{}, pl, os, ie, nk, hsw, hp, o, st, fe)

def fast_end(pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +o: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +st: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool},
  +ec: {pinPick(pin, RealEnd(g, s, q, ks, q2, ch, d, k, x, oid, sw, os), CommonEnd(g, s, lg, q, ks, q2, ch, d, k, x, oid, sw, os)) == True{} : Bool})
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match pin:
    case True{}:
      fast_ret(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, oid, need, rest, sw, True{}, pl, os, ie, nk, hsw, hp, o, st, ec)
    case False{}:
      fe_pick(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, oid, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, hsw, hp, o, st,
        Lemma.or_true_cases(RealEnd(g, s, q, ks, q2, ch, d, k, x, oid, sw, os), CommonEnd(g, s, lg, q, ks, q2, ch, d, k, x, oid, sw, os), ec))

def fast_child(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +oid: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  res: Walked(g, s, lg, q2, k, ch, 0n, k, pin, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os)))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match res:
    case (o, (st, ec)):
      +ec2 = {(%G.end_node(q2, ch, k) : {endOk(pin, g, s, lg, q2, k, _, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os)) == True{} : Bool}
        ec) : {pinPick(pin, RealEnd(g, s, q, ks, q2, ch, d, k, x, oid, sw, os), CommonEnd(g, s, lg, q, ks, q2, ch, d, k, x, oid, sw, os)) == True{} : Bool}}
      fast_end(pin, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, oid, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, hsw, hp, o, st, ec2)

def fast_w(+p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == Some{p} : Maybe<&2, Nat>},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k), w: TopW(p, x, k, q, d, ks, mOf(sw, os), lg))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match w:
    case (+oid, hv0):
      +ep = one_is(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k), p, Gll.Desc{q2, 0n, k, k}, emo, seed_in(g, q2, x, 0n, k, pred, Core.tokAt(input, k), lhs, adh))
      +hv = {(%Equal.sym(Nat, q2, p, ep) : {Lg.vIn(_, 0n, k, k, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), lg) == True{} : Bool}
        hv0) : {Lg.vIn(q2, 0n, k, k, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), lg) == True{} : Bool}}
      fast_child(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, oid, need, rest, sw, pin, pl, os, h2, h3, ie, lhs, nk, hsw, hp,
        wc(Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid} <> mOf(sw, os), pin, pl, hv, pin_push(pin, sw, pl, os, Lg.OpenI{x, k, Gll.Edge{q, d, ks}, oid}, pred, g, input, s, lg, hp)))

# The call was made in place: walk the child under one more open call.
def fast_br(mo: Maybe<&2, Nat>, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == mo : Maybe<&2, Nat>},
  +hf: {Lg.fastRule(mo, x, k, q, d, ks, mOf(sw, os), lg) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match mo:
    case None{}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os), Lemma.false_is_not_true(hf))
    case Some{+p}:
      fast_w(p, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pin, pl, os, h2, h3, ie, lhs, nk, adh, hsw, hp, emo, wc, top_find(lg, p, x, k, q, d, ks, mOf(sw, os), hf))

# ---- A stamped call ----

def stamp_child(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>, +x2: Nat, +at2: Nat, +a2: Nat, +b2: Nat, +c2: Nat, +id2: Nat, +r2: +List<Lg.OpenI>,
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +ha: {Lg.allAt(lg, k, Lg.OpenI{x2, at2, Gll.Edge{a2, b2, c2}, id2} <> r2) == True{} : Bool},
  +imp: {Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg))) == True{} : Bool},
  res: Walked(g, s, lg, q2, k, ch, 0n, k, True{}, Lg.OpenI{x2, at2, Gll.Edge{a2, b2, c2}, id2} <> r2))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match res:
    case (o, (st, ec)):
      +o2 = {Lg.OpenI{x2, at2, Gll.Edge{a2, b2, c2}, id2} <> r2 : +List<Lg.OpenI>}
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +e0 = end_pos(lg, q2, g, k, G.endOf(ch, k), o2, k,
        Lemma.and_true_left(endAt(q2, g, k, G.endOf(ch, k), o2, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, a2, b2), at2, G.endOf(ch, k)), Bool.and(Check.stepIn(Core.Bsr{a2, 1n+b2, c2, at2, G.endOf(ch, k)}, s), Lg.vIn(a2, 1n+b2, c2, G.endOf(ch, k), r2, lg))), ec), ha)
      +ef = {(%G.end_node(q2, ch, k) : {_ == k : Nat} e0) : {far == k : Nat}}
      +nh = {(%ef : {Gll.needHolds(Gll.needAt(g, q, d), k, _) == True{} : Bool}
        G.need_here(g, q, d, x, need, rest, k, Core.width(Core.Node{q2, ch}), ie, nk)) : {Gll.needHolds(Gll.needAt(g, q, d), k, k) == True{} : Bool}}
      +sv = implies_use(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg)), imp, nh)
      +fk = Equal.sym(Nat, far, k, ef)
      +step = {(%fk : {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, _}, s) == True{} : Bool}
        Lemma.and_true_left(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg), sv)) : {Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s) == True{} : Bool}}
      +vis = {(%fk : {Lg.vIn(q, 1n+d, ks, _, mOf(sw, os), lg) == True{} : Bool}
        Lemma.and_true_right_side(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg), sv)) : {Lg.vIn(q, 1n+d, ks, far, mOf(sw, os), lg) == True{} : Bool}}
      {(sw, (step, (vis, (hsw, (hp, (o, st)))))) : Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os)}

def stamp_use2(mo: Maybe<&2, Nat>, os2: +List<Lg.OpenI>, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +imp: {Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg))) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == mo : Maybe<&2, Nat>},
  +hst: {Lg.stampStart(mo, x, k, os2, lg) == True{} : Bool},
  +ha: {Lg.allAt(lg, k, os2) == True{} : Bool},
  +hpa: {Lg.pinAll(lg, os2, pred, g, input, s, lg) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match mo os2:
    case Some{+p} Con{Lg.OpenI{+x2, +at2, Gll.Edge{+a2, +b2, +c2}, +id2}, +r2}:
      +o2 = {Lg.OpenI{x2, at2, Gll.Edge{a2, b2, c2}, id2} <> r2 : +List<Lg.OpenI>}
      +hv0 = Lemma.and_true_right_side(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(k, at2)), Lg.vIn(p, 0n, k, k, o2, lg), hst)
      +ep = one_is(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k), p, Gll.Desc{q2, 0n, k, k}, emo, seed_in(g, q2, x, 0n, k, pred, Core.tokAt(input, k), lhs, adh))
      +hv = {(%Equal.sym(Nat, q2, p, ep) : {Lg.vIn(_, 0n, k, k, o2, lg) == True{} : Bool} hv0) : {Lg.vIn(q2, 0n, k, k, o2, lg) == True{} : Bool}}
      +hpc = Lemma.and_true_intro(Lg.pinAll(lg, o2, pred, g, input, s, lg), Lg.isTail(o2, o2), hpa, tail_refl(o2))
      stamp_child(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pin, pl, os, x2, at2, a2, b2, c2, id2, r2, ie, nk, hsw, hp, ha, imp, wc(o2, True{}, o2, hv, hpc))
    case None{} +o0:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os), Lemma.false_is_not_true(hst))
    case Some{+p} Nil{}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os), Lemma.false_is_not_true(hst))

def stamp_use(+x: Nat, +k: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +imp: {Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, mOf(sw, os), lg))) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k), w: StampW(x, k, pred, g, input, s, lg))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match w:
    case (os2, (ha, (hpa, hst))):
      stamp_use2(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)), os2, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pin, pl, os,
        ie, lhs, nk, adh, hsw, hp, imp, {==}, hst, ha, hpa, wc)

# ---- A call made by GLL ----

def left_part(+a: Bool, +b: Bool, +c: Bool, cases: Either<{a == True{} : Bool}, {Bool.and(b, c) == True{} : Bool}>) -> Either<{a == True{} : Bool}, {b == True{} : Bool}>:
  match cases:
    case Inl{+h}:
      Inl{h}
    case Inr{+h}:
      Inr{Lemma.and_true_left(b, c, h)}

def not_both(b: Bool, +h1: {b == True{} : Bool}, +h2: {Bool.not(b) == True{} : Bool}) -> Empty:
  match b:
    case True{}:
      Lemma.false_is_not_true(h2)
    case False{}:
      Lemma.false_is_not_true(h1)

# The child walked from its cluster's seed, with no open call: it ends in a real pop.
def seed_child(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  res: Walked(g, s, lg, q2, k, ch, 0n, k, False{}, []))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match res:
    case (o, (st, ec)):
      +pop = {(%G.end_node(q2, ch, k) : {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, _, Check.popsOf(s)) == True{} : Bool}
        ec) : {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, Nat.add(k, Core.width(Core.Node{q2, ch})), Check.popsOf(s)) == True{} : Bool}}
      real_ret(g, s, lg, pred, input, q, ks, q2, ch, d, k, sw, pl, os, hsw, hreg, resume_real(g, s, lg, q, ks, q2, ch, d, k, x, need, rest, h2, h3, ie, lhs, nk, rt, pop), o, st)

def split_end(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>, +o3: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +nend: {Bool.not(Lg.endsUnder(q2, g, k, o3, lg)) == True{} : Bool},
  +o: {Core.allIn(Core.own(q2, ch, 0n, k, k), Check.stepsOf(s)) == True{} : Bool},
  +st: {Core.allIn(Core.steps(ch, k), Check.stepsOf(s)) == True{} : Bool},
  cases: Either<{Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, G.endOf(ch, k), Check.popsOf(s)), Lg.opensReg(o3, s)) == True{} : Bool}, {endAt(q2, g, k, G.endOf(ch, k), o3, lg) == True{} : Bool}>)
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match cases:
    case Inl{+re}:
      +pop0 = Lemma.and_true_left(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, G.endOf(ch, k), Check.popsOf(s)), Lg.opensReg(o3, s), re)
      +pop = {(%G.end_node(q2, ch, k) : {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, _, Check.popsOf(s)) == True{} : Bool}
        pop0) : {Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, Nat.add(k, Core.width(Core.Node{q2, ch})), Check.popsOf(s)) == True{} : Bool}}
      real_ret(g, s, lg, pred, input, q, ks, q2, ch, d, k, sw, pl, os, hsw, hreg, resume_real(g, s, lg, q, ks, q2, ch, d, k, x, need, rest, h2, h3, ie, lhs, nk, rt, pop), o, st)
    case Inr{+ea}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os), not_both(Lg.endsUnder(q2, g, k, o3, lg), end_under(lg, q2, g, k, G.endOf(ch, k), o3, ea), nend))

# The child walked from the cut run's first item: it never ended under that run (P4), so it
# ended in a real pop after the split.
def split_child(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>, +x3: Nat, +i3: Nat, +a3: Nat, +b3: Nat, +c3: Nat, +id3: Nat, +r3: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +nend: {Bool.not(Lg.endsUnder(q2, g, k, Lg.OpenI{x3, i3, Gll.Edge{a3, b3, c3}, id3} <> r3, lg)) == True{} : Bool},
  res: Walked(g, s, lg, q2, k, ch, 0n, k, False{}, Lg.OpenI{x3, i3, Gll.Edge{a3, b3, c3}, id3} <> r3))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match res:
    case (o, (st, ec)):
      +o3 = {Lg.OpenI{x3, i3, Gll.Edge{a3, b3, c3}, id3} <> r3 : +List<Lg.OpenI>}
      split_end(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, o3, h2, h3, ie, lhs, nk, hsw, rt, hreg, nend, o, st,
        left_part(Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, G.endOf(ch, k), Check.popsOf(s)), Lg.opensReg(o3, s)), endAt(q2, g, k, G.endOf(ch, k), o3, lg),
          Lg.implies(Gll.needHolds(Gll.needAt(g, a3, b3), i3, G.endOf(ch, k)), Bool.and(Check.stepIn(Core.Bsr{a3, 1n+b3, c3, i3, G.endOf(ch, k)}, s), Lg.vIn(a3, 1n+b3, c3, G.endOf(ch, k), r3, lg))),
          Lemma.or_true_cases(Bool.and(Gll.popIn(Gll.CKey{Gll.lhsOf(g, q2), k}, G.endOf(ch, k), Check.popsOf(s)), Lg.opensReg(o3, s)),
          Bool.and(endAt(q2, g, k, G.endOf(ch, k), o3, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, a3, b3), i3, G.endOf(ch, k)), Bool.and(Check.stepIn(Core.Bsr{a3, 1n+b3, c3, i3, G.endOf(ch, k)}, s), Lg.vIn(a3, 1n+b3, c3, G.endOf(ch, k), r3, lg)))),
          ec)))

def split_use2(os3: +List<Lg.OpenI>, +p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == Some{p} : Maybe<&2, Nat>},
  +hv3: {Lg.vIn(p, 0n, k, k, os3, lg) == True{} : Bool},
  +hs3: {Lg.splitStart(os3, x, k, p, g, s, lg) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match os3:
    case Nil{}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os), Lemma.false_is_not_true(hs3))
    case Con{Lg.OpenI{+x3, +i3, Gll.Edge{+a3, +b3, +c3}, +id3}, +r3}:
      +o3 = {Lg.OpenI{x3, i3, Gll.Edge{a3, b3, c3}, id3} <> r3 : +List<Lg.OpenI>}
      +hd = {Bool.and(Nat.is_eq(x, x3), Nat.is_eq(k, i3)) : Bool}
      +tl = Lemma.and_true_right_side(hd, Bool.and(Check.retIn(Gll.CKey{x, k}, Gll.Edge{a3, b3, c3}, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, k, o3, lg))), hs3)
      +nend0 = Lemma.and_true_right_side(Check.retIn(Gll.CKey{x, k}, Gll.Edge{a3, b3, c3}, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, k, o3, lg)), tl)
      +ep = one_is(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k), p, Gll.Desc{q2, 0n, k, k}, emo, seed_in(g, q2, x, 0n, k, pred, Core.tokAt(input, k), lhs, adh))
      +pq = Equal.sym(Nat, q2, p, ep)
      +nend = {(%pq : {Bool.not(Lg.endsUnder(_, g, k, o3, lg)) == True{} : Bool} nend0) : {Bool.not(Lg.endsUnder(q2, g, k, o3, lg)) == True{} : Bool}}
      +hv = {(%pq : {Lg.vIn(_, 0n, k, k, o3, lg) == True{} : Bool} hv3) : {Lg.vIn(q2, 0n, k, k, o3, lg) == True{} : Bool}}
      split_child(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, x3, i3, a3, b3, c3, id3, r3, h2, h3, ie, lhs, nk, hsw, rt, hreg, nend, wc(o3, False{}, pl, hv, {==}))

def split_use(+p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == Some{p} : Maybe<&2, Nat>},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k), w: SplitW(p, x, k, g, s, lg))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match w:
    case (os3, (hv3, hs3)):
      split_use2(os3, p, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, adh, hsw, rt, hreg, emo, hv3, hs3, wc)

def split_br(mo: Maybe<&2, Nat>, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)) == mo : Maybe<&2, Nat>},
  +sp: {Lg.splitOk(mo, x, k, g, s, lg) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match mo:
    case None{}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os), Lemma.false_is_not_true(sp))
    case Some{+p}:
      split_use(p, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, adh, hsw, rt, hreg, emo, wc, split_find(lg, p, x, k, g, s, lg, sp))

def real_pick(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k),
  cases: Either<{Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k), s) == True{} : Bool}, {Lg.splitOk(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)), x, k, g, s, lg) == True{} : Bool}>)
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, False{}, pl, os):
  match cases:
    case Inl{+al}:
      +seen = G.seed_seen(g, q2, x, 0n, k, s, pred, Core.tokAt(input, k), lhs, adh, al)
      +vis = desc_visit(Check.seenOf(s), Gll.Desc{q2, 0n, k, k}, lg, h2, seen)
      seed_child(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, hsw, rt, hreg, wc([], False{}, pl, vis, {==}))
    case Inr{+sp}:
      split_br(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)), g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, adh, hsw, rt, hreg, {==}, sp, wc)

# ---- The call, by how the run made it ----

def real_entry(pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hreal: {Lg.realOk(x, q, d, ks, k, s) == True{} : Bool},
  +hreg: {Lg.opensReg(mOf(sw, os), s) == True{} : Bool},
  +hpr: {Lg.implies(pin, False{}) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match pin:
    case True{}:
      Empty.absurd(Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, True{}, pl, os), Lemma.false_is_not_true(hpr))
    case False{}:
      +key = Lemma.and_true_left(Gll.keyIn(Gll.CKey{x, k}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), hreal)
      +rt = Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{x, k}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), hreal)
      +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k) : +List<Gll.Desc>}
      real_pick(g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, ie, lhs, nk, adh, hsw, rt, hreg, wc,
        Lemma.or_true_cases(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, k, g, s, lg), cluster_at(Check.clustersOf(s), Gll.CKey{x, k}, pred, g, input, s, lg, h4, key)))

def node_case(fb: Bool, sb: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +sw: Bool, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool},
  +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool},
  +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool},
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(g, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +adh: {Gll.admits(pred, q2, Core.tokAt(input, k)) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool},
  +efb: {Lg.fastOk(pred, g, input, x, q, d, ks, k, mOf(sw, os), lg) == fb : Bool},
  +esb: {Lg.stpOk(g, x, q, d, ks, k, mOf(sw, os), s, lg) == sb : Bool},
  +hr: {Bool.or(Lg.realOk(x, q, d, ks, k, s), Bool.or(fb, sb)) == True{} : Bool},
  +hsr: {Lg.implies(Bool.and(Bool.not(fb), Bool.not(sb)), Lg.opensReg(mOf(sw, os), s)) == True{} : Bool},
  +hpr: {Lg.implies(pin, Bool.or(fb, sb)) == True{} : Bool},
  wc: WalkChild(g, s, lg, pred, input, q2, ch, k))
  -> Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os):
  match fb sb:
    case True{} +s0:
      fast_br(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, k), x, 0n, k)), g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pin, pl, os,
        h2, h3, ie, lhs, nk, adh, hsw, hp, {==}, efb, wc)
    case False{} True{}:
      +m = {mOf(sw, os) : +List<Lg.OpenI>}
      +imp = Lemma.and_true_right_side(Lg.sIn(x, k, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, m, lg))), esb)
      +sin = Lemma.and_true_left(Lg.sIn(x, k, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), k, k), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, k}, s), Lg.vIn(q, 1n+d, ks, k, m, lg))), esb)
      stamp_use(x, k, pred, g, input, s, lg, q, ks, q2, ch, d, need, rest, sw, pin, pl, os, ie, lhs, nk, adh, hsw, hp, imp, wc, stamp_find(lg, x, k, pred, g, input, s, lg, sin, h5, h78))
    case False{} False{}:
      real_entry(pin, g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pl, os, h2, h3, h4, ie, lhs, nk, adh, hsw, or_false(Lg.realOk(x, q, d, ks, k, s), hr), hsr, hpr, wc)

# In a pinned (stamped) run, the call went in place or as stamped (P7).
def pin_rule_of(pin: Bool, sw: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +d: Nat, +ks: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +hv: {Lg.vIn(q, d, ks, k, mOf(sw, os), lg) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool})
  -> {Lg.implies(pin, Bool.or(Lg.fastOk(pred, g, input, x, q, d, ks, k, mOf(sw, os), lg), Lg.stpOk(g, x, q, d, ks, k, mOf(sw, os), s, lg))) == True{} : Bool}:
  match pin sw:
    case False{} +s0:
      {==}
    case True{} True{}:
      Empty.absurd({Lg.implies(True{}, Bool.or(Lg.fastOk(pred, g, input, x, q, d, ks, k, mOf(True{}, os), lg), Lg.stpOk(g, x, q, d, ks, k, mOf(True{}, os), s, lg))) == True{} : Bool}, Lemma.false_is_not_true(hp))
    case True{} False{}:
      +a = {Lg.pinAll(lg, pl, pred, g, input, s, lg) : Bool}
      +r = pin_at(lg, q, d, ks, k, os, pl, pred, g, input, s, lg, Lemma.and_true_left(a, Lg.isTail(pl, os), hp), hv, Lemma.and_true_right_side(a, Lg.isTail(pl, os), hp))
      +r2 = {(%G.nth_drop(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, rest, ie) : {Lg.pinRule(_, pred, g, input, q, d, ks, k, os, s, lg) == True{} : Bool}
        r) : {Lg.pinRule(Some{Core.Nonterminal{x, need}}, pred, g, input, q, d, ks, k, os, s, lg) == True{} : Bool}}
      r2

# ---- The end case ----

def pin_false(pin: Bool, +h: {Lg.implies(pin, False{}) == True{} : Bool}) -> {pin == False{} : Bool}:
  match pin:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

def end_case(sw: Bool, +pin: Bool, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +d: Nat, +ks: Nat, +k: Nat, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  +hv: {Lg.vIn(q, d, ks, k, mOf(sw, os), lg) == True{} : Bool},
  +hn: {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, q), d)) == True{} : Bool},
  +he: {Lg.endRule(mOf(sw, os), g, q, ks, k, s, lg) == True{} : Bool},
  +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool},
  +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool})
  -> {endOk(pin, g, s, lg, q, ks, k, os) == True{} : Bool}:
  match sw:
    case True{}:
      end_real(pin, g, s, lg, q, ks, k, os, he, hsw, pin_false(pin, hp))
    case False{}:
      end_open(pin, g, s, lg, q, d, ks, k, os, hv, hn, he)

def none_sym(+items: +List<Core.Sym>, +d: Nat, +e: {Gll.nthSym(items, d) == None{} : Maybe<&2, Core.Sym>}) -> {Lg.isNoneSym(Gll.nthSym(items, d)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(items, d), None{}, e) : {Lg.isNoneSym(_) == True{} : Bool}
  {==}

# ---- The rest of the forest ----

def RecTs(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +ts: +List<Core.Tree>, +d: Nat, +far: Nat, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>) -> Type:
  @+sw2: Bool -> {Lg.vIn(q, 1n+d, ks, far, mOf(sw2, os), lg) == True{} : Bool} -> {Lg.implies(sw2, Lg.opensReg(os, s)) == True{} : Bool} -> {pinOk(pin, sw2, pl, os, pred, g, input, s, lg) == True{} : Bool} ->
    Walked(g, s, lg, q, ks, ts, 1n+d, far, pin, os)

def assemble(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +pred: Gll.Pred, +input: +List<Nat>, +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +d: Nat, +k: Nat, +pin: Bool, +pl: +List<Lg.OpenI>, +os: +List<Lg.OpenI>,
  rec: RecTs(g, s, lg, pred, input, q, ks, ts, d, Nat.add(k, Core.width(Core.Node{q2, ch})), pin, pl, os),
  nx: Next(g, s, lg, pred, input, q, ks, q2, ch, d, k, pin, pl, os))
  -> Walked(g, s, lg, q, ks, Core.Node{q2, ch} <> ts, d, k, pin, os):
  match nx:
    case (sw2, (step, (vis, (hs2, (hp2, (oc, sc)))))):
      wnode_join(g, s, lg, q, ks, q2, ch, ts, d, k, pin, os, step, oc, sc, rec(sw2, vis, hs2, hp2))

# THE WALK: a forest read from k as the rest of production q from dot d, in a node from ks, at an
# item the run visited under the open calls os (or, after a split, under none).
law walk:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}
  for +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool}
  for +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}
  for +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool}
  for +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}
  for +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}
  for +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool}
  for +q: Nat
  for +d: Nat
  for +ks: Nat
  for +k: Nat
  for +sw: Bool
  for +pin: Bool
  for +pl: +List<Lg.OpenI>
  for +os: +List<Lg.OpenI>
  for +ie: {G.dropFrom(d, Core.rhsOf(g, q)) == items : +List<Core.Sym>}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  for +hv: {Lg.vIn(q, d, ks, k, mOf(sw, os), lg) == True{} : Bool}
  for +hsw: {Lg.implies(sw, Lg.opensReg(os, s)) == True{} : Bool}
  for +hp: {pinOk(pin, sw, pl, os, pred, g, input, s, lg) == True{} : Bool}
  for +ad: {Check.admitsAll(f, pred, input, k) == True{} : Bool}
  Walked(g, s, lg, q, ks, f, d, k, pin, os)

def walk(f, items, pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q, d, ks, k, sw, pin, pl, os, ie, r, hv, hsw, hp, ad):
  match f items:
    case Nil{} Nil{}:
      +m = {mOf(sw, os) : +List<Lg.OpenI>}
      +ok = item_at(lg, q, d, ks, k, m, pred, g, input, s, lg, h1, hv)
      +nn = G.nth_none(Core.rhsOf(g, q), d, ie)
      +ok2 = {(%nn : {Lg.itemRule(_, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool} ok) : {Lg.itemRule(None{}, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}}
      +em = {Check.emptyOk(d, q, ks, k, s) : Bool}
      +own = G.empty_own(d, q, ks, k, s, Lemma.and_true_left(em, Lg.endRule(m, g, q, ks, k, s, lg), ok2))
      +ended = end_case(sw, pin, g, s, lg, pred, input, q, d, ks, k, pl, os, hv, none_sym(Core.rhsOf(g, q), d, nn), Lemma.and_true_right_side(em, Lg.endRule(m, g, q, ks, k, s, lg), ok2), hsw, hp)
      {(own, ({==}, ended)) : Walked(g, s, lg, q, ks, [], d, k, pin, os)}
    case Nil{} Con{+y, +ys}:
      Empty.absurd(Walked(g, s, lg, q, ks, [], d, k, pin, os), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd(Walked(g, s, lg, q, ks, Core.Leaf{a} <> ts, d, k, pin, os), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      Empty.absurd(Walked(g, s, lg, q, ks, Core.Leaf{a} <> ts, d, k, pin, os), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +rest}:
      +m = {mOf(sw, os) : +List<Lg.OpenI>}
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k)) : Bool}
      +ea = Lemma.nat_eq_sound(a, t, Lemma.and_true_left(Nat.is_eq(a, t), more, r))
      +tk = G.token_here(input, k, a, t, ea, Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, r)))
      +rt = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, r))
      +ok = item_at(lg, q, d, ks, k, m, pred, g, input, s, lg, h1, hv)
      +ok2 = {(%G.nth_drop(Core.rhsOf(g, q), d, Core.Terminal{t}, rest, ie) : {Lg.itemRule(_, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}
        ok) : {Lg.itemRule(Some{Core.Terminal{t}}, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}}
      +both = implies_use(Core.tokIs(Core.tokAt(input, k), t), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s), Lg.vIn(q, 1n+d, ks, 1n+k, m, lg)), ok2, tk)
      wleaf_join(g, s, lg, q, ks, a, ts, d, k, pin, os, Lemma.and_true_left(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s), Lg.vIn(q, 1n+d, ks, 1n+k, m, lg), both),
        walk(ts, rest, pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q, 1n+d, ks, 1n+k, sw, pin, pl, os, G.drop_next(Core.rhsOf(g, q), d, Core.Terminal{t}, rest, ie), rt,
          Lemma.and_true_right_side(Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s), Lg.vIn(q, 1n+d, ks, 1n+k, m, lg), both), hsw, hp, ad))
    case Con{Core.Node{+q2, +ch}, +ts} Nil{}:
      Empty.absurd(Walked(g, s, lg, q, ks, Core.Node{q2, ch} <> ts, d, k, pin, os), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Terminal{+t}, +rest}:
      Empty.absurd(Walked(g, s, lg, q, ks, Core.Node{q2, ch} <> ts, d, k, pin, os), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      +m = {mOf(sw, os) : +List<Lg.OpenI>}
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +head = {Bool.and(Core.lhsIs(g, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch}))) : Bool}
      +own = {Bool.and(head, Core.reads(ch, g, Core.rhsOf(g, q2), input, k)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads(ts, g, rest, input, far), r)
      +hd = Lemma.and_true_left(head, Core.reads(ch, g, Core.rhsOf(g, q2), input, k), left)
      +lhs = Lemma.and_true_left(Core.lhsIs(g, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch})), hd)
      +nk = Lemma.and_true_right_side(Core.lhsIs(g, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch})), hd)
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, g, Core.rhsOf(g, q2), input, k), left)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, rest, input, far), r)
      +tok = Core.tokAt(input, k)
      +adh = {Gll.admits(pred, q2, tok) : Bool}
      +adc = {Check.admitsAll(ch, pred, input, k) : Bool}
      +adt = {Check.admitsAll(ts, pred, input, far) : Bool}
      +adr = Lemma.and_true_right_side(adh, Bool.and(adc, adt), ad)
      +nd = G.nth_drop(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, rest, ie)
      +ok = {(%nd : {Lg.itemRule(_, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}
        item_at(lg, q, d, ks, k, m, pred, g, input, s, lg, h1, hv)) : {Lg.itemRule(Some{Core.Nonterminal{x, need}}, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}}
      +sr = {(%nd : {Lg.splitRule(_, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}
        split_at(lg, q, d, ks, k, m, pred, g, input, s, lg, h6, hv)) : {Lg.splitRule(Some{Core.Nonterminal{x, need}}, pred, g, input, q, d, ks, k, m, s, lg) == True{} : Bool}}
      assemble(g, s, lg, pred, input, q, ks, q2, ch, ts, d, k, pin, pl, os,
        +sw2 => v => hs2 => hp2 => walk(ts, rest, pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q, 1n+d, ks, far, sw2, pin, pl, os,
          G.drop_next(Core.rhsOf(g, q), d, Core.Nonterminal{x, need}, rest, ie), rt, v, hs2, hp2, Lemma.and_true_right_side(adc, adt, adr)),
        node_case(Lg.fastOk(pred, g, input, x, q, d, ks, k, m, lg), Lg.stpOk(g, x, q, d, ks, k, m, s, lg), g, s, lg, pred, input, q, ks, q2, ch, d, k, x, need, rest, sw, pin, pl, os,
          h2, h3, h4, h5, h78, ie, lhs, nk, Lemma.and_true_left(adh, Bool.and(adc, adt), ad), hsw, hp, {==}, {==}, ok, sr,
          pin_rule_of(pin, sw, g, s, lg, pred, input, q, d, ks, k, x, need, rest, pl, os, ie, hv, hp),
          +oc => +pc => +plc => v => hpc => walk(ch, Core.rhsOf(g, q2), pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q2, 0n, k, k, False{}, pc, plc, oc, {==}, rc, v, {==}, hpc,
            Lemma.and_true_left(adc, adt, adr))))

# ======== THE THEOREM ========

def root_join(+g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ch: +List<Core.Tree>, +pin: Bool, +os: +List<Lg.OpenI>,
  w: Walked(g, s, lg, q, 0n, ch, 0n, 0n, pin, os)) -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match w:
    case (o, (st, e)):
      G.all_in_app(Core.own(q, ch, 0n, 0n, 0n), List.append(&2, Core.Bsr, Core.steps(ch, 0n), []), Check.stepsOf(s), o, G.all_in_app(Core.steps(ch, 0n), [], Check.stepsOf(s), st, {==}))

def Hs(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>) -> Type:
  {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool} & {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool} &
  {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool} & {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool} &
  {Lg.stampsOk(lg, lg) == True{} : Bool} & {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool} & {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool}

def root_split2(+os3: +List<Lg.OpenI>, +p: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ch: +List<Core.Tree>,
  +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}, +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}, +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool},
  +lhs: {Core.lhsIs(g, q, start) == True{} : Bool}, +adh: {Gll.admits(pred, q, Core.tokAt(input, 0n)) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, 0n) == True{} : Bool}, +adc: {Check.admitsAll(ch, pred, input, 0n) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n)) == Some{p} : Maybe<&2, Nat>},
  +hv3: {Lg.vIn(p, 0n, 0n, 0n, os3, lg) == True{} : Bool})
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  +ep = one_is(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), p, Gll.Desc{q, 0n, 0n, 0n}, emo, seed_in(g, q, start, 0n, 0n, pred, Core.tokAt(input, 0n), lhs, adh))
  +hv = {(%Equal.sym(Nat, q, p, ep) : {Lg.vIn(_, 0n, 0n, 0n, os3, lg) == True{} : Bool} hv3) : {Lg.vIn(q, 0n, 0n, 0n, os3, lg) == True{} : Bool}}
  root_join(g, s, lg, q, ch, False{}, os3, walk(ch, Core.rhsOf(g, q), pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q, 0n, 0n, 0n, False{}, False{}, [], os3, {==}, rc, hv, {==}, {==}, adc))

def root_split_w(+p: Nat, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ch: +List<Core.Tree>,
  +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}, +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}, +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool},
  +lhs: {Core.lhsIs(g, q, start) == True{} : Bool}, +adh: {Gll.admits(pred, q, Core.tokAt(input, 0n)) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, 0n) == True{} : Bool}, +adc: {Check.admitsAll(ch, pred, input, 0n) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n)) == Some{p} : Maybe<&2, Nat>},
  w: SplitW(p, start, 0n, g, s, lg))
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match w:
    case (os3, (hv3, hs3)):
      root_split2(os3, p, pred, g, start, input, s, lg, q, ch, h1, h2, h3, h4, h5, h6, h78, lhs, adh, rc, adc, emo, hv3)

def root_split(mo: Maybe<&2, Nat>, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ch: +List<Core.Tree>,
  +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}, +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}, +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool},
  +lhs: {Core.lhsIs(g, q, start) == True{} : Bool}, +adh: {Gll.admits(pred, q, Core.tokAt(input, 0n)) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, 0n) == True{} : Bool}, +adc: {Check.admitsAll(ch, pred, input, 0n) == True{} : Bool},
  +emo: {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n)) == mo : Maybe<&2, Nat>},
  +sp: {Lg.splitOk(mo, start, 0n, g, s, lg) == True{} : Bool})
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match mo:
    case None{}:
      Empty.absurd({Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}, Lemma.false_is_not_true(sp))
    case Some{+p}:
      root_split_w(p, pred, g, start, input, s, lg, q, ch, h1, h2, h3, h4, h5, h6, h78, lhs, adh, rc, adc, emo, split_find(lg, p, start, 0n, g, s, lg, sp))

def root_pick(+pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +ch: +List<Core.Tree>,
  +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}, +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}, +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool},
  +lhs: {Core.lhsIs(g, q, start) == True{} : Bool}, +adh: {Gll.admits(pred, q, Core.tokAt(input, 0n)) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, 0n) == True{} : Bool}, +adc: {Check.admitsAll(ch, pred, input, 0n) == True{} : Bool},
  cases: Either<{Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), s) == True{} : Bool}, {Lg.splitOk(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n)), start, 0n, g, s, lg) == True{} : Bool}>)
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match cases:
    case Inl{+al}:
      +seen = G.seed_seen(g, q, start, 0n, 0n, s, pred, Core.tokAt(input, 0n), lhs, adh, al)
      +vis = desc_visit(Check.seenOf(s), Gll.Desc{q, 0n, 0n, 0n}, lg, h2, seen)
      root_join(g, s, lg, q, ch, False{}, [], walk(ch, Core.rhsOf(g, q), pred, g, input, s, lg, h1, h2, h3, h4, h5, h6, h78, q, 0n, 0n, 0n, False{}, False{}, [], [], {==}, rc, vis, {==}, {==}, adc))
    case Inr{+sp}:
      root_split(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n)), pred, g, start, input, s, lg, q, ch, h1, h2, h3, h4, h5, h6, h78, lhs, adh, rc, adc, {==}, sp)

def root_node(+q: Nat, +ch: +List<Core.Tree>, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +root: {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool},
  +rr: {Core.reads([Core.Node{q, ch}], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +ad: {Check.admitsAll([Core.Node{q, ch}], pred, input, 0n) == True{} : Bool},
  +h1: {Lg.itemsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h2: {Lg.descsOk(Check.seenOf(s), lg) == True{} : Bool},
  +h3: {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool}, +h4: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool},
  +h5: {Lg.stampsOk(lg, lg) == True{} : Bool}, +h6: {Lg.splitsOk(lg, pred, g, input, s, lg) == True{} : Bool}, +h78: {Lg.stamps78(lg, pred, g, input, s, lg) == True{} : Bool})
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  +w = {Core.width(Core.Node{q, ch}) : Nat}
  +head = {Bool.and(Core.lhsIs(g, q, start), True{}) : Bool}
  +own = {Bool.and(head, Core.reads(ch, g, Core.rhsOf(g, q), input, 0n)) : Bool}
  +left = Lemma.and_true_left(own, Core.reads([], g, [], input, Nat.add(0n, w)), rr)
  +lhs = Lemma.and_true_left(Core.lhsIs(g, q, start), True{}, Lemma.and_true_left(head, Core.reads(ch, g, Core.rhsOf(g, q), input, 0n), left))
  +rc = Lemma.and_true_right_side(head, Core.reads(ch, g, Core.rhsOf(g, q), input, 0n), left)
  +adh = {Gll.admits(pred, q, Core.tokAt(input, 0n)) : Bool}
  +adc = {Check.admitsAll(ch, pred, input, 0n) : Bool}
  +adr = Lemma.and_true_right_side(adh, Bool.and(adc, True{}), ad)
  +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n) : +List<Gll.Desc>}
  root_pick(pred, g, start, input, s, lg, q, ch, h1, h2, h3, h4, h5, h6, h78, lhs, Lemma.and_true_left(adh, Bool.and(adc, True{}), ad), rc, Lemma.and_true_left(adc, True{}, adr),
    Lemma.or_true_cases(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), start, 0n, g, s, lg), cluster_at(Check.clustersOf(s), Gll.CKey{start, 0n}, pred, g, input, s, lg, h4, root)))

def root_hs(+q: Nat, +ch: +List<Core.Tree>, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +root: {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool},
  +rr: {Core.reads([Core.Node{q, ch}], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +ad: {Check.admitsAll([Core.Node{q, ch}], pred, input, 0n) == True{} : Bool},
  hs: Hs(pred, g, input, s, lg))
  -> {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match hs:
    case (h1, (h2, (h3, (h4, (h5, (h6, h78)))))):
      root_node(q, ch, pred, g, start, input, s, lg, root, rr, ad, h1, h2, h3, h4, h5, h6, h78)

def root_parts(tree: Core.Tree, +pred: Gll.Pred, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +root: {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool},
  +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool},
  hs: Hs(pred, g, input, s, lg))
  -> {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(s)) == True{} : Bool}:
  match tree:
    case Core.Leaf{+a}:
      Empty.absurd({Core.allIn(Core.steps([Core.Leaf{a}], 0n), Check.stepsOf(s)) == True{} : Bool}, Lemma.false_is_not_true(rr))
    case Core.Node{+q, +ch}:
      root_hs(q, ch, pred, g, start, input, s, lg, root, rr, ad, hs)

# THE LAZY PARSER'S RUN MISSES NOTHING, GIVEN ITS LOG'S CHECKS. A finished run whose log passes
# the eight checks (LAZY_LOG.bend, `checks`) and that has the start symbol's cluster holds every
# step of every parse tree whose nodes the predictor admits.
law lazy_walk_complete:
  for tree: Core.Tree
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +hc: {Lg.checks(pred, g, input, s, lg) == True{} : Bool}
  for +root: {Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)) == True{} : Bool}
  for +rr: {Core.reads([tree], g, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +ad: {Check.admitsAll([tree], pred, input, 0n) == True{} : Bool}
  {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(s)) == True{} : Bool}

def lazy_walk_complete(tree, pred, g, start, input, s, lg, hc, root, rr, ad):
  root_parts(tree, pred, g, start, input, s, lg, root, rr, ad, ch_parts(pred, g, input, s, lg, hc))
