import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_GLL.bend as G
import ./PROOF_LL1.bend as PL
import ./PROOF_COVER.bend as PC
import ./PROOF_PRUNE.bend as PP
import ./PROOF_INLINE.bend as PI
import ./PROOF_ABSTRACT.bend as PA

# LOOP IS A COVER. For X = B (production pb) and X = X R (production pr), X's only productions,
# with every production of R starting with a terminal, the grammar `loop` makes (pb and pr
# killed; X = B L at |G|, L = R L at |G| + 1, L = ε at |G| + 2) covers G.
#
# A parse tree maps by its spine: X = X R … X R over X = B becomes X = B L with one L = R L per
# round, left to right, and L = ε last. The map takes the rounds still to come as an argument
# (`acc`): a node of pr maps its left child with one more round in front of acc, a node of pb
# puts acc after B. So every round's L node is a subtree of the one F tree, and the steps of a
# node of pr come back from its round's step through the roots (COVER.bend, `rootsAfter`): the
# step of X = B L after L, extended by each L = R L before it.

# ======== THE MAP ========

def lnt(+l: Nat) -> Core.Sym:
  Core.Nonterminal{l, Core.Anything{}}

# L = ε: no round left.
def emptyL(+sz: Nat) -> Core.Tree:
  Core.Node{1n+(1n+sz), []}

def headT(xs: +List<Core.Tree>) -> Core.Tree:
  match xs:
    case Nil{}:
      Core.Leaf{0n}
    case Con{+t, rest}:
      t

def secondT(xs: +List<Core.Tree>) -> Core.Tree:
  match xs:
    case Nil{}:
      Core.Leaf{0n}
    case Con{t, +rest}:
      headT(rest)

def pickR(isR: Bool, +q: Nat, +mch: +List<Core.Tree>, +rch: +List<Core.Tree>) -> Core.Tree:
  match isR:
    case True{}:
      headT(rch)
    case False{}:
      Core.Node{q, mch}

# A node with its children mapped (mch, with no round to come; rch, with this node's round in
# front of acc): of pb, X = B L with acc as L; of pr, its left child's image; else itself.
def pickL(isB: Bool, isR: Bool, +q: Nat, +mch: +List<Core.Tree>, +rch: +List<Core.Tree>, +acc: Core.Tree, +sz: Nat) -> Core.Tree:
  match isB:
    case True{}:
      Core.Node{sz, List.append(&2, Core.Tree, mch, [acc])}
    case False{}:
      pickR(isR, q, mch, rch)

def mapL(f: +List<Core.Tree>, +acc: Core.Tree, +pb: Nat, +pr: Nat, +sz: Nat) -> +List<Core.Tree>:
  match f:
    case Nil{}:
      []
    case Con{Core.Leaf{+a}, ts}:
      Core.Leaf{a} <> mapL(ts, emptyL(sz), pb, pr, sz)
    case Con{Core.Node{+q, +ch}, ts}:
      pickL(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, mapL(ch, emptyL(sz), pb, pr, sz),
        mapL(ch, Core.Node{1n+sz, [secondT(mapL(ch, emptyL(sz), pb, pr, sz)), acc]}, pb, pr, sz), acc, sz) <> mapL(ts, emptyL(sz), pb, pr, sz)

# The round of a node of pr, in front of acc: L = R L with R's image.
def roundOf(ch: +List<Core.Tree>, +acc: Core.Tree, +pb: Nat, +pr: Nat, +sz: Nat) -> Core.Tree:
  Core.Node{1n+sz, [secondT(mapL(ch, emptyL(sz), pb, pr, sz)), acc]}

def isX(f: +List<Core.Tree>, +pb: Nat, +pr: Nat) -> Bool:
  match f:
    case Con{Core.Node{+q, ch}, ts}:
      Bool.or(Nat.is_eq(q, pb), Nat.is_eq(q, pr))
    case _:
      False{}

def chOf(f: +List<Core.Tree>) -> +List<Core.Tree>:
  match f:
    case Con{Core.Node{q, +ch}, ts}:
      ch
    case _:
      []

def headF(f: +List<Core.Tree>) -> +List<Core.Tree>:
  match f:
    case Nil{}:
      []
    case Con{+t, ts}:
      [t]

# ======== F ========

def fL(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat) -> +List<Core.Production>:
  C.grammarPart(C.loop(g, x, pb, pr, l, dead))

def kL(+g: +List<Core.Production>, +pb: Nat, +pr: Nat, +dead: Nat) -> +List<Core.Production>:
  C.killAll([pb, pr], g, dead)

def tL(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat) -> +List<Core.Production>:
  [Core.Production{x, List.append(&2, Core.Sym, Core.rhsOf(g, pb), [lnt(l)])},
   Core.Production{l, List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, pr)), [lnt(l)])},
   Core.Production{l, []}]

law f_eq:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {fL(g, x, pb, pr, l, dead) == List.append(&2, Core.Production, kL(g, pb, pr, dead), tL(g, x, pb, pr, l)) : +List<Core.Production>}

def f_eq(g, x, pb, pr, l, dead):
  {==}

def ekL(+g: +List<Core.Production>, +pb: Nat, +pr: Nat, +dead: Nat) -> {List.length(&2, Core.Production, kL(g, pb, pr, dead)) == List.length(&2, Core.Production, g) : Nat}:
  PA.length_killAll([pb, pr], g, dead)

law f_rhs_new:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +j: Nat
  {Core.rhsOf(fL(g, x, pb, pr, l, dead), Nat.add(List.length(&2, Core.Production, g), j)) == Core.rhsOf(tL(g, x, pb, pr, l), j) : +List<Core.Sym>}

def f_rhs_new(g, x, pb, pr, l, dead, j):
  +kk = {kL(g, pb, pr, dead) : +List<Core.Production>}
  +b = {tL(g, x, pb, pr, l) : +List<Core.Production>}
  +f = {List.append(&2, Core.Production, kk, b) : +List<Core.Production>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(f, Nat.add(List.length(&2, Core.Production, g), j)), Core.rhsOf(f, Nat.add(List.length(&2, Core.Production, kk), j)), Core.rhsOf(b, j),
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(f, Nat.add(v, j)), List.length(&2, Core.Production, g), List.length(&2, Core.Production, kk), Equal.sym(Nat, List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ekL(g, pb, pr, dead))),
    PI.rhs_app_new(kk, b, j))

law f_lhs_new:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +j: Nat
  for +id: Nat
  {Core.lhsIs(fL(g, x, pb, pr, l, dead), Nat.add(List.length(&2, Core.Production, g), j), id) == Core.lhsIs(tL(g, x, pb, pr, l), j, id) : Bool}

def f_lhs_new(g, x, pb, pr, l, dead, j, id):
  +kk = {kL(g, pb, pr, dead) : +List<Core.Production>}
  +b = {tL(g, x, pb, pr, l) : +List<Core.Production>}
  +f = {List.append(&2, Core.Production, kk, b) : +List<Core.Production>}
  Equal.trans(Bool, Core.lhsIs(f, Nat.add(List.length(&2, Core.Production, g), j), id), Core.lhsIs(f, Nat.add(List.length(&2, Core.Production, kk), j), id), Core.lhsIs(b, j, id),
    Equal.cong(Nat, Bool, v => Core.lhsIs(f, Nat.add(v, j), id), List.length(&2, Core.Production, g), List.length(&2, Core.Production, kk), Equal.sym(Nat, List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ekL(g, pb, pr, dead))),
    PI.lhs_app_new(kk, b, j, id))

# The three new positions, as the map writes them.
def at0(+sz: Nat) -> {sz == Nat.add(sz, 0n) : Nat}:
  Equal.sym(Nat, Nat.add(sz, 0n), sz, Lemma.add_zero_right(sz))

def at1(+sz: Nat) -> {1n+sz == Nat.add(sz, 1n) : Nat}:
  Equal.sym(Nat, Nat.add(sz, 1n), 1n+sz, Lemma.add_one_right(sz))

def at2(+sz: Nat) -> {1n+(1n+sz) == Nat.add(sz, 2n) : Nat}:
  Equal.sym(Nat, Nat.add(sz, 2n), 1n+(1n+sz),
    Equal.trans(Nat, Nat.add(sz, 2n), 1n+Nat.add(sz, 1n), 1n+(1n+sz), Lemma.add_succ_right(sz, 1n),
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(sz, 1n), 1n+sz, Lemma.add_one_right(sz))))

law fx_rhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.rhsOf(fL(g, x, pb, pr, l, dead), List.length(&2, Core.Production, g)) == List.append(&2, Core.Sym, Core.rhsOf(g, pb), [lnt(l)]) : +List<Core.Sym>}

def fx_rhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(f, sz), Core.rhsOf(f, Nat.add(sz, 0n)), List.append(&2, Core.Sym, Core.rhsOf(g, pb), [lnt(l)]),
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(f, v), sz, Nat.add(sz, 0n), at0(sz)), f_rhs_new(g, x, pb, pr, l, dead, 0n))

law fx_lhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.lhsIs(fL(g, x, pb, pr, l, dead), List.length(&2, Core.Production, g), x) == True{} : Bool}

def fx_lhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(Bool, Core.lhsIs(f, sz, x), Core.lhsIs(f, Nat.add(sz, 0n), x), True{},
    Equal.cong(Nat, Bool, v => Core.lhsIs(f, v, x), sz, Nat.add(sz, 0n), at0(sz)),
    Equal.trans(Bool, Core.lhsIs(f, Nat.add(sz, 0n), x), Nat.is_eq(x, x), True{}, f_lhs_new(g, x, pb, pr, l, dead, 0n, x), Lemma.nat_eq_refl(x)))

law fl_rhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.rhsOf(fL(g, x, pb, pr, l, dead), 1n+List.length(&2, Core.Production, g)) == List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, pr)), [lnt(l)]) : +List<Core.Sym>}

def fl_rhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(f, 1n+sz), Core.rhsOf(f, Nat.add(sz, 1n)), List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, pr)), [lnt(l)]),
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(f, v), 1n+sz, Nat.add(sz, 1n), at1(sz)), f_rhs_new(g, x, pb, pr, l, dead, 1n))

law fl_lhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.lhsIs(fL(g, x, pb, pr, l, dead), 1n+List.length(&2, Core.Production, g), l) == True{} : Bool}

def fl_lhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(Bool, Core.lhsIs(f, 1n+sz, l), Core.lhsIs(f, Nat.add(sz, 1n), l), True{},
    Equal.cong(Nat, Bool, v => Core.lhsIs(f, v, l), 1n+sz, Nat.add(sz, 1n), at1(sz)),
    Equal.trans(Bool, Core.lhsIs(f, Nat.add(sz, 1n), l), Nat.is_eq(l, l), True{}, f_lhs_new(g, x, pb, pr, l, dead, 1n, l), Lemma.nat_eq_refl(l)))

law fe_rhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.rhsOf(fL(g, x, pb, pr, l, dead), 1n+(1n+List.length(&2, Core.Production, g))) == [] : +List<Core.Sym>}

def fe_rhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(f, 1n+(1n+sz)), Core.rhsOf(f, Nat.add(sz, 2n)), [],
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(f, v), 1n+(1n+sz), Nat.add(sz, 2n), at2(sz)), f_rhs_new(g, x, pb, pr, l, dead, 2n))

law fe_lhs:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  {Core.lhsIs(fL(g, x, pb, pr, l, dead), 1n+(1n+List.length(&2, Core.Production, g)), l) == True{} : Bool}

def fe_lhs(g, x, pb, pr, l, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  Equal.trans(Bool, Core.lhsIs(f, 1n+(1n+sz), l), Core.lhsIs(f, Nat.add(sz, 2n), l), True{},
    Equal.cong(Nat, Bool, v => Core.lhsIs(f, v, l), 1n+(1n+sz), Nat.add(sz, 2n), at2(sz)),
    Equal.trans(Bool, Core.lhsIs(f, Nat.add(sz, 2n), l), Nat.is_eq(l, l), True{}, f_lhs_new(g, x, pb, pr, l, dead, 2n, l), Lemma.nat_eq_refl(l)))

# Old productions keep their right sides, and, unless killed, their left sides.
law f_rhs_old:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +q: Nat
  for +hb: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  {Core.rhsOf(fL(g, x, pb, pr, l, dead), q) == Core.rhsOf(g, q) : +List<Core.Sym>}

def f_rhs_old(g, x, pb, pr, l, dead, q, hb):
  +kk = {kL(g, pb, pr, dead) : +List<Core.Production>}
  +b = {tL(g, x, pb, pr, l) : +List<Core.Production>}
  +hbk = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, kk)), C.below(q, List.length(&2, Core.Production, g)), True{},
    Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ekL(g, pb, pr, dead)), hb)
  Equal.trans(+List<Core.Sym>, Core.rhsOf(List.append(&2, Core.Production, kk, b), q), Core.rhsOf(kk, q), Core.rhsOf(g, q), PI.rhs_app_old(kk, b, q, hbk), PA.rhs_killAll([pb, pr], g, dead, q))

law f_lhs_old:
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +q: Nat
  for +id: Nat
  for +hb: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  for +n1: {Nat.is_eq(q, pb) == False{} : Bool}
  for +n2: {Nat.is_eq(q, pr) == False{} : Bool}
  {Core.lhsIs(fL(g, x, pb, pr, l, dead), q, id) == Core.lhsIs(g, q, id) : Bool}

def f_lhs_old(g, x, pb, pr, l, dead, q, id, hb, n1, n2):
  +kk = {kL(g, pb, pr, dead) : +List<Core.Production>}
  +b = {tL(g, x, pb, pr, l) : +List<Core.Production>}
  +hbk = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, kk)), C.below(q, List.length(&2, Core.Production, g)), True{},
    Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ekL(g, pb, pr, dead)), hb)
  +p2 = {PA.posHere(Nat.is_eq(q, pr), None{}) : Maybe<&2, Nat>}
  +hn0 = Equal.trans(Bool, PA.isNone(PA.posIn([pb, pr], q)), PA.isNone(PA.posHere(False{}, p2)), True{},
    Equal.cong(Bool, Bool, v => PA.isNone(PA.posHere(v, p2)), Nat.is_eq(q, pb), False{}, n1),
    Equal.trans(Bool, PA.isNone(PA.posHere(False{}, p2)), PA.isNone(PA.posNext(PA.posHere(False{}, None{}))), True{},
      Equal.cong(Bool, Bool, v => PA.isNone(PA.posNext(PA.posHere(v, None{}))), Nat.is_eq(q, pr), False{}, n2), {==}))
  Equal.trans(Bool, Core.lhsIs(List.append(&2, Core.Production, kk, b), q, id), Core.lhsIs(kk, q, id), Core.lhsIs(g, q, id), PI.lhs_app_old(kk, b, q, id, hbk), PA.lhs_killAll_none([pb, pr], g, dead, q, id, hn0))

# ======== WHAT LOOP ASKS ========

def ok_lhs_b(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {Core.lhsIs(g, pb, x) == True{} : Bool}:
  +a = {Bool.and(Core.lhsIs(g, pb, x), Core.lhsIs(g, pr, x)) : Bool}
  +b = {Bool.and(Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))), Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n))) : Bool}
  Lemma.and_true_left(Core.lhsIs(g, pb, x), Core.lhsIs(g, pr, x), Lemma.and_true_left(a, b, ok))

def ok_lhs_r(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {Core.lhsIs(g, pr, x) == True{} : Bool}:
  +a = {Bool.and(Core.lhsIs(g, pb, x), Core.lhsIs(g, pr, x)) : Bool}
  +b = {Bool.and(Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))), Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n))) : Bool}
  Lemma.and_true_right_side(Core.lhsIs(g, pb, x), Core.lhsIs(g, pr, x), Lemma.and_true_left(a, b, ok))

def ok_rest(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool})
  -> {Bool.and(Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))), Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n))) == True{} : Bool}:
  +a = {Bool.and(Core.lhsIs(g, pb, x), Core.lhsIs(g, pr, x)) : Bool}
  +b = {Bool.and(Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))), Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n))) : Bool}
  Lemma.and_true_right_side(a, b, ok)

def ok_ne(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {Bool.not(Nat.is_eq(pb, pr)) == True{} : Bool}:
  +c = {Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))) : Bool}
  +d = {Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n)) : Bool}
  Lemma.and_true_left(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb)), Lemma.and_true_left(c, d, ok_rest(g, x, pb, pr, ok)))

def ok_one(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {C.oneItem(Core.rhsOf(g, pb)) == True{} : Bool}:
  +c = {Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))) : Bool}
  +d = {Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n)) : Bool}
  Lemma.and_true_right_side(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb)), Lemma.and_true_left(c, d, ok_rest(g, x, pb, pr, ok)))

def ok_shape(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {C.recShape(Core.rhsOf(g, pr), x, g) == True{} : Bool}:
  +c = {Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))) : Bool}
  +d = {Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n)) : Bool}
  Lemma.and_true_left(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n), Lemma.and_true_right_side(c, d, ok_rest(g, x, pb, pr, ok)))

def ok_only(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}) -> {C.onlyTwo(g, x, pb, pr, 0n) == True{} : Bool}:
  +c = {Bool.and(Bool.not(Nat.is_eq(pb, pr)), C.oneItem(Core.rhsOf(g, pb))) : Bool}
  +d = {Bool.and(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n)) : Bool}
  Lemma.and_true_right_side(C.recShape(Core.rhsOf(g, pr), x, g), C.onlyTwo(g, x, pb, pr, 0n), Lemma.and_true_right_side(c, d, ok_rest(g, x, pb, pr, ok)))

def or_not_true(b: Bool, +c: Bool, +h: {Bool.or(Bool.not(b), c) == True{} : Bool}, +hb: {b == True{} : Bool}) -> {c == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd({c == True{} : Bool}, Lemma.false_is_not_true(hb))

# A production of x is pb or pr.
law only_at:
  for g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +i: Nat
  for q: Nat
  for +h: {C.onlyTwo(g, x, pb, pr, i) == True{} : Bool}
  for +lh: {Core.lhsIs(g, q, x) == True{} : Bool}
  {Bool.or(Nat.is_eq(Nat.add(i, q), pb), Nat.is_eq(Nat.add(i, q), pr)) == True{} : Bool}

def only_at(g, x, pb, pr, i, q, h, lh):
  match g q:
    case Nil{} _:
      Empty.absurd({Bool.or(Nat.is_eq(Nat.add(i, q), pb), Nat.is_eq(Nat.add(i, q), pr)) == True{} : Bool}, Lemma.false_is_not_true(lh))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +c = {Bool.or(Nat.is_eq(i, pb), Nat.is_eq(i, pr)) : Bool}
      +hc = or_not_true(Nat.is_eq(lhs, x), c, Lemma.and_true_left(Bool.or(Bool.not(Nat.is_eq(lhs, x)), c), C.onlyTwo(rest, x, pb, pr, 1n+i), h), lh)
      Equal.trans(Bool, Bool.or(Nat.is_eq(Nat.add(i, 0n), pb), Nat.is_eq(Nat.add(i, 0n), pr)), c, True{},
        Equal.cong(Nat, Bool, v => Bool.or(Nat.is_eq(v, pb), Nat.is_eq(v, pr)), Nat.add(i, 0n), i, Lemma.add_zero_right(i)), hc)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +c = {Bool.or(Nat.is_eq(i, pb), Nat.is_eq(i, pr)) : Bool}
      +ih = only_at(rest, x, pb, pr, 1n+i, n, Lemma.and_true_right_side(Bool.or(Bool.not(Nat.is_eq(lhs, x)), c), C.onlyTwo(rest, x, pb, pr, 1n+i), h), lh)
      Equal.trans(Bool, Bool.or(Nat.is_eq(Nat.add(i, 1n+n), pb), Nat.is_eq(Nat.add(i, 1n+n), pr)), Bool.or(Nat.is_eq(1n+Nat.add(i, n), pb), Nat.is_eq(1n+Nat.add(i, n), pr)), True{},
        Equal.cong(Nat, Bool, v => Bool.or(Nat.is_eq(v, pb), Nat.is_eq(v, pr)), Nat.add(i, 1n+n), 1n+Nat.add(i, n), Lemma.add_succ_right(i, n)), ih)

# A production of r starts with a terminal.
law rounds_at:
  for g: +List<Core.Production>
  for +r: Nat
  for q: Nat
  for +h: {C.roundsRead(g, r) == True{} : Bool}
  for +lh: {Core.lhsIs(g, q, r) == True{} : Bool}
  {C.startsT(Core.rhsOf(g, q)) == True{} : Bool}

def rounds_at(g, r, q, h, lh):
  match g q:
    case Nil{} _:
      Empty.absurd({C.startsT([]) == True{} : Bool}, Lemma.false_is_not_true(lh))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      or_not_true(Nat.is_eq(lhs, r), C.startsT(rhs), Lemma.and_true_left(Bool.or(Bool.not(Nat.is_eq(lhs, r)), C.startsT(rhs)), C.roundsRead(rest, r), h), lh)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      rounds_at(rest, r, n, Lemma.and_true_right_side(Bool.or(Bool.not(Nat.is_eq(lhs, r)), C.startsT(rhs)), C.roundsRead(rest, r), h), lh)

# ======== THE IMAGE READS WHAT THE TREE READ ========

def szG(+g: +List<Core.Production>) -> Nat:
  List.length(&2, Core.Production, g)

def eG(+g: +List<Core.Production>) -> Core.Tree:
  emptyL(szG(g))

def mapG(f: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +pb: Nat, +pr: Nat) -> +List<Core.Tree>:
  mapL(f, acc, pb, pr, szG(g))

def roundG(ch: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +pb: Nat, +pr: Nat) -> Core.Tree:
  roundOf(ch, acc, pb, pr, szG(g))

# L = ε reads nothing, anywhere.
def e_reads(+g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +p: Nat)
  -> {Core.reads([eG(g)], fL(g, x, pb, pr, l, dead), [lnt(l)], input, p) == True{} : Bool}:
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  +le = {1n+(1n+szG(g)) : Nat}
  +re = Equal.trans(Bool, Core.reads([], f, Core.rhsOf(f, le), input, p), Core.reads([], f, [], input, p), True{},
    Equal.cong(+List<Core.Sym>, Bool, v => Core.reads([], f, v, input, p), Core.rhsOf(f, le), [], fe_rhs(g, x, pb, pr, l, dead)), {==})
  Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, le, l), True{}), Core.reads([], f, Core.rhsOf(f, le), input, p)), True{},
    Lemma.and_true_intro(Bool.and(Core.lhsIs(f, le, l), True{}), Core.reads([], f, Core.rhsOf(f, le), input, p),
      Lemma.and_true_intro(Core.lhsIs(f, le, l), True{}, fe_lhs(g, x, pb, pr, l, dead), {==}), re), {==})

# Where a forest ends depends on its leaves only.
def end_leaves(+a: +List<Core.Tree>, +b: +List<Core.Tree>, +k: Nat, +lv: {Core.leaves(a) == Core.leaves(b) : +List<Nat>}) -> {G.endOf(a, k) == G.endOf(b, k) : Nat}:
  Equal.trans(Nat, G.endOf(a, k), Nat.add(k, List.length(&2, Nat, Core.leaves(a))), G.endOf(b, k), G.end_eq(a, k),
    Equal.trans(Nat, Nat.add(k, List.length(&2, Nat, Core.leaves(a))), Nat.add(k, List.length(&2, Nat, Core.leaves(b))), G.endOf(b, k),
      Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves(a), Core.leaves(b), lv), Equal.sym(Nat, G.endOf(b, k), Nat.add(k, List.length(&2, Nat, Core.leaves(b))), G.end_eq(b, k))))

def end_same(+mch: +List<Core.Tree>, +ch: +List<Core.Tree>, +q: Nat, +k: Nat, +lv: {Core.leaves(mch) == Core.leaves(ch) : +List<Nat>})
  -> {G.endOf(mch, k) == Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}:
  Equal.trans(Nat, G.endOf(mch, k), G.endOf(ch, k), Nat.add(k, Core.width(Core.Node{q, ch})), end_leaves(mch, ch, k, lv), G.end_node(q, ch, k))

# What the map gives an X node with acc to come: a node of X = B L whose children read
# X = B L's right side and spell the node's leaves, then acc's.
def XOutN(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  &kids: +List<Core.Tree> ->
    {pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, acc, g, pb, pr), g, pb, pr), acc, szG(g)) == Core.Node{szG(g), kids} : Core.Tree} &
    ({Core.reads(kids, fL(g, x, pb, pr, l, dead), Core.rhsOf(fL(g, x, pb, pr, l, dead), szG(g)), input, k) == True{} : Bool} &
     {Core.leaves(kids) == List.append(&2, Nat, Core.leaves(ch), Core.leaves([acc])) : +List<Nat>})

# What the reads law gives a node and the forest after it.
def ROutN(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.reads(pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, eG(g), g, pb, pr), g, pb, pr), eG(g), szG(g)) <> mapG(ts, eG(g), g, pb, pr),
     fL(g, x, pb, pr, l, dead), Core.Nonterminal{id, need} <> more, input, k) == True{} : Bool} &
  ({Core.leaves(pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, eG(g), g, pb, pr), g, pb, pr), eG(g), szG(g)) <> mapG(ts, eG(g), g, pb, pr)) ==
      List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)) : +List<Nat>} &
   ({Bool.or(b1, b2) == True{} : Bool} -> XOutN(b1, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k)))

# What it gives any forest.
def XOut(+f: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  &kids: +List<Core.Tree> ->
    {headT(mapG(f, acc, g, pb, pr)) == Core.Node{szG(g), kids} : Core.Tree} &
    ({Core.reads(kids, fL(g, x, pb, pr, l, dead), Core.rhsOf(fL(g, x, pb, pr, l, dead), szG(g)), input, k) == True{} : Bool} &
     {Core.leaves(kids) == List.append(&2, Nat, Core.leaves(chOf(f)), Core.leaves([acc])) : +List<Nat>})

def ROut(+f: +List<Core.Tree>, +items: +List<Core.Sym>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.reads(mapG(f, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), items, input, k) == True{} : Bool} &
  ({Core.leaves(mapG(f, eG(g), g, pb, pr)) == Core.leaves(f) : +List<Nat>} &
   ({isX(f, pb, pr) == True{} : Bool} -> XOut(f, acc, g, x, pb, pr, l, dead, input, k)))

# The facts of one node of G, as reads gives them.
def readsNode(+f: +List<Core.Production>, +q: Nat, +id: Nat, +need: Core.Need, +ch: +List<Core.Tree>, +more: +List<Core.Sym>, +ts: +List<Core.Tree>, +input: +List<Nat>, +k: Nat, +mch: +List<Core.Tree>, +mts: +List<Core.Tree>, +w: Nat,
  +lf: {Core.lhsIs(f, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, w) == True{} : Bool},
  +rc: {Core.reads(mch, f, Core.rhsOf(f, q), input, k) == True{} : Bool},
  +rt: {Core.reads(mts, f, more, input, Nat.add(k, w)) == True{} : Bool})
  -> {Bool.and(Bool.and(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, w)), Core.reads(mch, f, Core.rhsOf(f, q), input, k)), Core.reads(mts, f, more, input, Nat.add(k, w))) == True{} : Bool}:
  Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, w)), Core.reads(mch, f, Core.rhsOf(f, q), input, k)), Core.reads(mts, f, more, input, Nat.add(k, w)),
    Lemma.and_true_intro(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, w)), Core.reads(mch, f, Core.rhsOf(f, q), input, k),
      Lemma.and_true_intro(Core.lhsIs(f, q, id), Core.needOk(need, w), lf, nk), rc), rt)

# Rewriting a width inside the facts.
def need_w(+need: Core.Need, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Core.needOk(need, b) == True{} : Bool}) -> {Core.needOk(need, a) == True{} : Bool}:
  Equal.trans(Bool, Core.needOk(need, a), Core.needOk(need, b), True{}, Equal.cong(Nat, Bool, v => Core.needOk(need, v), a, b, e), h)

def reads_at(+mts: +List<Core.Tree>, +f: +List<Core.Production>, +more: +List<Core.Sym>, +input: +List<Nat>, +k: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat},
  +h: {Core.reads(mts, f, more, input, Nat.add(k, b)) == True{} : Bool}) -> {Core.reads(mts, f, more, input, Nat.add(k, a)) == True{} : Bool}:
  Equal.trans(Bool, Core.reads(mts, f, more, input, Nat.add(k, a)), Core.reads(mts, f, more, input, Nat.add(k, b)), True{}, Equal.cong(Nat, Bool, v => Core.reads(mts, f, more, input, Nat.add(k, v)), a, b, e), h)

def reads_rhs(+mch: +List<Core.Tree>, +f: +List<Core.Production>, +input: +List<Nat>, +k: Nat, +a: +List<Core.Sym>, +b: +List<Core.Sym>, +e: {a == b : +List<Core.Sym>},
  +h: {Core.reads(mch, f, b, input, k) == True{} : Bool}) -> {Core.reads(mch, f, a, input, k) == True{} : Bool}:
  Equal.trans(Bool, Core.reads(mch, f, a, input, k), Core.reads(mch, f, b, input, k), True{}, Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(mch, f, v, input, k), a, b, e), h)

def lhs_id(+f: +List<Core.Production>, +q: Nat, +id: Nat, +x: Nat, +e: {id == x : Nat}, +h: {Core.lhsIs(f, q, x) == True{} : Bool}) -> {Core.lhsIs(f, q, id) == True{} : Bool}:
  Equal.trans(Bool, Core.lhsIs(f, q, id), Core.lhsIs(f, q, x), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(f, q, v), id, x, e), h)

def nil_tail(+a: +List<Nat>) -> {List.append(&2, Nat, a, []) == a : +List<Nat>}:
  Lemma.append_nil_right(a)

# ---- a node that is neither pb nor pr: itself ----

def node_plain(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +n1: {Nat.is_eq(q, pb) == False{} : Bool},
  +n2: {Nat.is_eq(q, pr) == False{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ihc1: {Core.reads(mapG(ch, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +ihc2: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>})
  -> ROutN(False{}, False{}, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  +mch = {mapG(ch, eG(g), g, pb, pr) : +List<Core.Tree>}
  +mts = {mapG(ts, eG(g), g, pb, pr) : +List<Core.Tree>}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +wF = {Core.width(Core.Node{q, mch}) : Nat}
  +ew = PI.width_eq(q, q, mch, ch, ihc2)
  +hb = PI.lhs_bound(g, q, id, lh)
  +lf = Equal.trans(Bool, Core.lhsIs(f, q, id), Core.lhsIs(g, q, id), True{}, f_lhs_old(g, x, pb, pr, l, dead, q, id, hb, n1, n2), lh)
  +rc = reads_rhs(mch, f, input, k, Core.rhsOf(f, q), Core.rhsOf(g, q), f_rhs_old(g, x, pb, pr, l, dead, q, hb), ihc1)
  +r1 = readsNode(f, q, id, need, ch, more, ts, input, k, mch, mts, wF, lf, need_w(need, wF, wG, ew, nk), rc, reads_at(mts, f, more, input, k, wF, wG, ew, iht1))
  +lv = Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(mch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(mts)), Core.leaves(mch), Core.leaves(ch), ihc2),
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(ch), v), Core.leaves(mts), Core.leaves(ts), iht2))
  (r1, (lv, e => Empty.absurd(XOutN(False{}, False{}, q, ch, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e))))

# ---- a node of pb: X = B L, with acc as its L ----

def kids_reads(+q: Nat, +ch: +List<Core.Tree>, +a: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +ep: {q == pb : Nat},
  +ihc1: {Core.reads(mapG(ch, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +ha: {Core.reads([a], fL(g, x, pb, pr, l, dead), [lnt(l)], input, G.endOf(mapG(ch, eG(g), g, pb, pr), k)) == True{} : Bool})
  -> {Core.reads(List.append(&2, Core.Tree, mapG(ch, eG(g), g, pb, pr), [a]), fL(g, x, pb, pr, l, dead), Core.rhsOf(fL(g, x, pb, pr, l, dead), szG(g)), input, k) == True{} : Bool}:
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  +mch = {mapG(ch, eG(g), g, pb, pr) : +List<Core.Tree>}
  +rx = Equal.trans(+List<Core.Sym>, Core.rhsOf(f, szG(g)), List.append(&2, Core.Sym, Core.rhsOf(g, pb), [lnt(l)]), List.append(&2, Core.Sym, Core.rhsOf(g, q), [lnt(l)]),
    fx_rhs(g, x, pb, pr, l, dead), Equal.cong(Nat, +List<Core.Sym>, v => List.append(&2, Core.Sym, Core.rhsOf(g, v), [lnt(l)]), pb, q, Equal.sym(Nat, q, pb, ep)))
  reads_rhs(List.append(&2, Core.Tree, mch, [a]), f, input, k, Core.rhsOf(f, szG(g)), List.append(&2, Core.Sym, Core.rhsOf(g, q), [lnt(l)]), rx,
    PI.reads_app(mch, Core.rhsOf(g, q), [a], [lnt(l)], f, input, k, ihc1, ha))

def node_base(b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ihc1: {Core.reads(mapG(ch, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +ihc2: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool})
  -> ROutN(True{}, b2, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  +sz = {szG(g) : Nat}
  +E = {eG(g) : Core.Tree}
  +mch = {mapG(ch, E, g, pb, pr) : +List<Core.Tree>}
  +mts = {mapG(ts, E, g, pb, pr) : +List<Core.Tree>}
  +ep = Lemma.nat_eq_sound(q, pb, e1)
  +hx = Equal.trans(Bool, Core.lhsIs(g, q, x), Core.lhsIs(g, pb, x), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, v, x), q, pb, ep), ok_lhs_b(g, x, pb, pr, ok))
  +eid = PA.lhs_unique(g, q, x, id, hx, lh)
  +kE = {List.append(&2, Core.Tree, mch, [E]) : +List<Core.Tree>}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +wF = {Core.width(Core.Node{sz, kE}) : Nat}
  +lvK = Equal.trans(+List<Nat>, Core.leaves(kE), List.append(&2, Nat, Core.leaves(mch), []), Core.leaves(ch), PI.leaves_app(mch, [E]),
    Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(mch), []), Core.leaves(mch), Core.leaves(ch), nil_tail(Core.leaves(mch)), ihc2))
  +ew = PI.width_eq(sz, q, kE, ch, lvK)
  +lf = lhs_id(f, sz, id, x, eid, fx_lhs(g, x, pb, pr, l, dead))
  +rkE = kids_reads(q, ch, E, g, x, pb, pr, l, dead, input, k, ep, ihc1, e_reads(g, x, pb, pr, l, dead, input, G.endOf(mch, k)))
  +r1 = readsNode(f, sz, id, need, ch, more, ts, input, k, kE, mts, wF, lf, need_w(need, wF, wG, ew, nk), rkE, reads_at(mts, f, more, input, k, wF, wG, ew, iht1))
  +lv = Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(kE), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(mts)), Core.leaves(kE), Core.leaves(ch), lvK),
    Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(ch), v), Core.leaves(mts), Core.leaves(ts), iht2))
  # with acc to come
  +haE = Equal.trans(Bool, Core.reads([acc], f, [lnt(l)], input, G.endOf(mch, k)), Core.reads([acc], f, [lnt(l)], input, Nat.add(k, wG)), True{},
    Equal.cong(Nat, Bool, v => Core.reads([acc], f, [lnt(l)], input, v), G.endOf(mch, k), Nat.add(k, wG), end_same(mch, ch, q, k, ihc2)), ha)
  +rkA = kids_reads(q, ch, acc, g, x, pb, pr, l, dead, input, k, ep, ihc1, haE)
  +lvA = Equal.trans(+List<Nat>, Core.leaves(List.append(&2, Core.Tree, mch, [acc])), List.append(&2, Nat, Core.leaves(mch), Core.leaves([acc])), List.append(&2, Nat, Core.leaves(ch), Core.leaves([acc])),
    PI.leaves_app(mch, [acc]), Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves([acc])), Core.leaves(mch), Core.leaves(ch), ihc2))
  (r1, (lv, e => {(List.append(&2, Core.Tree, mch, [acc]), ({==}, (rkA, lvA))) : XOutN(True{}, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k)}))

# ---- a node of pr: its left child's image, with this round in front of acc ----

def RFor(+ch: +List<Core.Tree>, +q: Nat, +a: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.reads([roundG(ch, a, g, pb, pr)], fL(g, x, pb, pr, l, dead), [lnt(l)], input, G.endOf(headF(ch), k)) == True{} : Bool} -> ROut(ch, Core.rhsOf(g, q), roundG(ch, a, g, pb, pr), g, x, pb, pr, l, dead, input, k)

# The images of the left child, with this round in front of E and of acc.
def round_fin(+q: Nat,
  +q1: Nat,
  +ch1: +List<Core.Tree>,
  +q2: Nat,
  +ch2: +List<Core.Tree>,
  +ts: +List<Core.Tree>,
  +id: Nat,
  +need: Core.Need,
  +more: +List<Core.Sym>,
  +acc: Core.Tree,
  +g: +List<Core.Production>,
  +x: Nat,
  +pb: Nat,
  +pr: Nat,
  +l: Nat,
  +dead: Nat,
  +input: +List<Nat>,
  +k: Nat,
  +eid: {id == x : Nat},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]})) == True{} : Bool},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  xE: XOut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], eG(g), g, pb, pr), g, x, pb, pr, l, dead, input, k),
  xA: XOut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, x, pb, pr, l, dead, input, k))
  -> ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match xE:
    case (+kidsE, (+eqE, (rkE, lvE))):
      match xA:
        case (+kidsA, (+eqA, (rkA, lvA))):
          +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
          +sz = {szG(g) : Nat}
          +E = {eG(g) : Core.Tree}
          +n2 = {Core.Node{q2, ch2} : Core.Tree}
          +ch = {Core.Node{q1, ch1} <> [Core.Node{q2, ch2}] : +List<Core.Tree>}
          +mts = {mapG(ts, E, g, pb, pr) : +List<Core.Tree>}
          +mR = {headT(mapG([n2], E, g, pb, pr)) : Core.Tree}
          +l1 = {Core.leaves(ch1) : +List<Nat>}
          +l2 = {Core.leaves([n2]) : +List<Nat>}
          +lRE = Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves([mR, E]), []), Core.leaves([mR, E]), List.append(&2, Nat, l2, []), nil_tail(Core.leaves([mR, E])),
            Equal.trans(+List<Nat>, Core.leaves([mR, E]), List.append(&2, Nat, Core.leaves([mR]), []), List.append(&2, Nat, l2, []), PI.leaves_app([mR], [E]),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, []), Core.leaves([mR]), l2, ihr2)))
          +lvK = Equal.trans(+List<Nat>, Core.leaves(kidsE), List.append(&2, Nat, l1, List.append(&2, Nat, Core.leaves([mR, E]), [])), Core.leaves(ch), lvE,
            Equal.trans(+List<Nat>, List.append(&2, Nat, l1, List.append(&2, Nat, Core.leaves([mR, E]), [])), List.append(&2, Nat, l1, List.append(&2, Nat, l2, [])), Core.leaves(ch),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, l1, v), List.append(&2, Nat, Core.leaves([mR, E]), []), List.append(&2, Nat, l2, []), lRE),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, l1, v), List.append(&2, Nat, l2, []), l2, nil_tail(l2))))
          +lRA = Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves([mR, acc]), []), Core.leaves([mR, acc]), List.append(&2, Nat, l2, Core.leaves([acc])), nil_tail(Core.leaves([mR, acc])),
            Equal.trans(+List<Nat>, Core.leaves([mR, acc]), List.append(&2, Nat, Core.leaves([mR]), Core.leaves([acc])), List.append(&2, Nat, l2, Core.leaves([acc])), PI.leaves_app([mR], [acc]),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves([acc])), Core.leaves([mR]), l2, ihr2)))
          +lvKA = Equal.trans(+List<Nat>, Core.leaves(kidsA), List.append(&2, Nat, l1, List.append(&2, Nat, Core.leaves([mR, acc]), [])), List.append(&2, Nat, Core.leaves(ch), Core.leaves([acc])), lvA,
            Equal.trans(+List<Nat>, List.append(&2, Nat, l1, List.append(&2, Nat, Core.leaves([mR, acc]), [])), List.append(&2, Nat, l1, List.append(&2, Nat, l2, Core.leaves([acc]))), List.append(&2, Nat, Core.leaves(ch), Core.leaves([acc])),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, l1, v), List.append(&2, Nat, Core.leaves([mR, acc]), []), List.append(&2, Nat, l2, Core.leaves([acc])), lRA),
              Equal.sym(+List<Nat>, List.append(&2, Nat, List.append(&2, Nat, l1, l2), Core.leaves([acc])), List.append(&2, Nat, l1, List.append(&2, Nat, l2, Core.leaves([acc]))), PI.nat_append_assoc(l1, l2, Core.leaves([acc])))))
          +hd = {headT(mapG(ch, roundG(ch, E, g, pb, pr), g, pb, pr)) : Core.Tree}
          +wG = {Core.width(Core.Node{q, ch}) : Nat}
          +wF = {Core.width(Core.Node{sz, kidsE}) : Nat}
          +ew = PI.width_eq(sz, q, kidsE, ch, lvK)
          +lf = lhs_id(f, sz, id, x, eid, fx_lhs(g, x, pb, pr, l, dead))
          +rN = readsNode(f, sz, id, need, ch, more, ts, input, k, kidsE, mts, wF, lf, need_w(need, wF, wG, ew, nk), rkE, reads_at(mts, f, more, input, k, wF, wG, ew, iht1))
          +r1 = Equal.trans(Bool, Core.reads(hd <> mts, f, Core.Nonterminal{id, need} <> more, input, k), Core.reads(Core.Node{sz, kidsE} <> mts, f, Core.Nonterminal{id, need} <> more, input, k), True{},
            Equal.cong(Core.Tree, Bool, v => Core.reads(v <> mts, f, Core.Nonterminal{id, need} <> more, input, k), hd, Core.Node{sz, kidsE}, eqE), rN)
          +lv = Equal.trans(+List<Nat>, Core.leaves(hd <> mts), List.append(&2, Nat, Core.leaves(kidsE), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
            Equal.cong(Core.Tree, +List<Nat>, v => Core.leaves(v <> mts), hd, Core.Node{sz, kidsE}, eqE),
            Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(kidsE), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(mts)), Core.leaves(kidsE), Core.leaves(ch), lvK),
              Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(ch), v), Core.leaves(mts), Core.leaves(ts), iht2)))
          (r1, (lv, h => {(kidsA, (eqA, (rkA, lvKA))) : XOutN(False{}, True{}, q, ch, acc, g, x, pb, pr, l, dead, input, k)}))

def round_pair(+q: Nat,
  +q1: Nat,
  +ch1: +List<Core.Tree>,
  +q2: Nat,
  +ch2: +List<Core.Tree>,
  +ts: +List<Core.Tree>,
  +id: Nat,
  +need: Core.Need,
  +more: +List<Core.Sym>,
  +acc: Core.Tree,
  +g: +List<Core.Production>,
  +x: Nat,
  +pb: Nat,
  +pr: Nat,
  +l: Nat,
  +dead: Nat,
  +input: +List<Nat>,
  +k: Nat,
  +eid: {id == x : Nat},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]})) == True{} : Bool},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  oE: ROut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], Core.rhsOf(g, q), roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], eG(g), g, pb, pr), g, x, pb, pr, l, dead, input, k),
  oA: ROut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], Core.rhsOf(g, q), roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, x, pb, pr, l, dead, input, k),
  +hX: {isX(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], pb, pr) == True{} : Bool})
  -> ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match oE:
    case (oE1, (oE2, oE3)):
      match oA:
        case (oA1, (oA2, oA3)):
          round_fin(q, q1, ch1, q2, ch2, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, eid, nk, iht1, iht2, ihr2, oE3(hX), oA3(hX))

def round_core(+q: Nat, +q1: Nat, +ch1: +List<Core.Tree>, +q2: Nat, +ch2: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +y: Nat, +nx: Core.Need, +rr: Nat, +nr: Core.Need,
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]})) == True{} : Bool},
  +hrs: {Core.rhsOf(g, q) == [Core.Nonterminal{y, nx}, Core.Nonterminal{rr, nr}] : +List<Core.Sym>},
  +hy: {Nat.is_eq(y, x) == True{} : Bool},
  +lh1: {Core.lhsIs(g, q1, y) == True{} : Bool},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ihr1: {Core.reads(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), C.dropN(1n, Core.rhsOf(g, q)), input, Nat.add(k, Core.width(Core.Node{q1, ch1}))) == True{} : Bool},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  recE: RFor(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], q, eG(g), g, x, pb, pr, l, dead, input, k),
  recA: RFor(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], q, acc, g, x, pb, pr, l, dead, input, k),
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))) == True{} : Bool})
  -> ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
  +sz = {szG(g) : Nat}
  +E = {eG(g) : Core.Tree}
  +n2 = {Core.Node{q2, ch2} : Core.Tree}
  +ch = {Core.Node{q1, ch1} <> [n2] : +List<Core.Tree>}
  +mts = {mapG(ts, E, g, pb, pr) : +List<Core.Tree>}
  +sR = {Core.Nonterminal{rr, nr} : Core.Sym}
  +ep = Lemma.nat_eq_sound(q, pr, e2)
  +hx = Equal.trans(Bool, Core.lhsIs(g, q, x), Core.lhsIs(g, pr, x), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, v, x), q, pr, ep), ok_lhs_r(g, x, pb, pr, ok))
  +eid = PA.lhs_unique(g, q, x, id, hx, lh)
  +ey = Lemma.nat_eq_sound(y, x, hy)
  +lh1x = Equal.trans(Bool, Core.lhsIs(g, q1, x), Core.lhsIs(g, q1, y), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, q1, v), x, y, Equal.sym(Nat, y, x, ey)), lh1)
  +hX = only_at(g, x, pb, pr, 0n, q1, ok_only(g, x, pb, pr, ok), lh1x)
  +e = {Nat.add(k, Core.width(Core.Node{q1, ch1})) : Nat}
  +mR = {headT(mapG([n2], E, g, pb, pr)) : Core.Tree}
  # the round's R reads R
  +eqd = Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => C.dropN(1n, v), [Core.Nonterminal{y, nx}, sR], Core.rhsOf(g, q), Equal.sym(+List<Core.Sym>, Core.rhsOf(g, q), [Core.Nonterminal{y, nx}, sR], hrs))
  +hR = reads_rhs([mR], f, input, e, [sR], C.dropN(1n, Core.rhsOf(g, q)), eqd, ihr1)
  +rhsL = Equal.trans(+List<Core.Sym>, Core.rhsOf(f, 1n+sz), List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, pr)), [lnt(l)]), [sR, lnt(l)], fl_rhs(g, x, pb, pr, l, dead),
    Equal.trans(+List<Core.Sym>, List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, pr)), [lnt(l)]), List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, q)), [lnt(l)]), [sR, lnt(l)],
      Equal.cong(Nat, +List<Core.Sym>, v => List.append(&2, Core.Sym, C.dropN(1n, Core.rhsOf(g, v)), [lnt(l)]), pr, q, Equal.sym(Nat, q, pr, ep)),
      Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => List.append(&2, Core.Sym, C.dropN(1n, v), [lnt(l)]), Core.rhsOf(g, q), [Core.Nonterminal{y, nx}, sR], hrs)))
  # the round's L reads L, with E or acc after it
  +innerE = reads_rhs([mR, E], f, input, e, Core.rhsOf(f, 1n+sz), [sR, lnt(l)], rhsL, PI.reads_app([mR], [sR], [E], [lnt(l)], f, input, e, hR, e_reads(g, x, pb, pr, l, dead, input, G.endOf([mR], e))))
  +rdE = readsNode(f, 1n+sz, l, Core.Anything{}, [mR, E], [], [], input, e, [mR, E], [], Core.width(Core.Node{1n+sz, [mR, E]}), fl_lhs(g, x, pb, pr, l, dead), {==}, innerE, {==})
  +pos = Equal.trans(Nat, G.endOf([mR], e), G.endOf([n2], e), Nat.add(k, Core.width(Core.Node{q, ch})), end_leaves(mapG([n2], E, g, pb, pr), [n2], e, ihr2), G.end_node(q, ch, k))
  +haR = Equal.trans(Bool, Core.reads([acc], f, [lnt(l)], input, G.endOf([mR], e)), Core.reads([acc], f, [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, ch}))), True{},
    Equal.cong(Nat, Bool, v => Core.reads([acc], f, [lnt(l)], input, v), G.endOf([mR], e), Nat.add(k, Core.width(Core.Node{q, ch})), pos), ha)
  +innerA = reads_rhs([mR, acc], f, input, e, Core.rhsOf(f, 1n+sz), [sR, lnt(l)], rhsL, PI.reads_app([mR], [sR], [acc], [lnt(l)], f, input, e, hR, haR))
  +rdA = readsNode(f, 1n+sz, l, Core.Anything{}, [mR, acc], [], [], input, e, [mR, acc], [], Core.width(Core.Node{1n+sz, [mR, acc]}), fl_lhs(g, x, pb, pr, l, dead), {==}, innerA, {==})
  round_pair(q, q1, ch1, q2, ch2, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, eid, nk, iht1, iht2, ihr2, recE(rdE), recA(rdA), hX)

# The shape of a node of pr, read off X = X R and its reads: two children, both nodes.
def round_shape(+q: Nat, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  rhs: +List<Core.Sym>, c1: Core.Tree, crest: +List<Core.Tree>,
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, c1 <> crest})) == True{} : Bool},
  +hrs: {Core.rhsOf(g, q) == rhs : +List<Core.Sym>},
  +hshape: {C.recShape(rhs, x, g) == True{} : Bool},
  +rc: {Core.reads(c1 <> crest, g, rhs, input, k) == True{} : Bool},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ihr1: {Core.reads(mapG(crest, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), C.dropN(1n, Core.rhsOf(g, q)), input, G.endOf([c1], k)) == True{} : Bool},
  +ihr2: {Core.leaves(mapG(crest, eG(g), g, pb, pr)) == Core.leaves(crest) : +List<Nat>},
  recE: RFor(c1 <> crest, q, eG(g), g, x, pb, pr, l, dead, input, k),
  recA: RFor(c1 <> crest, q, acc, g, x, pb, pr, l, dead, input, k),
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))) == True{} : Bool})
  -> ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match rhs c1 crest:
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Nil{}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +lh1 = Lemma.and_true_left(Core.lhsIs(g, q1, y), Core.needOk(nx, w1), Lemma.and_true_left(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k), Lemma.and_true_left(o1, Core.reads([Core.Node{q2, ch2}], g, [Core.Nonterminal{rr, nr}], input, Nat.add(k, w1)), rc)))
      +hy = Lemma.and_true_left(Nat.is_eq(y, x), C.roundsRead(g, rr), hshape)
      round_core(q, q1, ch1, q2, ch2, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, y, nx, rr, nr, e2, ok, lh, nk, hrs, hy, lh1, iht1, iht2, ihr1, ihr2, recE, recA, ha)
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Leaf{+a} _:
      Empty.absurd(ROutN(False{}, True{}, q, Core.Leaf{a} <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(rc))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Nil{}:
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, Core.width(Core.Node{q1, ch1}))), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      Empty.absurd(ROutN(False{}, True{}, q, [Core.Node{q1, ch1}], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(Lemma.and_true_right_side(o1, False{}, rc)))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Leaf{+a}, +r3}:
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, Core.width(Core.Node{q1, ch1}))), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      Empty.absurd(ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> (Core.Leaf{a} <> r3), ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(Lemma.and_true_right_side(o1, False{}, rc)))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Con{Core.Leaf{+a3}, +r3}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +o2 = {Bool.and(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, w1))) : Bool}
      Empty.absurd(ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> (Core.Node{q2, ch2} <> (Core.Leaf{a3} <> r3)), ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k),
        Lemma.false_is_not_true(Lemma.and_true_right_side(o2, False{}, Lemma.and_true_right_side(o1, Bool.and(o2, False{}), rc))))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Con{Core.Node{+q3, +ch3}, +r3}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +o2 = {Bool.and(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, w1))) : Bool}
      Empty.absurd(ROutN(False{}, True{}, q, Core.Node{q1, ch1} <> (Core.Node{q2, ch2} <> (Core.Node{q3, ch3} <> r3)), ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k),
        Lemma.false_is_not_true(Lemma.and_true_right_side(o2, False{}, Lemma.and_true_right_side(o1, Bool.and(o2, False{}), rc))))
    case Nil{} _ _:
      Empty.absurd(ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Terminal{+t}, +r} _ _:
      Empty.absurd(ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Nil{}} _ _:
      Empty.absurd(ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Terminal{+t}, +r}} _ _:
      Empty.absurd(ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Con{+s, +r}}} _ _:
      Empty.absurd(ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))

def round_pre(+q: Nat, +c1: Core.Tree, +crest: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, c1 <> crest})) == True{} : Bool},
  +rc: {Core.reads(c1 <> crest, g, Core.rhsOf(g, q), input, k) == True{} : Bool},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))) == True{} : Bool},
  recE: RFor(c1 <> crest, q, eG(g), g, x, pb, pr, l, dead, input, k),
  recA: RFor(c1 <> crest, q, acc, g, x, pb, pr, l, dead, input, k),
  ihr: ROut(crest, C.dropN(1n, Core.rhsOf(g, q)), eG(g), g, x, pb, pr, l, dead, input, G.endOf([c1], k)))
  -> ROutN(False{}, True{}, q, c1 <> crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match ihr:
    case (+ihr1, (+ihr2, ihr3)):
      +ep = Lemma.nat_eq_sound(q, pr, e2)
      +hshape = Equal.trans(Bool, C.recShape(Core.rhsOf(g, q), x, g), C.recShape(Core.rhsOf(g, pr), x, g), True{},
        Equal.cong(Nat, Bool, v => C.recShape(Core.rhsOf(g, v), x, g), q, pr, ep), ok_shape(g, x, pb, pr, ok))
      round_shape(q, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, Core.rhsOf(g, q), c1, crest, e2, ok, lh, nk, {==}, hshape, rc, iht1, iht2, ihr1, ihr2, recE, recA, ha)

# A node of pr has two children.
def nil_round(rhs: +List<Core.Sym>, +x: Nat, +g: +List<Core.Production>, +input: +List<Nat>, +k: Nat,
  +hs: {C.recShape(rhs, x, g) == True{} : Bool}, +r0: {Core.reads([], g, rhs, input, k) == True{} : Bool}) -> Empty:
  match rhs:
    case Nil{}:
      Lemma.false_is_not_true(hs)
    case Con{+s, +r}:
      Lemma.false_is_not_true(r0)

# ---- one node, by what it is ----

def node_reads(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +eb1: {Nat.is_eq(q, pb) == b1 : Bool},
  +eb2: {Nat.is_eq(q, pr) == b2 : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ihc1: {Core.reads(mapG(ch, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +ihc2: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +iht1: {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  +iht2: {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>},
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  prc: {Nat.is_eq(q, pr) == True{} : Bool} -> {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool} ->
    {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>} -> ROutN(False{}, True{}, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k))
  -> ROutN(b1, b2, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match b1:
    case True{}:
      node_base(b2, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, eb1, ok, lh, nk, ihc1, ihc2, iht1, iht2, ha)
    case False{}:
      match b2:
        case True{}:
          prc(eb2, iht1, iht2)
        case False{}:
          node_plain(q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, eb1, eb2, lh, nk, ihc1, ihc2, iht1, iht2)

def node_wrap(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  prc: {Nat.is_eq(q, pr) == True{} : Bool} -> {Core.reads(mapG(ts, eG(g), g, pb, pr), fL(g, x, pb, pr, l, dead), more, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool} ->
    {Core.leaves(mapG(ts, eG(g), g, pb, pr)) == Core.leaves(ts) : +List<Nat>} -> ROutN(False{}, True{}, q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k),
  ihc: ROut(ch, Core.rhsOf(g, q), eG(g), g, x, pb, pr, l, dead, input, k),
  iht: ROut(ts, more, eG(g), g, x, pb, pr, l, dead, input, Nat.add(k, Core.width(Core.Node{q, ch}))))
  -> ROutN(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k):
  match ihc:
    case (+ihc1, (+ihc2, ihc3)):
      match iht:
        case (+iht1, (+iht2, iht3)):
          node_reads(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, ch, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, {==}, {==}, ok, lh, nk, ihc1, ihc2, iht1, iht2, ha, prc)

def leaf_case(+a: Nat, +t: Nat, +ts: +List<Core.Tree>, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +ea: {Nat.is_eq(a, t) == True{} : Bool},
  +tk: {Core.tokIs(Core.tokAt(input, k), a) == True{} : Bool},
  ih: ROut(ts, more, eG(g), g, x, pb, pr, l, dead, input, 1n+k))
  -> ROut(Core.Leaf{a} <> ts, Core.Terminal{t} <> more, acc, g, x, pb, pr, l, dead, input, k):
  match ih:
    case (+i1, (+i2, i3)):
      +f = {fL(g, x, pb, pr, l, dead) : +List<Core.Production>}
      +mts = {mapG(ts, eG(g), g, pb, pr) : +List<Core.Tree>}
      (Lemma.and_true_intro(Nat.is_eq(a, t), Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(mts, f, more, input, 1n+k)), ea,
         Lemma.and_true_intro(Core.tokIs(Core.tokAt(input, k), a), Core.reads(mts, f, more, input, 1n+k), tk, i1)),
       (Equal.cong(+List<Nat>, +List<Nat>, v => a <> v, Core.leaves(mts), Core.leaves(ts), i2),
        e => Empty.absurd(XOut(Core.Leaf{a} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e))))

# THE IMAGE READS WHAT THE FOREST READ, its leaves are the same, and an X node's image with acc
# to come is a node of X = B L that reads X = B L's right side and spells the node, then acc.
law reads_L:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +input: +List<Nat>
  for +k: Nat
  for +acc: Core.Tree
  for +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  for +ha: {Core.reads([acc], fL(g, x, pb, pr, l, dead), [lnt(l)], input, G.endOf(headF(f), k)) == True{} : Bool}
  ROut(f, items, acc, g, x, pb, pr, l, dead, input, k)

def reads_L(f, items, g, x, pb, pr, l, dead, input, k, acc, ok, r, ha):
  match f items:
    case Nil{} Nil{}:
      {({==}, ({==}, e => Empty.absurd(XOut([], acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e)))) : ROut([], [], acc, g, x, pb, pr, l, dead, input, k)}
    case Nil{} Con{+s, +rest}:
      Empty.absurd(ROut([], s <> rest, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd(ROut(Core.Leaf{a} <> ts, [], acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+y, +need}, +more}:
      Empty.absurd(ROut(Core.Leaf{a} <> ts, Core.Nonterminal{y, need} <> more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +more}:
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, more, input, 1n+k)) : Bool}
      +ea = Lemma.and_true_left(Nat.is_eq(a, t), m2, r)
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, t), m2, r)
      +tk = Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, more, input, 1n+k), r2)
      +rts = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, more, input, 1n+k), r2)
      leaf_case(a, t, ts, more, acc, g, x, pb, pr, l, dead, input, k, ea, tk,
        reads_L(ts, more, g, x, pb, pr, l, dead, input, 1n+k, eG(g), ok, rts, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(ts), 1n+k))))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd(ROut(Core.Node{q, ch} <> ts, [], acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+t}, +more}:
      Empty.absurd(ROut(Core.Node{q, ch} <> ts, Core.Terminal{t} <> more, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, Nil{}}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +w = {Core.width(Core.Node{q, []}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok1 = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k), ok1)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k), ok1)
      +lh = Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      +nk = Lemma.and_true_right_side(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      node_wrap(q, [], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, ok, lh, nk, ha,
        e2 => i1 => i2 => Empty.absurd(ROutN(False{}, True{}, q, [], ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k),
          nil_round(Core.rhsOf(g, q), x, g, input, k,
            Equal.trans(Bool, C.recShape(Core.rhsOf(g, q), x, g), C.recShape(Core.rhsOf(g, pr), x, g), True{},
              Equal.cong(Nat, Bool, v => C.recShape(Core.rhsOf(g, v), x, g), q, pr, Lemma.nat_eq_sound(q, pr, e2)), ok_shape(g, x, pb, pr, ok)), rc)),
        reads_L([], Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc, e_reads(g, x, pb, pr, l, dead, input, k)),
        reads_L(ts, more, g, x, pb, pr, l, dead, input, Nat.add(k, w), eG(g), ok, rt, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(ts), Nat.add(k, w)))))
    case Con{Core.Node{+q, Con{+c1, +crest}}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +ch2 = {c1 <> crest : +List<Core.Tree>}
      +w = {Core.width(Core.Node{q, ch2}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok1 = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k), ok1)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k), ok1)
      +lh = Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      +nk = Lemma.and_true_right_side(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      node_wrap(q, ch2, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, ok, lh, nk, ha,
        e2 => i1 => i2 => round_pre(q, c1, crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, e2, ok, lh, nk, rc, i1, i2, ha,
          hh => reads_L(c1 <> crest, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, roundG(c1 <> crest, eG(g), g, pb, pr), ok, rc, hh),
          hh => reads_L(c1 <> crest, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, roundG(c1 <> crest, acc, g, pb, pr), ok, rc, hh),
          reads_L(crest, C.dropN(1n, Core.rhsOf(g, q)), g, x, pb, pr, l, dead, input, G.endOf([c1], k), eG(g), ok, PA.reads_drop(1n, c1 <> crest, Core.rhsOf(g, q), g, input, k, rc),
            e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(crest), G.endOf([c1], k))))),
        reads_L(ch2, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(ch2), k))),
        reads_L(ts, more, g, x, pb, pr, l, dead, input, Nat.add(k, w), eG(g), ok, rt, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(ts), Nat.add(k, w)))))

# ======== ROOTS FOUND ========

def mem1(+y: Core.Bsr) -> {Core.member(y, [y]) == True{} : Bool}:
  Lemma.and_true_left(Core.member(y, [y]), True{}, PL.all_in_refl([y]))

def in_if(b: Bool, +y: Core.Bsr, +hb: {b == True{} : Bool}) -> {Core.member(y, C.stepIf(b, y)) == True{} : Bool}:
  match b:
    case True{}:
      mem1(y)
    case False{}:
      Empty.absurd({Core.member(y, []) == True{} : Bool}, Lemma.false_is_not_true(hb))

# The base roots are there with any fuel.
law base_in:
  for fuel: Nat
  for +set: +List<Core.Bsr>
  for +xp: Nat
  for +lp: Nat
  {Core.allIn(C.baseRoots(set, xp), C.rootsAfter(fuel, set, xp, lp)) == True{} : Bool}

def base_in(fuel, set, xp, lp):
  match fuel:
    case 0n:
      PL.all_in_refl(C.baseRoots(set, xp))
    case 1n+(+f):
      PC.all_in_weaken_left(C.baseRoots(set, xp), C.baseRoots(set, xp), C.extendAll(set, lp, C.rootsAfter(f, set, xp, lp)), PL.all_in_refl(C.baseRoots(set, xp)))

# More fuel, more roots.
law roots_fuel:
  for f: Nat
  for +n: Nat
  for +set: +List<Core.Bsr>
  for +xp: Nat
  for +lp: Nat
  {Core.allIn(C.rootsAfter(f, set, xp, lp), C.rootsAfter(Nat.add(f, n), set, xp, lp)) == True{} : Bool}

def roots_fuel(f, n, set, xp, lp):
  match f:
    case 0n:
      base_in(n, set, xp, lp)
    case 1n+(+m):
      PC.all_in_app_both(C.baseRoots(set, xp), C.extendAll(set, lp, C.rootsAfter(m, set, xp, lp)), C.baseRoots(set, xp), C.extendAll(set, lp, C.rootsAfter(Nat.add(m, n), set, xp, lp)),
        PL.all_in_refl(C.baseRoots(set, xp)), PC.ext_all_roots(set, lp, C.rootsAfter(m, set, xp, lp), C.rootsAfter(Nat.add(m, n), set, xp, lp), roots_fuel(m, n, set, xp, lp)))

# A step of X = B L after L is a root.
def base_root(+set: +List<Core.Bsr>, +sz: Nat, +lp: Nat, +fuel: Nat, +k: Nat, +a: Nat, +J: Nat,
  +m: {Core.member(Core.Bsr{sz, 2n, k, a, J}, set) == True{} : Bool})
  -> {Core.member(Core.Bsr{sz, 2n, k, a, J}, C.rootsAfter(fuel, set, sz, lp)) == True{} : Bool}:
  +y = {Core.Bsr{sz, 2n, k, a, J} : Core.Bsr}
  +hl = Lemma.and_true_intro(Nat.is_eq(sz, sz), Nat.is_eq(2n, 2n), Lemma.nat_eq_refl(sz), {==})
  +m1 = in_if(C.isLink(y, sz), y, hl)
  +m2 = G.all_in_member(C.stepIf(C.isLink(y, sz), y), C.baseRoots(set, sz), y, PC.base_member(set, y, sz, m), m1)
  G.all_in_member(C.baseRoots(set, sz), C.rootsAfter(fuel, set, sz, lp), y, base_in(fuel, set, sz, lp), m2)

# A round extends a root: L = R L's step after L moves it to where the next L starts.
def ext_root(+set: +List<Core.Bsr>, +sz: Nat, +lp: Nat, +f: Nat, +k: Nat, +e: Nat, +a: Nat, +J: Nat, +J2: Nat,
  +mz: {Core.member(Core.Bsr{sz, 2n, k, e, J}, C.rootsAfter(f, set, sz, lp)) == True{} : Bool},
  +my: {Core.member(Core.Bsr{lp, 2n, e, a, J2}, set) == True{} : Bool})
  -> {Core.member(Core.Bsr{sz, 2n, k, a, J2}, C.rootsAfter(1n+f, set, sz, lp)) == True{} : Bool}:
  +R = {C.rootsAfter(f, set, sz, lp) : +List<Core.Bsr>}
  +z = {Core.Bsr{sz, 2n, k, e, J} : Core.Bsr}
  +y = {Core.Bsr{lp, 2n, e, a, J2} : Core.Bsr}
  +z2 = {Core.Bsr{sz, 2n, k, a, J2} : Core.Bsr}
  +hc = Lemma.and_true_intro(Bool.and(Nat.is_eq(lp, lp), Nat.is_eq(2n, 2n)), Nat.is_eq(e, e),
    Lemma.and_true_intro(Nat.is_eq(lp, lp), Nat.is_eq(2n, 2n), Lemma.nat_eq_refl(lp), {==}), Lemma.nat_eq_refl(e))
  +m1 = in_if(Bool.and(Bool.and(Nat.is_eq(lp, lp), Nat.is_eq(2n, 2n)), Nat.is_eq(e, e)), z2, hc)
  +m2 = G.all_in_member(C.extendRoot(z, lp, 2n, e, a, J2, lp), C.extendBy(R, lp, 2n, e, a, J2, lp), z2, PC.ext_roots_member(R, z, lp, 2n, e, a, J2, lp, mz), m1)
  +m3 = G.all_in_member(C.extendOne(y, lp, R), C.extendAll(set, lp, R), z2, PC.ext_set_member(set, y, lp, R, my), m2)
  PC.member_app_right(C.baseRoots(set, sz), C.extendAll(set, lp, R), z2, m3)

# L = R L's step after R, carried back through a root: the steps of X = X R.
def rooted_lift(+set: +List<Core.Bsr>, +sz: Nat, +rules: +List<C.Rule>, +pr: Nat, +k: Nat, +e: Nat, +j: Nat, +J: Nat,
  +mz: {Core.member(Core.Bsr{sz, 2n, k, e, J}, C.rootsAfter(e, set, sz, 1n+sz)) == True{} : Bool},
  +my: {Core.member(Core.Bsr{1n+sz, 1n, e, e, j}, set) == True{} : Bool},
  +hr: {PI.ruleIn(C.Rule{1n+sz, 1n, pr, 2n, C.Rooted{sz, 1n+sz}}, rules) == True{} : Bool},
  +hn: {C.below(1n+sz, sz) == False{} : Bool})
  -> {Core.member(Core.Bsr{pr, 2n, k, e, j}, C.lift(C.StepMap{sz, rules}, set)) == True{} : Bool}:
  +R = {C.rootsAfter(e, set, sz, 1n+sz) : +List<Core.Bsr>}
  +z = {Core.Bsr{sz, 2n, k, e, J} : Core.Bsr}
  +w = {Core.Bsr{pr, 2n, k, e, j} : Core.Bsr}
  +f1 = PI.fired_in_lift(sz, rules, 1n+sz, 1n, e, e, j, set, pr, 2n, C.Rooted{sz, 1n+sz}, my, hr, hn)
  +m1 = in_if(Nat.is_eq(e, e), w, Lemma.nat_eq_refl(e))
  +m2 = G.all_in_member(C.rootedOne(z, e, pr, 2n, e, j), C.rooted(R, e, pr, 2n, e, j), w, PC.rooted_member(R, z, e, pr, 2n, e, j, mz), m1)
  G.all_in_member(C.rooted(R, e, pr, 2n, e, j), C.lift(C.StepMap{sz, rules}, set), w, f1, m2)

def head_lift(+set: +List<Core.Bsr>, +sz: Nat, +rules: +List<C.Rule>, +pr: Nat, +k: Nat, +e: Nat, +j: Nat, +J: Nat,
  +mz: {Core.member(Core.Bsr{sz, 2n, k, e, J}, C.rootsAfter(e, set, sz, 1n+sz)) == True{} : Bool},
  +my: {Core.member(Core.Bsr{1n+sz, 1n, e, e, j}, set) == True{} : Bool},
  +hr: {PI.ruleIn(C.Rule{1n+sz, 1n, pr, 1n, C.RootedHead{sz, 1n+sz}}, rules) == True{} : Bool},
  +hn: {C.below(1n+sz, sz) == False{} : Bool})
  -> {Core.member(Core.Bsr{pr, 1n, k, k, e}, C.lift(C.StepMap{sz, rules}, set)) == True{} : Bool}:
  +R = {C.rootsAfter(e, set, sz, 1n+sz) : +List<Core.Bsr>}
  +z = {Core.Bsr{sz, 2n, k, e, J} : Core.Bsr}
  +w = {Core.Bsr{pr, 1n, k, k, e} : Core.Bsr}
  +f1 = PI.fired_in_lift(sz, rules, 1n+sz, 1n, e, e, j, set, pr, 1n, C.RootedHead{sz, 1n+sz}, my, hr, hn)
  +m1 = in_if(Nat.is_eq(e, e), w, Lemma.nat_eq_refl(e))
  +m2 = G.all_in_member(C.headOne(z, e, pr, 1n), C.rootedHead(R, e, pr, 1n), w, PC.head_member(R, z, e, pr, 1n, mz), m1)
  G.all_in_member(C.rootedHead(R, e, pr, 1n), C.lift(C.StepMap{sz, rules}, set), w, f1, m2)

# ======== EVERY STEP COMES BACK ========

def rulesL(+g: +List<Core.Production>, +pb: Nat, +pr: Nat) -> +List<C.Rule>:
  [C.Rule{szG(g), 1n, pb, 1n, C.Same{}}, C.Rule{1n+szG(g), 1n, pr, 2n, C.Rooted{szG(g), 1n+szG(g)}}, C.Rule{1n+szG(g), 1n, pr, 1n, C.RootedHead{szG(g), 1n+szG(g)}}]

def mLL(+g: +List<Core.Production>, +pb: Nat, +pr: Nat) -> C.StepMap:
  C.StepMap{szG(g), rulesL(g, pb, pr)}

def r_same(+g: +List<Core.Production>, +pb: Nat, +pr: Nat, +q: Nat, +ep: {q == pb : Nat}) -> {PI.ruleIn(C.Rule{szG(g), 1n, q, 1n, C.Same{}}, rulesL(g, pb, pr)) == True{} : Bool}:
  +rs = {rulesL(g, pb, pr) : +List<C.Rule>}
  +r0 = {C.Rule{szG(g), 1n, pb, 1n, C.Same{}} : C.Rule}
  Equal.trans(Bool, PI.ruleIn(C.Rule{szG(g), 1n, q, 1n, C.Same{}}, rs), PI.ruleIn(r0, rs), True{},
    Equal.cong(Nat, Bool, v => PI.ruleIn(C.Rule{szG(g), 1n, v, 1n, C.Same{}}, rs), q, pb, ep),
    Lemma.or_true_left_intro(PI.ruleEq(r0, r0), PI.ruleIn(r0, [C.Rule{1n+szG(g), 1n, pr, 2n, C.Rooted{szG(g), 1n+szG(g)}}, C.Rule{1n+szG(g), 1n, pr, 1n, C.RootedHead{szG(g), 1n+szG(g)}}]), PI.rule_eq_refl(r0)))

def r_rooted(+g: +List<Core.Production>, +pb: Nat, +pr: Nat, +q: Nat, +ep: {q == pr : Nat}) -> {PI.ruleIn(C.Rule{1n+szG(g), 1n, q, 2n, C.Rooted{szG(g), 1n+szG(g)}}, rulesL(g, pb, pr)) == True{} : Bool}:
  +rs = {rulesL(g, pb, pr) : +List<C.Rule>}
  +r0 = {C.Rule{szG(g), 1n, pb, 1n, C.Same{}} : C.Rule}
  +r1 = {C.Rule{1n+szG(g), 1n, pr, 2n, C.Rooted{szG(g), 1n+szG(g)}} : C.Rule}
  +r2 = {C.Rule{1n+szG(g), 1n, pr, 1n, C.RootedHead{szG(g), 1n+szG(g)}} : C.Rule}
  Equal.trans(Bool, PI.ruleIn(C.Rule{1n+szG(g), 1n, q, 2n, C.Rooted{szG(g), 1n+szG(g)}}, rs), PI.ruleIn(r1, rs), True{},
    Equal.cong(Nat, Bool, v => PI.ruleIn(C.Rule{1n+szG(g), 1n, v, 2n, C.Rooted{szG(g), 1n+szG(g)}}, rs), q, pr, ep),
    Lemma.or_true_right_intro(PI.ruleEq(r1, r0), PI.ruleIn(r1, [r1, r2]), Lemma.or_true_left_intro(PI.ruleEq(r1, r1), PI.ruleIn(r1, [r2]), PI.rule_eq_refl(r1))))

def r_head(+g: +List<Core.Production>, +pb: Nat, +pr: Nat, +q: Nat, +ep: {q == pr : Nat}) -> {PI.ruleIn(C.Rule{1n+szG(g), 1n, q, 1n, C.RootedHead{szG(g), 1n+szG(g)}}, rulesL(g, pb, pr)) == True{} : Bool}:
  +rs = {rulesL(g, pb, pr) : +List<C.Rule>}
  +r0 = {C.Rule{szG(g), 1n, pb, 1n, C.Same{}} : C.Rule}
  +r1 = {C.Rule{1n+szG(g), 1n, pr, 2n, C.Rooted{szG(g), 1n+szG(g)}} : C.Rule}
  +r2 = {C.Rule{1n+szG(g), 1n, pr, 1n, C.RootedHead{szG(g), 1n+szG(g)}} : C.Rule}
  Equal.trans(Bool, PI.ruleIn(C.Rule{1n+szG(g), 1n, q, 1n, C.RootedHead{szG(g), 1n+szG(g)}}, rs), PI.ruleIn(r2, rs), True{},
    Equal.cong(Nat, Bool, v => PI.ruleIn(C.Rule{1n+szG(g), 1n, v, 1n, C.RootedHead{szG(g), 1n+szG(g)}}, rs), q, pr, ep),
    Lemma.or_true_right_intro(PI.ruleEq(r2, r0), PI.ruleIn(r2, [r1, r2]),
      Lemma.or_true_right_intro(PI.ruleEq(r2, r1), PI.ruleIn(r2, [r2]), Lemma.or_true_left_intro(PI.ruleEq(r2, r2), PI.ruleIn(r2, []), PI.rule_eq_refl(r2)))))

def below_lp(+sz: Nat) -> {C.below(1n+sz, sz) == False{} : Bool}:
  Equal.trans(Bool, C.below(1n+sz, sz), C.below(Nat.add(sz, 1n), sz), False{},
    Equal.cong(Nat, Bool, v => C.below(v, sz), 1n+sz, Nat.add(sz, 1n), at1(sz)), PI.below_new(sz, 1n))

def own_node(+q: Nat, +q2: Nat, +ch2: +List<Core.Tree>, +rest: +List<Core.Tree>, +d: Nat, +i: Nat, +kk: Nat, +id: Nat, +nd: Core.Need,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +kr: Nat,
  o: ROut([Core.Node{q2, ch2}], [Core.Nonterminal{id, nd}], eG(g), g, x, pb, pr, l, dead, input, kr),
  +ih: {Core.own(q, mapG(rest, eG(g), g, pb, pr), 1n+d, i, Nat.add(kk, Core.width(Core.Node{q2, ch2}))) == Core.own(q, rest, 1n+d, i, Nat.add(kk, Core.width(Core.Node{q2, ch2}))) : +List<Core.Bsr>})
  -> {Core.own(q, mapG(Core.Node{q2, ch2} <> rest, eG(g), g, pb, pr), d, i, kk) == Core.own(q, Core.Node{q2, ch2} <> rest, d, i, kk) : +List<Core.Bsr>}:
  match o:
    case (o1, (+o2, o3)):
      +img = {headT(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) : Core.Tree}
      +wI = {Core.width(img) : Nat}
      +wG = {Core.width(Core.Node{q2, ch2}) : Nat}
      +mr = {mapG(rest, eG(g), g, pb, pr) : +List<Core.Tree>}
      +ew = Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([img]), Core.leaves([Core.Node{q2, ch2}]), o2)
      Equal.trans(+List<Core.Bsr>, Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, wI)} <> Core.own(q, mr, 1n+d, i, Nat.add(kk, wI)), Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, wG)} <> Core.own(q, mr, 1n+d, i, Nat.add(kk, wG)),
        Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, wG)} <> Core.own(q, rest, 1n+d, i, Nat.add(kk, wG)),
        Equal.cong(Nat, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, v)} <> Core.own(q, mr, 1n+d, i, Nat.add(kk, v)), wI, wG, ew),
        Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, wG)} <> v, Core.own(q, mr, 1n+d, i, Nat.add(kk, wG)), Core.own(q, rest, 1n+d, i, Nat.add(kk, wG)), ih))

# The own steps of a mapped forest's parent are those of the forest's: each image is as wide
# as its tree.
law own_mapL:
  for ch: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +input: +List<Nat>
  for +kr: Nat
  for +q: Nat
  for +d: Nat
  for +i: Nat
  for +kk: Nat
  for +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}
  for +r: {Core.reads(ch, g, items, input, kr) == True{} : Bool}
  {Core.own(q, mapG(ch, eG(g), g, pb, pr), d, i, kk) == Core.own(q, ch, d, i, kk) : +List<Core.Bsr>}

def own_mapL(ch, items, g, x, pb, pr, l, dead, input, kr, q, d, i, kk, ok, r):
  match ch items:
    case Nil{} _:
      {==}
    case Con{Core.Leaf{+a}, +rest} Con{Core.Terminal{+t}, +more}:
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, kr), a), Core.reads(rest, g, more, input, 1n+kr)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, t), m2, r)
      +w = {Core.width(Core.Leaf{a}) : Nat}
      Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)} <> v,
        Core.own(q, mapG(rest, eG(g), g, pb, pr), 1n+d, i, Nat.add(kk, w)), Core.own(q, rest, 1n+d, i, Nat.add(kk, w)),
        own_mapL(rest, more, g, x, pb, pr, l, dead, input, 1n+kr, q, 1n+d, i, Nat.add(kk, w), ok, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, kr), a), Core.reads(rest, g, more, input, 1n+kr), r2)))
    case Con{Core.Leaf{+a}, +rest} Nil{}:
      Empty.absurd({Core.own(q, mapG(Core.Leaf{a} <> rest, eG(g), g, pb, pr), d, i, kk) == Core.own(q, Core.Leaf{a} <> rest, d, i, kk) : +List<Core.Bsr>}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +rest} Con{Core.Nonterminal{+y, +nd}, +more}:
      Empty.absurd({Core.own(q, mapG(Core.Leaf{a} <> rest, eG(g), g, pb, pr), d, i, kk) == Core.own(q, Core.Leaf{a} <> rest, d, i, kk) : +List<Core.Bsr>}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch2}, +rest} Nil{}:
      Empty.absurd({Core.own(q, mapG(Core.Node{q2, ch2} <> rest, eG(g), g, pb, pr), d, i, kk) == Core.own(q, Core.Node{q2, ch2} <> rest, d, i, kk) : +List<Core.Bsr>}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch2}, +rest} Con{Core.Terminal{+t}, +more}:
      Empty.absurd({Core.own(q, mapG(Core.Node{q2, ch2} <> rest, eG(g), g, pb, pr), d, i, kk) == Core.own(q, Core.Node{q2, ch2} <> rest, d, i, kk) : +List<Core.Bsr>}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch2}, +rest} Con{Core.Nonterminal{+id, +nd}, +more}:
      +n2 = {Core.Node{q2, ch2} : Core.Tree}
      +wG = {Core.width(n2) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q2, id), Core.needOk(nd, wG)), Core.reads(ch2, g, Core.rhsOf(g, q2), input, kr)) : Bool}
      +o1 = Lemma.and_true_left(own, Core.reads(rest, g, more, input, Nat.add(kr, wG)), r)
      +rr = Lemma.and_true_right_side(own, Core.reads(rest, g, more, input, Nat.add(kr, wG)), r)
      own_node(q, q2, ch2, rest, d, i, kk, id, nd, g, x, pb, pr, l, dead, input, kr,
        reads_L([n2], [Core.Nonterminal{id, nd}], g, x, pb, pr, l, dead, input, kr, eG(g), ok, Lemma.and_true_intro(own, True{}, o1, {==}), e_reads(g, x, pb, pr, l, dead, input, G.endOf([n2], kr))),
        own_mapL(rest, more, g, x, pb, pr, l, dead, input, Nat.add(kr, wG), q, 1n+d, i, Nat.add(kk, wG), ok, rr))

# What an X node with acc to come gives: its steps come back from its image's, acc's steps are
# among its image's, and its image has a root where the node ends.
def XStepsN(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.allIn(Core.steps([Core.Node{q, ch}], k), C.lift(mLL(g, pb, pr), Core.steps([pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, acc, g, pb, pr), g, pb, pr), acc, szG(g))], k))) == True{} : Bool} &
  ({Core.allIn(Core.steps([acc], Nat.add(k, Core.width(Core.Node{q, ch}))), Core.steps([pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, acc, g, pb, pr), g, pb, pr), acc, szG(g))], k)) == True{} : Bool} &
   (&J: Nat -> {Core.member(Core.Bsr{szG(g), 2n, k, Nat.add(k, Core.width(Core.Node{q, ch})), J},
       C.rootsAfter(Nat.add(k, Core.width(Core.Node{q, ch})), Core.steps([pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, acc, g, pb, pr), g, pb, pr), acc, szG(g))], k), szG(g), 1n+szG(g))) == True{} : Bool}))

def SOutN(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(mLL(g, pb, pr), Core.steps(pickL(b1, b2, q, mapG(ch, eG(g), g, pb, pr), mapG(ch, roundG(ch, eG(g), g, pb, pr), g, pb, pr), eG(g), szG(g)) <> mapG(ts, eG(g), g, pb, pr), k))) == True{} : Bool} &
  ({Bool.or(b1, b2) == True{} : Bool} -> XStepsN(b1, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k))

def XSteps(+f: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.allIn(Core.steps(headF(f), k), C.lift(mLL(g, pb, pr), Core.steps([headT(mapG(f, acc, g, pb, pr))], k))) == True{} : Bool} &
  ({Core.allIn(Core.steps([acc], G.endOf(headF(f), k)), Core.steps([headT(mapG(f, acc, g, pb, pr))], k)) == True{} : Bool} &
   (&J: Nat -> {Core.member(Core.Bsr{szG(g), 2n, k, G.endOf(headF(f), k), J}, C.rootsAfter(G.endOf(headF(f), k), Core.steps([headT(mapG(f, acc, g, pb, pr))], k), szG(g), 1n+szG(g))) == True{} : Bool}))

def SOut(+f: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  {Core.allIn(Core.steps(f, k), C.lift(mLL(g, pb, pr), Core.steps(mapG(f, eG(g), g, pb, pr), k))) == True{} : Bool} &
  ({isX(f, pb, pr) == True{} : Bool} -> XSteps(f, acc, g, x, pb, pr, l, dead, input, k))

# From an X node's own facts to the forest it heads.
def x_first(+hd: Core.Tree, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +mts: +List<Core.Tree>, +m: C.StepMap, +k: Nat,
  +h1: {Core.allIn(Core.steps([Core.Node{q, ch}], k), C.lift(m, Core.steps([hd], k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(m, Core.steps(mts, Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool},
  +ew: {G.endOf([hd], k) == Nat.add(k, Core.width(Core.Node{q, ch})) : Nat})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(m, Core.steps(hd <> mts, k))) == True{} : Bool}:
  +all = {Core.steps(hd <> mts, k) : +List<Core.Bsr>}
  +L = {C.lift(m, all) : +List<Core.Bsr>}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +hin = PI.steps_app_left([hd], mts, k, all, PL.all_in_refl(all))
  +tin = PI.steps_app_right([hd], mts, k, all, PL.all_in_refl(all))
  +tin2 = Equal.trans(Bool, Core.allIn(Core.steps(mts, Nat.add(k, wG)), all), Core.allIn(Core.steps(mts, G.endOf([hd], k)), all), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mts, v), all), Nat.add(k, wG), G.endOf([hd], k), Equal.sym(Nat, G.endOf([hd], k), Nat.add(k, wG), ew)), tin)
  +a1 = PC.all_in_trans(Core.steps([Core.Node{q, ch}], k), C.lift(m, Core.steps([hd], k)), L, h1, PC.lift_mono(m, Core.steps([hd], k), all, hin))
  +a2 = PC.all_in_trans(Core.steps(ts, Nat.add(k, wG)), C.lift(m, Core.steps(mts, Nat.add(k, wG))), L, iht, PC.lift_mono(m, Core.steps(mts, Nat.add(k, wG)), all, tin2))
  PA.steps_join([Core.Node{q, ch}], ts, k, L, a1, a2)

# An image as wide as the node.
def hd_end(+hd: Core.Tree, +kids: +List<Core.Tree>, +q: Nat, +ch: +List<Core.Tree>, +sz: Nat, +k: Nat,
  +eq: {hd == Core.Node{sz, kids} : Core.Tree},
  +lv: {Core.leaves(kids) == List.append(&2, Nat, Core.leaves(ch), []) : +List<Nat>})
  -> {G.endOf([hd], k) == Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}:
  +lv2 = Equal.trans(+List<Nat>, Core.leaves(kids), List.append(&2, Nat, Core.leaves(ch), []), Core.leaves(ch), lv, nil_tail(Core.leaves(ch)))
  Equal.trans(Nat, G.endOf([hd], k), G.endOf([Core.Node{sz, kids}], k), Nat.add(k, Core.width(Core.Node{q, ch})),
    Equal.cong(Core.Tree, Nat, v => G.endOf([v], k), hd, Core.Node{sz, kids}, eq),
    Equal.cong(Nat, Nat, v => Nat.add(k, v), Core.width(Core.Node{sz, kids}), Core.width(Core.Node{q, ch}), PI.width_eq(sz, q, kids, ch, lv2)))

# A round reads a token at least.
def Wide(+q2: Nat, +ch2: +List<Core.Tree>) -> Type:
  &w: Nat -> {Core.width(Core.Node{q2, ch2}) == 1n+w : Nat}

def r_wide(rhs: +List<Core.Sym>, ch2: +List<Core.Tree>, +q2: Nat, +g: +List<Core.Production>, +input: +List<Nat>, +e: Nat,
  +hs: {C.startsT(rhs) == True{} : Bool},
  +rc: {Core.reads(ch2, g, rhs, input, e) == True{} : Bool}) -> Wide(q2, ch2):
  match rhs ch2:
    case Con{Core.Terminal{+t}, +rr} Con{Core.Leaf{+a}, +rest}:
      {(List.length(&2, Nat, List.append(&2, Nat, Core.leaves(rest), [])), {==}) : Wide(q2, Core.Leaf{a} <> rest)}
    case Con{Core.Terminal{+t}, +rr} Con{Core.Node{+q3, +ch3}, +rest}:
      Empty.absurd(Wide(q2, Core.Node{q3, ch3} <> rest), Lemma.false_is_not_true(rc))
    case Con{Core.Terminal{+t}, +rr} Nil{}:
      Empty.absurd(Wide(q2, []), Lemma.false_is_not_true(rc))
    case Con{Core.Nonterminal{+y, +nd}, +rr} _:
      Empty.absurd(Wide(q2, ch2), Lemma.false_is_not_true(hs))
    case Nil{} _:
      Empty.absurd(Wide(q2, ch2), Lemma.false_is_not_true(hs))

# ---- a node of pb ----

def base_x(+acc: Core.Tree, b2: Bool, +q: Nat, +bc: Core.Tree, +m1: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == True{} : Bool},
  +hm: {mapG([bc], eG(g), g, pb, pr) == [m1] : +List<Core.Tree>},
  +lvC: {Core.leaves(mapG([bc], eG(g), g, pb, pr)) == Core.leaves([bc]) : +List<Nat>},
  +ihc: {Core.allIn(Core.steps([bc], k), C.lift(mLL(g, pb, pr), Core.steps(mapG([bc], eG(g), g, pb, pr), k))) == True{} : Bool})
  -> XStepsN(True{}, b2, q, [bc], acc, g, x, pb, pr, l, dead, input, k):
  +sz = {szG(g) : Nat}
  +m = {mLL(g, pb, pr) : C.StepMap}
  +mch = {mapG([bc], eG(g), g, pb, pr) : +List<Core.Tree>}
  +kids = {List.append(&2, Core.Tree, mch, [acc]) : +List<Core.Tree>}
  +S = {Core.steps([Core.Node{sz, kids}], k) : +List<Core.Bsr>}
  +oF = {Core.own(sz, kids, 0n, k, k) : +List<Core.Bsr>}
  +sK = {List.append(&2, Core.Bsr, Core.steps(kids, k), []) : +List<Core.Bsr>}
  +hOwnF = PC.all_in_weaken_left(oF, oF, sK, PL.all_in_refl(oF))
  +hKids = PP.in_app_left(Core.steps(kids, k), [], S, PC.all_in_weaken_right(sK, oF, sK, PL.all_in_refl(sK)))
  +hM = PI.steps_app_left(mch, [acc], k, S, hKids)
  +hAccR = PI.steps_app_right(mch, [acc], k, S, hKids)
  +wN = {Core.width(Core.Node{q, [bc]}) : Nat}
  +jN = {Nat.add(k, wN) : Nat}
  +eEnd = end_same(mch, [bc], q, k, lvC)
  +hAcc = Equal.trans(Bool, Core.allIn(Core.steps([acc], jN), S), Core.allIn(Core.steps([acc], G.endOf(mch, k)), S), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps([acc], v), S), jN, G.endOf(mch, k), Equal.sym(Nat, G.endOf(mch, k), jN, eEnd)), hAccR)
  +w1 = {Core.width(m1) : Nat}
  +wB = {Core.width(bc) : Nat}
  +wA = {Core.width(acc) : Nat}
  +hOwn2 = Equal.trans(Bool, Core.allIn(Core.own(sz, List.append(&2, Core.Tree, [m1], [acc]), 0n, k, k), S), Core.allIn(oF, S), True{},
    Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.own(sz, List.append(&2, Core.Tree, v, [acc]), 0n, k, k), S), [m1], mch, Equal.sym(+List<Core.Tree>, mch, [m1], hm)), hOwnF)
  +B1 = {Core.Bsr{sz, 1n, k, k, Nat.add(k, w1)} : Core.Bsr}
  +B2 = {Core.Bsr{sz, 2n, k, Nat.add(k, w1), Nat.add(Nat.add(k, w1), wA)} : Core.Bsr}
  +own1 = Lemma.and_true_left(Core.member(B1, S), Bool.and(Core.member(B2, S), True{}), hOwn2)
  +own2 = Lemma.and_true_left(Core.member(B2, S), True{}, Lemma.and_true_right_side(Core.member(B1, S), Bool.and(Core.member(B2, S), True{}), hOwn2))
  +lv1 = Equal.trans(+List<Nat>, Core.leaves([m1]), Core.leaves(mch), Core.leaves([bc]), Equal.cong(+List<Core.Tree>, +List<Nat>, v => Core.leaves(v), [m1], mch, Equal.sym(+List<Core.Tree>, mch, [m1], hm)), lvC)
  +ew1 = Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([m1]), Core.leaves([bc]), lv1)
  +ep = Lemma.nat_eq_sound(q, pb, e1)
  # the node's own step, from X = B L's step after B
  +mA = PI.same_in_lift(sz, rulesL(g, pb, pr), sz, 1n, k, k, w1, wB, S, q, 1n, own1, r_same(g, pb, pr, q, ep), PA.below_self(sz), ew1)
  +L = {C.lift(m, S) : +List<Core.Bsr>}
  +hOwnG = Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n, k, k, Nat.add(k, wB)}, L), True{}, mA, {==})
  +hch = PC.all_in_trans(Core.steps([bc], k), C.lift(m, Core.steps(mch, k)), L, ihc, PC.lift_mono(m, Core.steps(mch, k), S, hM))
  +hA = G.all_in_app(Core.own(q, [bc], 0n, k, k), List.append(&2, Core.Bsr, Core.steps([bc], k), []), L, hOwnG, G.all_in_app(Core.steps([bc], k), [], L, hch, {==}))
  # the root
  +J = {Nat.add(Nat.add(k, w1), wA) : Nat}
  +R = {C.rootsAfter(jN, S, sz, 1n+sz) : +List<Core.Bsr>}
  +mr = base_root(S, sz, 1n+sz, jN, k, Nat.add(k, w1), J, own2)
  +eA = Equal.trans(Nat, Nat.add(k, w1), Nat.add(k, wB), jN, Equal.cong(Nat, Nat, v => Nat.add(k, v), w1, wB, ew1),
    Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves([bc]), List.append(&2, Nat, Core.leaves([bc]), []), Equal.sym(+List<Nat>, List.append(&2, Nat, Core.leaves([bc]), []), Core.leaves([bc]), nil_tail(Core.leaves([bc])))))
  +mr2 = Equal.trans(Bool, Core.member(Core.Bsr{sz, 2n, k, jN, J}, R), Core.member(Core.Bsr{sz, 2n, k, Nat.add(k, w1), J}, R), True{},
    Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{sz, 2n, k, v, J}, R), jN, Nat.add(k, w1), Equal.sym(Nat, Nat.add(k, w1), jN, eA)), mr)
  {(hA, (hAcc, (J, mr2))) : XStepsN(True{}, b2, q, [bc], acc, g, x, pb, pr, l, dead, input, k)}

def base_shape(rhs: +List<Core.Sym>, ch: +List<Core.Tree>, +acc: Core.Tree, b2: Bool, +q: Nat, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == True{} : Bool},
  +h1: {C.oneItem(rhs) == True{} : Bool},
  +rc: {Core.reads(ch, g, rhs, input, k) == True{} : Bool},
  +lvC: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(mLL(g, pb, pr), Core.steps(mapG(ch, eG(g), g, pb, pr), k))) == True{} : Bool})
  -> XStepsN(True{}, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k):
  match rhs ch:
    case Con{+s, Nil{}} Con{Core.Leaf{+a}, Nil{}}:
      base_x(acc, b2, q, Core.Leaf{a}, Core.Leaf{a}, g, x, pb, pr, l, dead, input, k, e1, {==}, lvC, ihc)
    case Con{+s, Nil{}} Con{Core.Node{+q3, +ch3}, Nil{}}:
      base_x(acc, b2, q, Core.Node{q3, ch3}, headT(mapG([Core.Node{q3, ch3}], eG(g), g, pb, pr)), g, x, pb, pr, l, dead, input, k, e1, {==}, lvC, ihc)
    case Con{+s, Nil{}} Nil{}:
      Empty.absurd(XStepsN(True{}, b2, q, [], acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(rc))
    case Con{+s, Nil{}} Con{+c, Con{+c2, +r}}:
      +hl = PP.reads_length(c <> (c2 <> r), [s], g, input, k, rc)
      Empty.absurd(XStepsN(True{}, b2, q, c <> (c2 <> r), acc, g, x, pb, pr, l, dead, input, k),
        Lemma.false_is_not_true(Equal.cong(Nat, Bool, v => Nat.is_eq(v, 1n), 1n+(1n+List.length(&2, Core.Tree, r)), 1n, hl)))
    case Nil{} _:
      Empty.absurd(XStepsN(True{}, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(h1))
    case Con{+s, Con{+s2, +rr}} _:
      Empty.absurd(XStepsN(True{}, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(h1))

def WideN(+w2: Nat) -> Type:
  &w: Nat -> {w2 == 1n+w : Nat}

def RootAt(+S: +List<Core.Bsr>, +sz: Nat, +k: Nat, +jN: Nat) -> Type:
  &J: Nat -> {Core.member(Core.Bsr{sz, 2n, k, jN, J}, C.rootsAfter(jN, S, sz, 1n+sz)) == True{} : Bool}

# The root where a round ends: the root where it starts, moved on by the round's L step.
def round_root(+S: +List<Core.Bsr>, +sz: Nat, +k: Nat, +e: Nat, +wR: Nat, +w2: Nat, +wA: Nat, +J: Nat, +jN: Nat,
  +mz: {Core.member(Core.Bsr{sz, 2n, k, e, J}, C.rootsAfter(e, S, sz, 1n+sz)) == True{} : Bool},
  +my2: {Core.member(Core.Bsr{1n+sz, 2n, e, Nat.add(e, wR), Nat.add(Nat.add(e, wR), wA)}, S) == True{} : Bool},
  +ewR: {wR == w2 : Nat},
  +pos1: {Nat.add(e, w2) == jN : Nat},
  wide: WideN(w2)) -> RootAt(S, sz, k, jN):
  match wide:
    case (+w, hw):
      +J2 = {Nat.add(Nat.add(e, wR), wA) : Nat}
      +z = {Core.Bsr{sz, 2n, k, e, J} : Core.Bsr}
      +mz2 = G.all_in_member(C.rootsAfter(e, S, sz, 1n+sz), C.rootsAfter(Nat.add(e, w), S, sz, 1n+sz), z, roots_fuel(e, w, S, sz, 1n+sz), mz)
      +mext = ext_root(S, sz, 1n+sz, Nat.add(e, w), k, e, Nat.add(e, wR), J, J2, mz2, my2)
      +eW = Equal.trans(Nat, jN, Nat.add(e, w2), 1n+Nat.add(e, w), Equal.sym(Nat, Nat.add(e, w2), jN, pos1),
        Equal.trans(Nat, Nat.add(e, w2), Nat.add(e, 1n+w), 1n+Nat.add(e, w), Equal.cong(Nat, Nat, v => Nat.add(e, v), w2, 1n+w, hw), Lemma.add_succ_right(e, w)))
      +eR = Equal.trans(Nat, jN, Nat.add(e, w2), Nat.add(e, wR), Equal.sym(Nat, Nat.add(e, w2), jN, pos1), Equal.cong(Nat, Nat, v => Nat.add(e, v), w2, wR, Equal.sym(Nat, wR, w2, ewR)))
      +m1 = Equal.trans(Bool, Core.member(Core.Bsr{sz, 2n, k, jN, J2}, C.rootsAfter(jN, S, sz, 1n+sz)), Core.member(Core.Bsr{sz, 2n, k, jN, J2}, C.rootsAfter(1n+Nat.add(e, w), S, sz, 1n+sz)), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{sz, 2n, k, jN, J2}, C.rootsAfter(v, S, sz, 1n+sz)), jN, 1n+Nat.add(e, w), eW),
        Equal.trans(Bool, Core.member(Core.Bsr{sz, 2n, k, jN, J2}, C.rootsAfter(1n+Nat.add(e, w), S, sz, 1n+sz)), Core.member(Core.Bsr{sz, 2n, k, Nat.add(e, wR), J2}, C.rootsAfter(1n+Nat.add(e, w), S, sz, 1n+sz)), True{},
          Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{sz, 2n, k, v, J2}, C.rootsAfter(1n+Nat.add(e, w), S, sz, 1n+sz)), jN, Nat.add(e, wR), eR), mext))
      {(J2, m1) : RootAt(S, sz, k, jN)}

# A node of pr, with acc to come: the left child's facts, with this round in front of acc.
def round_xb(+acc: Core.Tree, +q: Nat, +q1: Nat, +ch1: +List<Core.Tree>, +q2: Nat, +ch2: +List<Core.Tree>, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +rr: Nat,
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +lh2: {Core.lhsIs(g, q2, rr) == True{} : Bool},
  +hrr: {C.roundsRead(g, rr) == True{} : Bool},
  +rc2: {Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, Core.width(Core.Node{q1, ch1}))) == True{} : Bool},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  +ihrS: {Core.allIn(Core.steps([Core.Node{q2, ch2}], Nat.add(k, Core.width(Core.Node{q1, ch1}))), C.lift(mLL(g, pb, pr), Core.steps(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q1, ch1}))))) == True{} : Bool},
  +ra: {Core.allIn(Core.steps([Core.Node{q1, ch1}], k), C.lift(mLL(g, pb, pr), Core.steps([headT(mapG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, pb, pr))], k))) == True{} : Bool},
  +rb: {Core.allIn(Core.steps([roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr)], Nat.add(k, Core.width(Core.Node{q1, ch1}))), Core.steps([headT(mapG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, pb, pr))], k)) == True{} : Bool},
  +J: Nat,
  +mz: {Core.member(Core.Bsr{szG(g), 2n, k, Nat.add(k, Core.width(Core.Node{q1, ch1})), J}, C.rootsAfter(Nat.add(k, Core.width(Core.Node{q1, ch1})), Core.steps([headT(mapG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, pb, pr))], k), szG(g), 1n+szG(g))) == True{} : Bool})
  -> XStepsN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, x, pb, pr, l, dead, input, k):
  +sz = {szG(g) : Nat}
  +E = {eG(g) : Core.Tree}
  +n1 = {Core.Node{q1, ch1} : Core.Tree}
  +n2 = {Core.Node{q2, ch2} : Core.Tree}
  +ch = {n1 <> [n2] : +List<Core.Tree>}
  +m = {mLL(g, pb, pr) : C.StepMap}
  +hd = {headT(mapG(ch, roundG(ch, acc, g, pb, pr), g, pb, pr)) : Core.Tree}
  +S = {Core.steps([hd], k) : +List<Core.Bsr>}
  +L = {C.lift(m, S) : +List<Core.Bsr>}
  +e = {Nat.add(k, Core.width(n1)) : Nat}
  +mR = {headT(mapG([n2], E, g, pb, pr)) : Core.Tree}
  +wR = {Core.width(mR) : Nat}
  +w2 = {Core.width(n2) : Nat}
  +wA = {Core.width(acc) : Nat}
  +jN = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
  +oA = {Core.own(1n+sz, [mR, acc], 0n, e, e) : +List<Core.Bsr>}
  +sA = {List.append(&2, Core.Bsr, Core.steps([mR, acc], e), []) : +List<Core.Bsr>}
  +hoA = PP.in_app_left(oA, sA, S, rb)
  +hsA = PP.in_app_left(Core.steps([mR, acc], e), [], S, PP.in_app_right(oA, sA, S, rb))
  +y1 = {Core.Bsr{1n+sz, 1n, e, e, Nat.add(e, wR)} : Core.Bsr}
  +y2 = {Core.Bsr{1n+sz, 2n, e, Nat.add(e, wR), Nat.add(Nat.add(e, wR), wA)} : Core.Bsr}
  +my1 = Lemma.and_true_left(Core.member(y1, S), Bool.and(Core.member(y2, S), True{}), hoA)
  +my2 = Lemma.and_true_left(Core.member(y2, S), True{}, Lemma.and_true_right_side(Core.member(y1, S), Bool.and(Core.member(y2, S), True{}), hoA))
  +hmR = PI.steps_app_left([mR], [acc], e, S, hsA)
  +hAccR = PI.steps_app_right([mR], [acc], e, S, hsA)
  +pos1 = G.end_node(q, ch, k)
  +pos = Equal.trans(Nat, G.endOf([mR], e), G.endOf([n2], e), jN, end_leaves(mapG([n2], E, g, pb, pr), [n2], e, ihr2), pos1)
  +hAcc = Equal.trans(Bool, Core.allIn(Core.steps([acc], jN), S), Core.allIn(Core.steps([acc], G.endOf([mR], e)), S), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps([acc], v), S), jN, G.endOf([mR], e), Equal.sym(Nat, G.endOf([mR], e), jN, pos)), hAccR)
  +ewR = Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([mR]), Core.leaves([n2]), ihr2)
  +ep = Lemma.nat_eq_sound(q, pr, e2)
  # the node's own steps, from the round's L step through the root
  +mP2 = rooted_lift(S, sz, rulesL(g, pb, pr), q, k, e, Nat.add(e, wR), J, mz, my1, r_rooted(g, pb, pr, q, ep), below_lp(sz))
  +mP2b = Equal.trans(Bool, Core.member(Core.Bsr{q, 2n, k, e, Nat.add(e, w2)}, L), Core.member(Core.Bsr{q, 2n, k, e, Nat.add(e, wR)}, L), True{},
    Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{q, 2n, k, e, Nat.add(e, v)}, L), w2, wR, Equal.sym(Nat, wR, w2, ewR)), mP2)
  +mP1 = head_lift(S, sz, rulesL(g, pb, pr), q, k, e, Nat.add(e, wR), J, mz, my1, r_head(g, pb, pr, q, ep), below_lp(sz))
  +P1 = {Core.Bsr{q, 1n, k, k, e} : Core.Bsr}
  +P2 = {Core.Bsr{q, 2n, k, e, Nat.add(e, w2)} : Core.Bsr}
  +hOwnG = Lemma.and_true_intro(Core.member(P1, L), Bool.and(Core.member(P2, L), True{}), mP1, Lemma.and_true_intro(Core.member(P2, L), True{}, mP2b, {==}))
  # its children: the left child's own facts, and R's
  +hn2 = PC.all_in_trans(Core.steps([n2], e), C.lift(m, Core.steps(mapG([n2], E, g, pb, pr), e)), L, ihrS, PC.lift_mono(m, Core.steps(mapG([n2], E, g, pb, pr), e), S, hmR))
  +hch = PA.steps_join([n1], [n2], k, L, ra, hn2)
  +hA = G.all_in_app(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), []), L, hOwnG, G.all_in_app(Core.steps(ch, k), [], L, hch, {==}))
  +hst = rounds_at(g, rr, q2, hrr, lh2)
  {(hA, (hAcc, round_root(S, sz, k, e, wR, w2, wA, J, jN, mz, my2, ewR, pos1, r_wide(Core.rhsOf(g, q2), ch2, q2, g, input, e, hst, rc2)))) : XStepsN(False{}, True{}, q, ch, acc, g, x, pb, pr, l, dead, input, k)}

def round_x(+acc: Core.Tree, +q: Nat, +q1: Nat, +ch1: +List<Core.Tree>, +q2: Nat, +ch2: +List<Core.Tree>, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +rr: Nat,
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +lh2: {Core.lhsIs(g, q2, rr) == True{} : Bool},
  +hrr: {C.roundsRead(g, rr) == True{} : Bool},
  +rc2: {Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, Core.width(Core.Node{q1, ch1}))) == True{} : Bool},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  +ihrS: {Core.allIn(Core.steps([Core.Node{q2, ch2}], Nat.add(k, Core.width(Core.Node{q1, ch1}))), C.lift(mLL(g, pb, pr), Core.steps(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q1, ch1}))))) == True{} : Bool},
  rec: XSteps(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, x, pb, pr, l, dead, input, k))
  -> XStepsN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, x, pb, pr, l, dead, input, k):
  match rec:
    case (ra, (rb, rcJ)):
      match rcJ:
        case (+J, mz):
          round_xb(acc, q, q1, ch1, q2, ch2, g, x, pb, pr, l, dead, input, k, rr, e2, lh2, hrr, rc2, ihr2, ihrS, ra, rb, J, mz)

# ---- a node of pr, both ways: with no round to come (the forest) and with acc ----

def steps_round_core(+q: Nat, +q1: Nat, +ch1: +List<Core.Tree>, +q2: Nat, +ch2: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == False{} : Bool},
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))))) == True{} : Bool},
  xF: XOut(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]} <> ts, eG(g), g, x, pb, pr, l, dead, input, k),
  rxE: XStepsN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], eG(g), g, x, pb, pr, l, dead, input, k),
  rxA: XStepsN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, x, pb, pr, l, dead, input, k))
  -> SOutN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], ts, acc, g, x, pb, pr, l, dead, input, k):
  match xF:
    case (+kidsF, (eqF, (rkF, lvF))):
      match rxE:
        case (aE, rest):
          +sz = {szG(g) : Nat}
          +E = {eG(g) : Core.Tree}
          +ch = {Core.Node{q1, ch1} <> [Core.Node{q2, ch2}] : +List<Core.Tree>}
          +mch = {mapG(ch, E, g, pb, pr) : +List<Core.Tree>}
          +rch = {mapG(ch, roundG(ch, E, g, pb, pr), g, pb, pr) : +List<Core.Tree>}
          +hdE = {pickL(False{}, True{}, q, mch, rch, E, sz) : Core.Tree}
          +b0 = {pickL(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, mch, rch, E, sz) : Core.Tree}
          +bc = Equal.trans(Core.Tree, b0, pickL(False{}, Nat.is_eq(q, pr), q, mch, rch, E, sz), hdE,
            Equal.cong(Bool, Core.Tree, v => pickL(v, Nat.is_eq(q, pr), q, mch, rch, E, sz), Nat.is_eq(q, pb), False{}, e1),
            Equal.cong(Bool, Core.Tree, v => pickL(False{}, v, q, mch, rch, E, sz), Nat.is_eq(q, pr), True{}, e2))
          +eqH = Equal.trans(Core.Tree, hdE, b0, Core.Node{sz, kidsF}, Equal.sym(Core.Tree, b0, hdE, bc), eqF)
          +ew = hd_end(hdE, kidsF, q, ch, sz, k, eqH, lvF)
          ({x_first(hdE, q, ch, ts, mapG(ts, E, g, pb, pr), mLL(g, pb, pr), k, aE, ihtS, ew) : {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(mLL(g, pb, pr), Core.steps(hdE <> mapG(ts, E, g, pb, pr), k))) == True{} : Bool}},
           e => rxA)

def steps_round_mid(+q: Nat, +q1: Nat, +ch1: +List<Core.Tree>, +q2: Nat, +ch2: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +rr: Nat,
  +e1: {Nat.is_eq(q, pb) == False{} : Bool},
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +lh2: {Core.lhsIs(g, q2, rr) == True{} : Bool},
  +hrr: {C.roundsRead(g, rr) == True{} : Bool},
  +rc2: {Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, Core.width(Core.Node{q1, ch1}))) == True{} : Bool},
  +ihr2: {Core.leaves(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr)) == Core.leaves([Core.Node{q2, ch2}]) : +List<Nat>},
  +ihrS: {Core.allIn(Core.steps([Core.Node{q2, ch2}], Nat.add(k, Core.width(Core.Node{q1, ch1}))), C.lift(mLL(g, pb, pr), Core.steps(mapG([Core.Node{q2, ch2}], eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q1, ch1}))))) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]}))))) == True{} : Bool},
  +hXch: {isX(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], pb, pr) == True{} : Bool},
  +hXf: {isX(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]} <> ts, pb, pr) == True{} : Bool},
  +id: Nat, +need: Core.Need, +more: +List<Core.Sym>,
  recE: SOut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], eG(g), g, pb, pr), g, x, pb, pr, l, dead, input, k),
  recA: SOut(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], roundG(Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], acc, g, pb, pr), g, x, pb, pr, l, dead, input, k),
  rdF: ROut(Core.Node{q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}]} <> ts, Core.Nonterminal{id, need} <> more, eG(g), g, x, pb, pr, l, dead, input, k))
  -> SOutN(False{}, True{}, q, Core.Node{q1, ch1} <> [Core.Node{q2, ch2}], ts, acc, g, x, pb, pr, l, dead, input, k):
  match recE:
    case (rE1, rE2):
      match recA:
        case (rA1, rA2):
          match rdF:
            case (f1, (f2, f3)):
              steps_round_core(q, q1, ch1, q2, ch2, ts, acc, g, x, pb, pr, l, dead, input, k, e1, e2, ihtS, f3(hXf),
                round_x(eG(g), q, q1, ch1, q2, ch2, g, x, pb, pr, l, dead, input, k, rr, e2, lh2, hrr, rc2, ihr2, ihrS, rE2(hXch)),
                round_x(acc, q, q1, ch1, q2, ch2, g, x, pb, pr, l, dead, input, k, rr, e2, lh2, hrr, rc2, ihr2, ihrS, rA2(hXch)))

def SGoal(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat) -> Type:
  SOutN(False{}, True{}, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k)

def steps_round_shape(+q: Nat, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  rhs: +List<Core.Sym>, c1: Core.Tree, crest: +List<Core.Tree>,
  +e1: {Nat.is_eq(q, pb) == False{} : Bool},
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +hshape: {C.recShape(rhs, x, g) == True{} : Bool},
  +rc: {Core.reads(c1 <> crest, g, rhs, input, k) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))))) == True{} : Bool},
  +ihrS: {Core.allIn(Core.steps(crest, G.endOf([c1], k)), C.lift(mLL(g, pb, pr), Core.steps(mapG(crest, eG(g), g, pb, pr), G.endOf([c1], k)))) == True{} : Bool},
  +ihr2: {Core.leaves(mapG(crest, eG(g), g, pb, pr)) == Core.leaves(crest) : +List<Nat>},
  recE: SOut(c1 <> crest, roundG(c1 <> crest, eG(g), g, pb, pr), g, x, pb, pr, l, dead, input, k),
  recA: SOut(c1 <> crest, roundG(c1 <> crest, acc, g, pb, pr), g, x, pb, pr, l, dead, input, k),
  rdF: ROut(Core.Node{q, c1 <> crest} <> ts, Core.Nonterminal{id, need} <> more, eG(g), g, x, pb, pr, l, dead, input, k))
  -> SOutN(False{}, True{}, q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k):
  match rhs c1 crest:
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Nil{}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +e = {Nat.add(k, w1) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +o2 = {Bool.and(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, e)) : Bool}
      +rc1 = Lemma.and_true_left(o1, Bool.and(o2, True{}), rc)
      +rcR = Lemma.and_true_left(o2, True{}, Lemma.and_true_right_side(o1, Bool.and(o2, True{}), rc))
      +lh1 = Lemma.and_true_left(Core.lhsIs(g, q1, y), Core.needOk(nx, w1), Lemma.and_true_left(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k), rc1))
      +o2a = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, e), rcR)
      +lh2 = Lemma.and_true_left(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2})), o2a)
      +rc2 = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, e), rcR)
      +hy = Lemma.and_true_left(Nat.is_eq(y, x), C.roundsRead(g, rr), hshape)
      +hrr = Lemma.and_true_right_side(Nat.is_eq(y, x), C.roundsRead(g, rr), hshape)
      +ey = Lemma.nat_eq_sound(y, x, hy)
      +lh1x = Equal.trans(Bool, Core.lhsIs(g, q1, x), Core.lhsIs(g, q1, y), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, q1, v), x, y, Equal.sym(Nat, y, x, ey)), lh1)
      +hXch = only_at(g, x, pb, pr, 0n, q1, ok_only(g, x, pb, pr, ok), lh1x)
      +hXf = Lemma.or_true_right_intro(Nat.is_eq(q, pb), Nat.is_eq(q, pr), e2)
      steps_round_mid(q, q1, ch1, q2, ch2, ts, acc, g, x, pb, pr, l, dead, input, k, rr, e1, e2, lh2, hrr, rc2, ihr2, ihrS, ihtS, hXch, hXf, id, need, more, recE, recA, rdF)
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Leaf{+a} _:
      Empty.absurd(SGoal(q, Core.Leaf{a} <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(rc))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Nil{}:
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, Core.width(Core.Node{q1, ch1}))), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      Empty.absurd(SGoal(q, [Core.Node{q1, ch1}], ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(Lemma.and_true_right_side(o1, False{}, rc)))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Leaf{+a}, +r3}:
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, Core.width(Core.Node{q1, ch1}))), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      Empty.absurd(SGoal(q, Core.Node{q1, ch1} <> (Core.Leaf{a} <> r3), ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(Lemma.and_true_right_side(o1, False{}, rc)))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Con{Core.Leaf{+a3}, +r3}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +o2 = {Bool.and(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, w1))) : Bool}
      Empty.absurd(SGoal(q, Core.Node{q1, ch1} <> (Core.Node{q2, ch2} <> (Core.Leaf{a3} <> r3)), ts, acc, g, x, pb, pr, l, dead, input, k),
        Lemma.false_is_not_true(Lemma.and_true_right_side(o2, False{}, Lemma.and_true_right_side(o1, Bool.and(o2, False{}), rc))))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Nil{}}} Core.Node{+q1, +ch1} Con{Core.Node{+q2, +ch2}, Con{Core.Node{+q3, +ch3}, +r3}}:
      +w1 = {Core.width(Core.Node{q1, ch1}) : Nat}
      +o1 = {Bool.and(Bool.and(Core.lhsIs(g, q1, y), Core.needOk(nx, w1)), Core.reads(ch1, g, Core.rhsOf(g, q1), input, k)) : Bool}
      +o2 = {Bool.and(Bool.and(Core.lhsIs(g, q2, rr), Core.needOk(nr, Core.width(Core.Node{q2, ch2}))), Core.reads(ch2, g, Core.rhsOf(g, q2), input, Nat.add(k, w1))) : Bool}
      Empty.absurd(SGoal(q, Core.Node{q1, ch1} <> (Core.Node{q2, ch2} <> (Core.Node{q3, ch3} <> r3)), ts, acc, g, x, pb, pr, l, dead, input, k),
        Lemma.false_is_not_true(Lemma.and_true_right_side(o2, False{}, Lemma.and_true_right_side(o1, Bool.and(o2, False{}), rc))))
    case Nil{} _ _:
      Empty.absurd(SGoal(q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Terminal{+t}, +r} _ _:
      Empty.absurd(SGoal(q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Nil{}} _ _:
      Empty.absurd(SGoal(q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Terminal{+t}, +r}} _ _:
      Empty.absurd(SGoal(q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))
    case Con{Core.Nonterminal{+y, +nx}, Con{Core.Nonterminal{+rr, +nr}, Con{+s, +r}}} _ _:
      Empty.absurd(SGoal(q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(hshape))

def steps_round_pre(+q: Nat, +c1: Core.Tree, +crest: +List<Core.Tree>, +ts: +List<Core.Tree>, +id: Nat, +need: Core.Need, +more: +List<Core.Sym>, +acc: Core.Tree,
  +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == False{} : Bool},
  +e2: {Nat.is_eq(q, pr) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +rc: {Core.reads(c1 <> crest, g, Core.rhsOf(g, q), input, k) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, c1 <> crest}))))) == True{} : Bool},
  recE: SOut(c1 <> crest, roundG(c1 <> crest, eG(g), g, pb, pr), g, x, pb, pr, l, dead, input, k),
  recA: SOut(c1 <> crest, roundG(c1 <> crest, acc, g, pb, pr), g, x, pb, pr, l, dead, input, k),
  rdF: ROut(Core.Node{q, c1 <> crest} <> ts, Core.Nonterminal{id, need} <> more, eG(g), g, x, pb, pr, l, dead, input, k),
  ihr: SOut(crest, eG(g), g, x, pb, pr, l, dead, input, G.endOf([c1], k)),
  rdR: ROut(crest, C.dropN(1n, Core.rhsOf(g, q)), eG(g), g, x, pb, pr, l, dead, input, G.endOf([c1], k)))
  -> SOutN(False{}, True{}, q, c1 <> crest, ts, acc, g, x, pb, pr, l, dead, input, k):
  match ihr:
    case (+ihrS, ihr3):
      match rdR:
        case (rd1, (+ihr2, rd3)):
          +ep = Lemma.nat_eq_sound(q, pr, e2)
          +hshape = Equal.trans(Bool, C.recShape(Core.rhsOf(g, q), x, g), C.recShape(Core.rhsOf(g, pr), x, g), True{},
            Equal.cong(Nat, Bool, v => C.recShape(Core.rhsOf(g, v), x, g), q, pr, ep), ok_shape(g, x, pb, pr, ok))
          steps_round_shape(q, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, Core.rhsOf(g, q), c1, crest, e1, e2, ok, hshape, rc, ihtS, ihrS, ihr2, recE, recA, rdF)

# ---- a node of pb, both ways ----

def base_fin(b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +lvC: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool},
  xE: XStepsN(True{}, b2, q, ch, eG(g), g, x, pb, pr, l, dead, input, k),
  xA: XStepsN(True{}, b2, q, ch, acc, g, x, pb, pr, l, dead, input, k))
  -> SOutN(True{}, b2, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k):
  match xE:
    case (aE, rest):
      +sz = {szG(g) : Nat}
      +E = {eG(g) : Core.Tree}
      +mch = {mapG(ch, E, g, pb, pr) : +List<Core.Tree>}
      +kE = {List.append(&2, Core.Tree, mch, [E]) : +List<Core.Tree>}
      +lvK = Equal.trans(+List<Nat>, Core.leaves(kE), List.append(&2, Nat, Core.leaves(mch), []), List.append(&2, Nat, Core.leaves(ch), []), PI.leaves_app(mch, [E]),
        Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, []), Core.leaves(mch), Core.leaves(ch), lvC))
      +ew = hd_end(Core.Node{sz, kE}, kE, q, ch, sz, k, {==}, lvK)
      (x_first(Core.Node{sz, kE}, q, ch, ts, mapG(ts, E, g, pb, pr), mLL(g, pb, pr), k, aE, ihtS, ew), e => xA)

def base_node(+b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +e1: {Nat.is_eq(q, pb) == True{} : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool},
  +lvC: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +ihcS: {Core.allIn(Core.steps(ch, k), C.lift(mLL(g, pb, pr), Core.steps(mapG(ch, eG(g), g, pb, pr), k))) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> SOutN(True{}, b2, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k):
  +ep = Lemma.nat_eq_sound(q, pb, e1)
  +h1 = Equal.trans(Bool, C.oneItem(Core.rhsOf(g, q)), C.oneItem(Core.rhsOf(g, pb)), True{}, Equal.cong(Nat, Bool, v => C.oneItem(Core.rhsOf(g, v)), q, pb, ep), ok_one(g, x, pb, pr, ok))
  base_fin(b2, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k, lvC, ihtS,
    base_shape(Core.rhsOf(g, q), ch, eG(g), b2, q, g, x, pb, pr, l, dead, input, k, e1, h1, rc, lvC, ihcS),
    base_shape(Core.rhsOf(g, q), ch, acc, b2, q, g, x, pb, pr, l, dead, input, k, e1, h1, rc, lvC, ihcS))

# ---- one node, by what it is ----

def node_steps(b1: Bool, b2: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +id: Nat,
  +eb1: {Nat.is_eq(q, pb) == b1 : Bool},
  +eb2: {Nat.is_eq(q, pr) == b2 : Bool},
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool},
  +lvC: {Core.leaves(mapG(ch, eG(g), g, pb, pr)) == Core.leaves(ch) : +List<Nat>},
  +ihcS: {Core.allIn(Core.steps(ch, k), C.lift(mLL(g, pb, pr), Core.steps(mapG(ch, eG(g), g, pb, pr), k))) == True{} : Bool},
  +ihtS: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool},
  prc: {Nat.is_eq(q, pb) == False{} : Bool} -> {Nat.is_eq(q, pr) == True{} : Bool} ->
    {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool} ->
    SOutN(False{}, True{}, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k))
  -> SOutN(b1, b2, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k):
  match b1:
    case True{}:
      base_node(b2, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k, eb1, ok, rc, lvC, ihcS, ihtS)
    case False{}:
      match b2:
        case True{}:
          prc(eb1, eb2, ihtS)
        case False{}:
          +sz = {szG(g) : Nat}
          +mch = {mapG(ch, eG(g), g, pb, pr) : +List<Core.Tree>}
          (PI.kept(q, ch, ts, mch, mapG(ts, eG(g), g, pb, pr), k, sz, rulesL(g, pb, pr), PI.lhs_bound(g, q, id, lh), ihcS, ihtS,
             own_mapL(ch, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, q, 0n, k, k, ok, rc), PI.width_eq(q, q, mch, ch, lvC)),
           e => Empty.absurd(XStepsN(False{}, False{}, q, ch, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e)))

def node_wrap_s(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  +id: Nat,
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool},
  prc: {Nat.is_eq(q, pb) == False{} : Bool} -> {Nat.is_eq(q, pr) == True{} : Bool} ->
    {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(mLL(g, pb, pr), Core.steps(mapG(ts, eG(g), g, pb, pr), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool} ->
    SOutN(False{}, True{}, q, ch, ts, acc, g, x, pb, pr, l, dead, input, k),
  ihc: SOut(ch, eG(g), g, x, pb, pr, l, dead, input, k),
  iht: SOut(ts, eG(g), g, x, pb, pr, l, dead, input, Nat.add(k, Core.width(Core.Node{q, ch}))),
  rdC: ROut(ch, Core.rhsOf(g, q), eG(g), g, x, pb, pr, l, dead, input, k))
  -> SOutN(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, ch, ts, acc, g, x, pb, pr, l, dead, input, k):
  match ihc:
    case (+ihcS, c2):
      match iht:
        case (+ihtS, t2):
          match rdC:
            case (d1, (+lvC, d3)):
              node_steps(Nat.is_eq(q, pb), Nat.is_eq(q, pr), q, ch, ts, acc, g, x, pb, pr, l, dead, input, k, id, {==}, {==}, ok, lh, rc, lvC, ihcS, ihtS, prc)

def leaf_steps(+a: Nat, +ts: +List<Core.Tree>, +acc: Core.Tree, +g: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +k: Nat,
  ih: SOut(ts, eG(g), g, x, pb, pr, l, dead, input, 1n+k))
  -> SOut(Core.Leaf{a} <> ts, acc, g, x, pb, pr, l, dead, input, k):
  match ih:
    case (+i1, i2):
      (i1, e => Empty.absurd(XSteps(Core.Leaf{a} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e)))

# EVERY STEP OF THE FOREST COMES BACK FROM ITS IMAGE'S, and an X node with acc to come has its
# steps back from its image, acc's steps inside its image, and a root where it ends.
law steps_L:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +input: +List<Nat>
  for +k: Nat
  for +acc: Core.Tree
  for +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  SOut(f, acc, g, x, pb, pr, l, dead, input, k)

def steps_L(f, items, g, x, pb, pr, l, dead, input, k, acc, ok, r):
  match f items:
    case Nil{} _:
      {({==}, e => Empty.absurd(XSteps([], acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(e))) : SOut([], acc, g, x, pb, pr, l, dead, input, k)}
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd(SOut(Core.Leaf{a} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+y, +need}, +more}:
      Empty.absurd(SOut(Core.Leaf{a} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +more}:
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, more, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, t), m2, r)
      +rts = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, more, input, 1n+k), r2)
      leaf_steps(a, ts, acc, g, x, pb, pr, l, dead, input, k, steps_L(ts, more, g, x, pb, pr, l, dead, input, 1n+k, eG(g), ok, rts))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd(SOut(Core.Node{q, ch} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+t}, +more}:
      Empty.absurd(SOut(Core.Node{q, ch} <> ts, acc, g, x, pb, pr, l, dead, input, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, Nil{}}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +w = {Core.width(Core.Node{q, []}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok1 = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k), ok1)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads([], g, Core.rhsOf(g, q), input, k), ok1)
      +lh = Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      node_wrap_s(q, [], ts, acc, g, x, pb, pr, l, dead, input, k, id, ok, lh, rc,
        e1 => e2 => i1 => Empty.absurd(SGoal(q, [], ts, acc, g, x, pb, pr, l, dead, input, k),
          nil_round(Core.rhsOf(g, q), x, g, input, k,
            Equal.trans(Bool, C.recShape(Core.rhsOf(g, q), x, g), C.recShape(Core.rhsOf(g, pr), x, g), True{},
              Equal.cong(Nat, Bool, v => C.recShape(Core.rhsOf(g, v), x, g), q, pr, Lemma.nat_eq_sound(q, pr, e2)), ok_shape(g, x, pb, pr, ok)), rc)),
        steps_L([], Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc),
        steps_L(ts, more, g, x, pb, pr, l, dead, input, Nat.add(k, w), eG(g), ok, rt),
        reads_L([], Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc, e_reads(g, x, pb, pr, l, dead, input, k)))
    case Con{Core.Node{+q, Con{+c1, +crest}}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +ch2 = {c1 <> crest : +List<Core.Tree>}
      +w = {Core.width(Core.Node{q, ch2}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok1 = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k), ok1)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch2, g, Core.rhsOf(g, q), input, k), ok1)
      +lh = Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)
      +rdr = PA.reads_drop(1n, c1 <> crest, Core.rhsOf(g, q), g, input, k, rc)
      node_wrap_s(q, ch2, ts, acc, g, x, pb, pr, l, dead, input, k, id, ok, lh, rc,
        e1 => e2 => i1 => steps_round_pre(q, c1, crest, ts, id, need, more, acc, g, x, pb, pr, l, dead, input, k, e1, e2, ok, rc, i1,
          steps_L(c1 <> crest, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, roundG(c1 <> crest, eG(g), g, pb, pr), ok, rc),
          steps_L(c1 <> crest, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, roundG(c1 <> crest, acc, g, pb, pr), ok, rc),
          reads_L(Core.Node{q, c1 <> crest} <> ts, Core.Nonterminal{id, need} <> more, g, x, pb, pr, l, dead, input, k, eG(g), ok, r, e_reads(g, x, pb, pr, l, dead, input, G.endOf([Core.Node{q, c1 <> crest}], k))),
          steps_L(crest, C.dropN(1n, Core.rhsOf(g, q)), g, x, pb, pr, l, dead, input, G.endOf([c1], k), eG(g), ok, rdr),
          reads_L(crest, C.dropN(1n, Core.rhsOf(g, q)), g, x, pb, pr, l, dead, input, G.endOf([c1], k), eG(g), ok, rdr, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(crest), G.endOf([c1], k))))),
        steps_L(ch2, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc),
        steps_L(ts, more, g, x, pb, pr, l, dead, input, Nat.add(k, w), eG(g), ok, rt),
        reads_L(ch2, Core.rhsOf(g, q), g, x, pb, pr, l, dead, input, k, eG(g), ok, rc, e_reads(g, x, pb, pr, l, dead, input, G.endOf(headF(ch2), k))))

# ======== LOOP IS A COVER ========

def loop_node(+g: +List<Core.Production>, +start: Nat, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat, +input: +List<Nat>, +q: Nat, +ch: +List<Core.Tree>,
  +len: {List.length(&2, Nat, Core.leaves([Core.Node{q, ch}])) == List.length(&2, Nat, input) : Nat},
  rd: ROut([Core.Node{q, ch}], [Core.Nonterminal{start, Core.Anything{}}], eG(g), g, x, pb, pr, l, dead, input, 0n),
  sd: SOut([Core.Node{q, ch}], eG(g), g, x, pb, pr, l, dead, input, 0n))
  -> &other: Core.Tree -> Core.ParseTree(fL(g, x, pb, pr, l, dead), start, input, other) &
       {Core.allIn(Core.steps([Core.Node{q, ch}], 0n), C.liftChain([mLL(g, pb, pr)], Core.steps([other], 0n))) == True{} : Bool}:
  match rd:
    case (+r1, (+r2, r3)):
      match sd:
        case (+s1, s2):
          +other = {headT(mapG([Core.Node{q, ch}], eG(g), g, pb, pr)) : Core.Tree}
          +lF = Equal.trans(Nat, List.length(&2, Nat, Core.leaves([other])), List.length(&2, Nat, Core.leaves([Core.Node{q, ch}])), List.length(&2, Nat, input),
            Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([other]), Core.leaves([Core.Node{q, ch}]), r2), len)
          (other, ((r1, lF), s1))

def loop_tree(+g: +List<Core.Production>, +start: Nat, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat,
  +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool},
  +input: +List<Nat>, tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree))
  -> &other: Core.Tree -> Core.ParseTree(fL(g, x, pb, pr, l, dead), start, input, other) &
       {Core.allIn(Core.steps([tree], 0n), C.liftChain([mLL(g, pb, pr)], Core.steps([other], 0n))) == True{} : Bool}:
  match tree:
    case Core.Leaf{+lb}:
      match pt:
        case (+r, len):
          Empty.absurd(&other: Core.Tree -> Core.ParseTree(fL(g, x, pb, pr, l, dead), start, input, other) &
            {Core.allIn(Core.steps([Core.Leaf{lb}], 0n), C.liftChain([mLL(g, pb, pr)], Core.steps([other], 0n))) == True{} : Bool},
            Lemma.false_is_not_true(r))
    case Core.Node{+q, +ch}:
      match pt:
        case (+r, +len):
          +items = {[Core.Nonterminal{start, Core.Anything{}}] : +List<Core.Sym>}
          loop_node(g, start, x, pb, pr, l, dead, input, q, ch, len,
            reads_L([Core.Node{q, ch}], items, g, x, pb, pr, l, dead, input, 0n, eG(g), ok, r, e_reads(g, x, pb, pr, l, dead, input, G.endOf([Core.Node{q, ch}], 0n))),
            steps_L([Core.Node{q, ch}], items, g, x, pb, pr, l, dead, input, 0n, eG(g), ok, r))

# LOOP IS A COVER: for X = B and X = X R, X's only productions, with every production of R
# starting with a terminal, F covers G through the loop's map. L and dead need not be fresh.
law loop_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +pb: Nat
  for +pr: Nat
  for +l: Nat
  for +dead: Nat
  for +ok: {C.loopOkAt(g, x, pb, pr) == True{} : Bool}
  C.Covers(g, start, C.grammarPart(C.loop(g, x, pb, pr, l, dead)), start, [C.mapPart(C.loop(g, x, pb, pr, l, dead))])

def loop_covers(g, start, x, pb, pr, l, dead, ok):
  input => tree => pt => loop_tree(g, start, x, pb, pr, l, dead, ok, input, tree, pt)
