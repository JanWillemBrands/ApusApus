import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_GLL.bend as G
import ./PROOF_LL1.bend as PL
import ./PROOF_COVER.bend as PC
import ./PROOF_PRUNE.bend as PP
import ./PROOF_INLINE.bend as PI
import ./PROOF_DECIDE.bend as PD

# ABSTRACT IS A COVER. For productions ps = p₀ … of X that share their first a ≥ 1 items α,
# the grammar `abstract` makes (ps killed, X = α N at |G|, and N = γ for the t-th of ps at
# |G| + 1 + t) covers G: every parse tree of G maps to a parse tree of F (each node of a
# production of ps becomes a node of X = α N whose last child is a node of N holding the
# children after α), and every step of the G tree is among the F tree's steps carried back:
# the steps over α by Same, the steps over γ by Joined (their start from the step of α's
# last item, which ends where N starts).

# ======== THE PIECES ========

# The position of q among ps, if it is there.
def posNext(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+t}:
      Some{1n+t}

def posHere(here: Bool, later: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match here:
    case True{}:
      Some{0n}
    case False{}:
      posNext(later)

def posIn(ps: +List<Nat>, +q: Nat) -> Maybe<&2, Nat>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      posHere(Nat.is_eq(q, p), posIn(rest, q))

def takeT(n: Nat, xs: +List<Core.Tree>) -> +List<Core.Tree>:
  match n xs:
    case 0n _:
      []
    case 1n+m Nil{}:
      []
    case 1n+m Con{+x, rest}:
      x <> takeT(m, rest)

def dropT(n: Nat, xs: +List<Core.Tree>) -> +List<Core.Tree>:
  match n xs:
    case 0n _:
      xs
    case 1n+m Nil{}:
      []
    case 1n+m Con{x, rest}:
      dropT(m, rest)

# A node with its children already mapped: a node of the t-th of ps becomes X = α N, its last
# child a node of N (production size + 1 + t) holding the children after α.
def spliceA(pos: Maybe<&2, Nat>, +q: Nat, +mch: +List<Core.Tree>, +size: Nat, +a: Nat) -> Core.Tree:
  match pos:
    case None{}:
      Core.Node{q, mch}
    case Some{+t}:
      Core.Node{size, List.append(&2, Core.Tree, takeT(a, mch), [Core.Node{Nat.add(size, 1n+t), dropT(a, mch)}])}

def mapA(f: +List<Core.Tree>, +ps: +List<Nat>, +size: Nat, +a: Nat) -> +List<Core.Tree>:
  match f:
    case Nil{}:
      []
    case Con{Core.Leaf{+x}, ts}:
      Core.Leaf{x} <> mapA(ts, ps, size, a)
    case Con{Core.Node{+q, ch}, ts}:
      spliceA(posIn(ps, q), q, mapA(ch, ps, size, a), size, a) <> mapA(ts, ps, size, a)

# ======== SYMBOLS ALIKE ========

law need_eq_sound:
  for a: Core.Need
  for b: Core.Need
  for h: {C.needEq(a, b) == True{} : Bool}
  {a == b : Core.Need}

def need_eq_sound(a, b, h):
  match a b:
    case Core.Anything{} Core.Anything{}:
      {==}
    case Core.Anything{} Core.Something{}:
      Empty.absurd({Core.Anything{} == Core.Something{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Anything{} Core.Nothing{}:
      Empty.absurd({Core.Anything{} == Core.Nothing{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Something{} Core.Anything{}:
      Empty.absurd({Core.Something{} == Core.Anything{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Something{} Core.Something{}:
      {==}
    case Core.Something{} Core.Nothing{}:
      Empty.absurd({Core.Something{} == Core.Nothing{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Nothing{} Core.Anything{}:
      Empty.absurd({Core.Nothing{} == Core.Anything{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Nothing{} Core.Something{}:
      Empty.absurd({Core.Nothing{} == Core.Something{} : Core.Need}, Lemma.false_is_not_true(h))
    case Core.Nothing{} Core.Nothing{}:
      {==}

law sym_eq_sound:
  for a: Core.Sym
  for b: Core.Sym
  for +h: {C.symEq(a, b) == True{} : Bool}
  {a == b : Core.Sym}

def sym_eq_sound(a, b, h):
  match a b:
    case Core.Terminal{+k1} Core.Terminal{+k2}:
      Equal.cong(Nat, Core.Sym, v => Core.Terminal{v}, k1, k2, Lemma.nat_eq_sound(k1, k2, h))
    case Core.Terminal{+k1} Core.Nonterminal{+i2, +n2}:
      Empty.absurd({Core.Terminal{k1} == Core.Nonterminal{i2, n2} : Core.Sym}, Lemma.false_is_not_true(h))
    case Core.Nonterminal{+i1, +n1} Core.Terminal{+k2}:
      Empty.absurd({Core.Nonterminal{i1, n1} == Core.Terminal{k2} : Core.Sym}, Lemma.false_is_not_true(h))
    case Core.Nonterminal{+i1, +n1} Core.Nonterminal{+i2, +n2}:
      +ei = Lemma.nat_eq_sound(i1, i2, Lemma.and_true_left(Nat.is_eq(i1, i2), C.needEq(n1, n2), h))
      +en = need_eq_sound(n1, n2, Lemma.and_true_right_side(Nat.is_eq(i1, i2), C.needEq(n1, n2), h))
      Equal.trans(Core.Sym, Core.Nonterminal{i1, n1}, Core.Nonterminal{i2, n1}, Core.Nonterminal{i2, n2},
        Equal.cong(Nat, Core.Sym, v => Core.Nonterminal{v, n1}, i1, i2, ei),
        Equal.cong(Core.Need, Core.Sym, v => Core.Nonterminal{i2, v}, n1, n2, en))

law syms_eq_sound:
  for a: +List<Core.Sym>
  for b: +List<Core.Sym>
  for +h: {C.symsEq(a, b) == True{} : Bool}
  {a == b : +List<Core.Sym>}

def syms_eq_sound(a, b, h):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      Empty.absurd({[] == y <> ys : +List<Core.Sym>}, Lemma.false_is_not_true(h))
    case Con{+x, +xs} Nil{}:
      Empty.absurd({x <> xs == [] : +List<Core.Sym>}, Lemma.false_is_not_true(h))
    case Con{+x, +xs} Con{+y, +ys}:
      +ex = sym_eq_sound(x, y, Lemma.and_true_left(C.symEq(x, y), C.symsEq(xs, ys), h))
      +es = syms_eq_sound(xs, ys, Lemma.and_true_right_side(C.symEq(x, y), C.symsEq(xs, ys), h))
      Equal.trans(+List<Core.Sym>, x <> xs, y <> xs, y <> ys,
        Equal.cong(Core.Sym, +List<Core.Sym>, v => v <> xs, x, y, ex),
        Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => y <> v, xs, ys, es))

# ======== LISTS, CUT AT a ========

def predN(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def isZ(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+m:
      False{}

def succ_inj(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, v => predN(v), 1n+a, 1n+b, h)

def succ_not_zero(+a: Nat, +h: {1n+a == 0n : Nat}) -> Empty:
  Lemma.false_is_not_true(Equal.cong(Nat, Bool, v => isZ(v), 1n+a, 0n, h))

law take_drop_T:
  for n: Nat
  for f: +List<Core.Tree>
  {List.append(&2, Core.Tree, takeT(n, f), dropT(n, f)) == f : +List<Core.Tree>}

def take_drop_T(n, f):
  match n f:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{+x, +rest}:
      Equal.cong(+List<Core.Tree>, +List<Core.Tree>, v => x <> v, List.append(&2, Core.Tree, takeT(m, rest), dropT(m, rest)), rest, take_drop_T(m, rest))

law take_drop_N:
  for n: Nat
  for f: +List<Core.Sym>
  {List.append(&2, Core.Sym, C.takeN(n, f), C.dropN(n, f)) == f : +List<Core.Sym>}

def take_drop_N(n, f):
  match n f:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{+x, +rest}:
      Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => x <> v, List.append(&2, Core.Sym, C.takeN(m, rest), C.dropN(m, rest)), rest, take_drop_N(m, rest))

law take_len:
  for n: Nat
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +h: {List.length(&2, Core.Tree, f) == List.length(&2, Core.Sym, items) : Nat}
  {List.length(&2, Core.Tree, takeT(n, f)) == List.length(&2, Core.Sym, C.takeN(n, items)) : Nat}

def take_len(n, f, items, h):
  match n f items:
    case 0n _ _:
      {==}
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{+y, +ys}:
      Empty.absurd({0n == 1n+List.length(&2, Core.Sym, C.takeN(m, ys)) : Nat}, succ_not_zero(List.length(&2, Core.Sym, ys), Equal.sym(Nat, 0n, 1n+List.length(&2, Core.Sym, ys), h)))
    case 1n+m Con{+x, +xs} Nil{}:
      Empty.absurd({1n+List.length(&2, Core.Tree, takeT(m, xs)) == 0n : Nat}, succ_not_zero(List.length(&2, Core.Tree, xs), h))
    case 1n+m Con{+x, +xs} Con{+y, +ys}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Tree, takeT(m, xs)), List.length(&2, Core.Sym, C.takeN(m, ys)),
        take_len(m, xs, ys, succ_inj(List.length(&2, Core.Tree, xs), List.length(&2, Core.Sym, ys), h)))

law drop_len:
  for n: Nat
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +h: {List.length(&2, Core.Tree, f) == List.length(&2, Core.Sym, items) : Nat}
  {List.length(&2, Core.Tree, dropT(n, f)) == List.length(&2, Core.Sym, C.dropN(n, items)) : Nat}

def drop_len(n, f, items, h):
  match n f items:
    case 0n _ _:
      h
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{+y, +ys}:
      Empty.absurd({0n == List.length(&2, Core.Sym, C.dropN(m, ys)) : Nat}, succ_not_zero(List.length(&2, Core.Sym, ys), Equal.sym(Nat, 0n, 1n+List.length(&2, Core.Sym, ys), h)))
    case 1n+m Con{+x, +xs} Nil{}:
      Empty.absurd({List.length(&2, Core.Tree, dropT(m, xs)) == 0n : Nat}, succ_not_zero(List.length(&2, Core.Tree, xs), h))
    case 1n+m Con{+x, +xs} Con{+y, +ys}:
      drop_len(m, xs, ys, succ_inj(List.length(&2, Core.Tree, xs), List.length(&2, Core.Sym, ys), h))

# ======== THE MAP KEEPS LEAVES, WIDTHS AND OWN STEPS ========

law splice_leaves_A:
  for pos: Maybe<&2, Nat>
  for +q: Nat
  for +mch: +List<Core.Tree>
  for +size: Nat
  for +a: Nat
  for +rest: +List<Core.Tree>
  {Core.leaves(spliceA(pos, q, mch, size, a) <> rest) == List.append(&2, Nat, Core.leaves(mch), Core.leaves(rest)) : +List<Nat>}

def splice_leaves_A(pos, q, mch, size, a, rest):
  match pos:
    case None{}:
      {==}
    case Some{+t}:
      +tk = {takeT(a, mch) : +List<Core.Tree>}
      +dr = {dropT(a, mch) : +List<Core.Tree>}
      +nn = {Core.Node{Nat.add(size, 1n+t), dr} : Core.Tree}
      +e1 = PI.leaves_app(tk, [nn])
      +e2 = Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(tk), v), List.append(&2, Nat, Core.leaves(dr), []), Core.leaves(dr), Lemma.append_nil_right(Core.leaves(dr)))
      +e3 = Equal.sym(+List<Nat>, Core.leaves(List.append(&2, Core.Tree, tk, dr)), List.append(&2, Nat, Core.leaves(tk), Core.leaves(dr)), PI.leaves_app(tk, dr))
      +e4 = Equal.cong(+List<Core.Tree>, +List<Nat>, v => Core.leaves(v), List.append(&2, Core.Tree, tk, dr), mch, take_drop_T(a, mch))
      +e = Equal.trans(+List<Nat>, Core.leaves(List.append(&2, Core.Tree, tk, [nn])), List.append(&2, Nat, Core.leaves(tk), List.append(&2, Nat, Core.leaves(dr), [])), Core.leaves(mch), e1,
        Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(tk), List.append(&2, Nat, Core.leaves(dr), [])), List.append(&2, Nat, Core.leaves(tk), Core.leaves(dr)), Core.leaves(mch), e2,
          Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(tk), Core.leaves(dr)), Core.leaves(List.append(&2, Core.Tree, tk, dr)), Core.leaves(mch), e3, e4)))
      Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(rest)), Core.leaves(List.append(&2, Core.Tree, tk, [nn])), Core.leaves(mch), e)

law map_leaves_A:
  for f: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {Core.leaves(mapA(f, ps, size, a)) == Core.leaves(f) : +List<Nat>}

def map_leaves_A(f, ps, size, a):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+x}, +ts}:
      Equal.cong(+List<Nat>, +List<Nat>, v => x <> v, Core.leaves(mapA(ts, ps, size, a)), Core.leaves(ts), map_leaves_A(ts, ps, size, a))
    case Con{Core.Node{+q, +ch}, +ts}:
      +mch = {mapA(ch, ps, size, a) : +List<Core.Tree>}
      +mts = {mapA(ts, ps, size, a) : +List<Core.Tree>}
      Equal.trans(+List<Nat>, Core.leaves(spliceA(posIn(ps, q), q, mch, size, a) <> mts), List.append(&2, Nat, Core.leaves(mch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
        splice_leaves_A(posIn(ps, q), q, mch, size, a, mts),
        Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(mch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(mts)), List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)),
          Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(mts)), Core.leaves(mch), Core.leaves(ch), map_leaves_A(ch, ps, size, a)),
          Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(ch), v), Core.leaves(mts), Core.leaves(ts), map_leaves_A(ts, ps, size, a))))

# A mapped node has the width of the node.
law head_width_A:
  for +q: Nat
  for +ch: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {Core.width(spliceA(posIn(ps, q), q, mapA(ch, ps, size, a), size, a)) == Core.width(Core.Node{q, ch}) : Nat}

def head_width_A(q, ch, ps, size, a):
  +mch = {mapA(ch, ps, size, a) : +List<Core.Tree>}
  Equal.trans(Nat, Core.width(spliceA(posIn(ps, q), q, mch, size, a)), List.length(&2, Nat, List.append(&2, Nat, Core.leaves(mch), [])), Core.width(Core.Node{q, ch}),
    Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([spliceA(posIn(ps, q), q, mch, size, a)]), List.append(&2, Nat, Core.leaves(mch), []), splice_leaves_A(posIn(ps, q), q, mch, size, a, [])),
    Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, List.append(&2, Nat, v, [])), Core.leaves(mch), Core.leaves(ch), map_leaves_A(ch, ps, size, a)))

law map_length_A:
  for f: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {List.length(&2, Core.Tree, mapA(f, ps, size, a)) == List.length(&2, Core.Tree, f) : Nat}

def map_length_A(f, ps, size, a):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+x}, +ts}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Tree, mapA(ts, ps, size, a)), List.length(&2, Core.Tree, ts), map_length_A(ts, ps, size, a))
    case Con{Core.Node{+q, +ch}, +ts}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Tree, mapA(ts, ps, size, a)), List.length(&2, Core.Tree, ts), map_length_A(ts, ps, size, a))

law end_map_A:
  for +f: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  for +k: Nat
  {G.endOf(mapA(f, ps, size, a), k) == G.endOf(f, k) : Nat}

def end_map_A(f, ps, size, a, k):
  +mf = {mapA(f, ps, size, a) : +List<Core.Tree>}
  Equal.trans(Nat, G.endOf(mf, k), Nat.add(k, List.length(&2, Nat, Core.leaves(mf))), G.endOf(f, k), G.end_eq(mf, k),
    Equal.trans(Nat, Nat.add(k, List.length(&2, Nat, Core.leaves(mf))), Nat.add(k, List.length(&2, Nat, Core.leaves(f))), G.endOf(f, k),
      Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves(mf), Core.leaves(f), map_leaves_A(f, ps, size, a)),
      Equal.sym(Nat, G.endOf(f, k), Nat.add(k, List.length(&2, Nat, Core.leaves(f))), G.end_eq(f, k))))

# A node's own steps do not change when its children are mapped.
law own_map_A:
  for +q: Nat
  for ch: +List<Core.Tree>
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {Core.own(q, mapA(ch, ps, size, a), d, i, k) == Core.own(q, ch, d, i, k) : +List<Core.Bsr>}

def own_map_A(q, ch, d, i, k, ps, size, a):
  match ch:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+x}, +ts}:
      +far = {Nat.add(k, Core.width(Core.Leaf{x})) : Nat}
      Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, far} <> v, Core.own(q, mapA(ts, ps, size, a), 1n+d, i, far), Core.own(q, ts, 1n+d, i, far), own_map_A(q, ts, 1n+d, i, far, ps, size, a))
    case Con{Core.Node{+q2, +c2}, +ts}:
      +h = {spliceA(posIn(ps, q2), q2, mapA(c2, ps, size, a), size, a) : Core.Tree}
      +wh = {Core.width(h) : Nat}
      +wn = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width_A(q2, c2, ps, size, a)
      Equal.trans(+List<Core.Bsr>, Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> Core.own(q, mapA(ts, ps, size, a), 1n+d, i, Nat.add(k, wh)),
        Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, wh)),
        Core.Bsr{q, 1n+d, i, k, Nat.add(k, wn)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, wn)),
        Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> v, Core.own(q, mapA(ts, ps, size, a), 1n+d, i, Nat.add(k, wh)), Core.own(q, ts, 1n+d, i, Nat.add(k, wh)), own_map_A(q, ts, 1n+d, i, Nat.add(k, wh), ps, size, a)),
        Equal.cong(Nat, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, Nat.add(k, v)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, v)), wh, wn, ew))

law take_map:
  for n: Nat
  for f: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {takeT(n, mapA(f, ps, size, a)) == mapA(takeT(n, f), ps, size, a) : +List<Core.Tree>}

def take_map(n, f, ps, size, a):
  match n f:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{Core.Leaf{+x}, +ts}:
      Equal.cong(+List<Core.Tree>, +List<Core.Tree>, v => Core.Leaf{x} <> v, takeT(m, mapA(ts, ps, size, a)), mapA(takeT(m, ts), ps, size, a), take_map(m, ts, ps, size, a))
    case 1n+m Con{Core.Node{+q, +ch}, +ts}:
      +h = {spliceA(posIn(ps, q), q, mapA(ch, ps, size, a), size, a) : Core.Tree}
      Equal.cong(+List<Core.Tree>, +List<Core.Tree>, v => h <> v, takeT(m, mapA(ts, ps, size, a)), mapA(takeT(m, ts), ps, size, a), take_map(m, ts, ps, size, a))

law drop_map:
  for n: Nat
  for f: +List<Core.Tree>
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  {dropT(n, mapA(f, ps, size, a)) == mapA(dropT(n, f), ps, size, a) : +List<Core.Tree>}

def drop_map(n, f, ps, size, a):
  match n f:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{Core.Leaf{+x}, +ts}:
      drop_map(m, ts, ps, size, a)
    case 1n+m Con{Core.Node{+q, +ch}, +ts}:
      drop_map(m, ts, ps, size, a)

# ======== F, PART BY PART ========

law need_eq_refl:
  for a: Core.Need
  {C.needEq(a, a) == True{} : Bool}

def need_eq_refl(a):
  match a:
    case Core.Anything{}:
      {==}
    case Core.Something{}:
      {==}
    case Core.Nothing{}:
      {==}

law sym_eq_refl:
  for a: Core.Sym
  {C.symEq(a, a) == True{} : Bool}

def sym_eq_refl(a):
  match a:
    case Core.Terminal{+k}:
      Lemma.nat_eq_refl(k)
    case Core.Nonterminal{+i, +nd}:
      Lemma.and_true_intro(Nat.is_eq(i, i), C.needEq(nd, nd), Lemma.nat_eq_refl(i), need_eq_refl(nd))

law syms_eq_refl:
  for a: +List<Core.Sym>
  {C.symsEq(a, a) == True{} : Bool}

def syms_eq_refl(a):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Lemma.and_true_intro(C.symEq(x, x), C.symsEq(xs, xs), sym_eq_refl(x), syms_eq_refl(xs))

law length_killAll:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +dead: Nat
  {List.length(&2, Core.Production, C.killAll(ps, g, dead)) == List.length(&2, Core.Production, g) : Nat}

def length_killAll(ps, g, dead):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Nat, List.length(&2, Core.Production, C.killAll(rest, C.kill(g, p, dead), dead)), List.length(&2, Core.Production, C.kill(g, p, dead)), List.length(&2, Core.Production, g),
        length_killAll(rest, C.kill(g, p, dead), dead), PI.length_kill(g, p, dead))

law rhs_killAll:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +dead: Nat
  for +q: Nat
  {Core.rhsOf(C.killAll(ps, g, dead), q) == Core.rhsOf(g, q) : +List<Core.Sym>}

def rhs_killAll(ps, g, dead, q):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(+List<Core.Sym>, Core.rhsOf(C.killAll(rest, C.kill(g, p, dead), dead), q), Core.rhsOf(C.kill(g, p, dead), q), Core.rhsOf(g, q),
        rhs_killAll(rest, C.kill(g, p, dead), dead, q), PI.rhs_kill(g, p, dead, q))

def isNone(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{t}:
      False{}

# Not among ps: not the first, and not among the rest.
def none_head(b: Bool, +later: Maybe<&2, Nat>, +h: {isNone(posHere(b, later)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

def none_next(m: Maybe<&2, Nat>, +h: {isNone(posNext(m)) == True{} : Bool}) -> {isNone(m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      h

def none_tail(b: Bool, +later: Maybe<&2, Nat>, +h: {isNone(posHere(b, later)) == True{} : Bool}) -> {isNone(later) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({isNone(later) == True{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      none_next(later, h)

law lhs_killAll_none:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +dead: Nat
  for +q: Nat
  for +id: Nat
  for +hn: {isNone(posIn(ps, q)) == True{} : Bool}
  {Core.lhsIs(C.killAll(ps, g, dead), q, id) == Core.lhsIs(g, q, id) : Bool}

def lhs_killAll_none(ps, g, dead, q, id, hn):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Bool, Core.lhsIs(C.killAll(rest, C.kill(g, p, dead), dead), q, id), Core.lhsIs(C.kill(g, p, dead), q, id), Core.lhsIs(g, q, id),
        lhs_killAll_none(rest, C.kill(g, p, dead), dead, q, id, none_tail(Nat.is_eq(q, p), posIn(rest, q), hn)),
        PI.lhs_kill_other(g, p, dead, q, id, none_head(Nat.is_eq(q, p), posIn(rest, q), hn)))

# What is known at a position among ps: N's production there, its rules, and that the
# production of ps there is one of X's starting with α.
def prodsOk(m: Maybe<&2, Nat>, +ps2: +List<Core.Production>, +g: +List<Core.Production>, +q: Nat, +n: Nat, +a: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+t}:
      Bool.and(C.symsEq(Core.rhsOf(ps2, t), C.dropN(a, Core.rhsOf(g, q))), Core.lhsIs(ps2, t, n))

def rulesFor(+g: +List<Core.Production>, +q: Nat, +a: Nat, +size: Nat, +nq: Nat) -> +List<C.Rule>:
  List.append(&2, C.Rule, C.shifted(a, size, 0n, q, 0n, C.Same{}),
    C.shifted(List.length(&2, Core.Sym, C.dropN(a, Core.rhsOf(g, q))), nq, 0n, q, a, C.Joined{size, a}))

def rulesOk(m: Maybe<&2, Nat>, +rules: +List<C.Rule>, +g: +List<Core.Production>, +q: Nat, +a: Nat, +size: Nat, +t0: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+t}:
      PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+Nat.add(t, t0))), rules)

def sharesOk(m: Maybe<&2, Nat>, +g: +List<Core.Production>, +q: Nat, +x: Nat, +a: Nat, +alpha: +List<Core.Sym>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+t}:
      Bool.and(Core.lhsIs(g, q, x), C.symsEq(C.takeN(a, Core.rhsOf(g, q)), alpha))

def prods_step(b: Bool, m: Maybe<&2, Nat>, +p: Nat, +rest: +List<Nat>, +g: +List<Core.Production>, +q: Nat, +n: Nat, +a: Nat,
  +eb: {Nat.is_eq(q, p) == b : Bool},
  +ih: {prodsOk(m, C.absProds(rest, g, n, a), g, q, n, a) == True{} : Bool})
  -> {prodsOk(posHere(b, m), C.absProds(p <> rest, g, n, a), g, q, n, a) == True{} : Bool}:
  match b:
    case True{}:
      +ep = Lemma.nat_eq_sound(q, p, eb)
      +e = Equal.trans(Bool, C.symsEq(C.dropN(a, Core.rhsOf(g, p)), C.dropN(a, Core.rhsOf(g, q))), C.symsEq(C.dropN(a, Core.rhsOf(g, p)), C.dropN(a, Core.rhsOf(g, p))), True{},
        Equal.cong(Nat, Bool, v => C.symsEq(C.dropN(a, Core.rhsOf(g, p)), C.dropN(a, Core.rhsOf(g, v))), q, p, ep), syms_eq_refl(C.dropN(a, Core.rhsOf(g, p))))
      Lemma.and_true_intro(C.symsEq(C.dropN(a, Core.rhsOf(g, p)), C.dropN(a, Core.rhsOf(g, q))), Nat.is_eq(n, n), e, Lemma.nat_eq_refl(n))
    case False{}:
      match m:
        case None{}:
          {==}
        case Some{+t}:
          ih

law prods_at:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +q: Nat
  for +n: Nat
  for +a: Nat
  {prodsOk(posIn(ps, q), C.absProds(ps, g, n, a), g, q, n, a) == True{} : Bool}

def prods_at(ps, g, q, n, a):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      prods_step(Nat.is_eq(q, p), posIn(rest, q), p, rest, g, q, n, a, {==}, prods_at(rest, g, q, n, a))

def rules_step(b: Bool, m: Maybe<&2, Nat>, +p: Nat, +rest: +List<Nat>, +g: +List<Core.Production>, +q: Nat, +a: Nat, +size: Nat, +t0: Nat,
  +eb: {Nat.is_eq(q, p) == b : Bool},
  +ih: {rulesOk(m, C.absRules(rest, g, a, size, 1n+t0), g, q, a, size, 1n+t0) == True{} : Bool})
  -> {rulesOk(posHere(b, m), C.absRules(p <> rest, g, a, size, t0), g, q, a, size, t0) == True{} : Bool}:
  match b:
    case True{}:
      +hd = {rulesFor(g, p, a, size, Nat.add(size, 1n+t0)) : +List<C.Rule>}
      +tl = {C.absRules(rest, g, a, size, 1n+t0) : +List<C.Rule>}
      +ep = Lemma.nat_eq_sound(q, p, eb)
      Equal.trans(Bool, PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+t0)), List.append(&2, C.Rule, hd, tl)), PI.rulesWithin(hd, List.append(&2, C.Rule, hd, tl)), True{},
        Equal.cong(Nat, Bool, v => PI.rulesWithin(rulesFor(g, v, a, size, Nat.add(size, 1n+t0)), List.append(&2, C.Rule, hd, tl)), q, p, ep),
        PI.within_app_left(hd, hd, tl, PI.within_refl(hd)))
    case False{}:
      match m:
        case None{}:
          {==}
        case Some{+t}:
          +hd = {rulesFor(g, p, a, size, Nat.add(size, 1n+t0)) : +List<C.Rule>}
          +tl = {C.absRules(rest, g, a, size, 1n+t0) : +List<C.Rule>}
          +e = Equal.cong(Nat, Bool, v => PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+v)), tl), 1n+Nat.add(t, t0), Nat.add(t, 1n+t0), Equal.sym(Nat, Nat.add(t, 1n+t0), 1n+Nat.add(t, t0), Lemma.add_succ_right(t, t0)))
          PI.within_app_right(rulesFor(g, q, a, size, Nat.add(size, 1n+(1n+Nat.add(t, t0)))), hd, tl,
            Equal.trans(Bool, PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+(1n+Nat.add(t, t0)))), tl), PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+Nat.add(t, 1n+t0))), tl), True{}, e, ih))

law rules_at:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +q: Nat
  for +a: Nat
  for +size: Nat
  for +t0: Nat
  {rulesOk(posIn(ps, q), C.absRules(ps, g, a, size, t0), g, q, a, size, t0) == True{} : Bool}

def rules_at(ps, g, q, a, size, t0):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      rules_step(Nat.is_eq(q, p), posIn(rest, q), p, rest, g, q, a, size, t0, {==}, rules_at(rest, g, q, a, size, 1n+t0))

def shares_step(b: Bool, m: Maybe<&2, Nat>, +p: Nat, +g: +List<Core.Production>, +q: Nat, +x: Nat, +a: Nat, +alpha: +List<Core.Sym>,
  +eb: {Nat.is_eq(q, p) == b : Bool},
  +hp: {Bool.and(Core.lhsIs(g, p, x), C.symsEq(C.takeN(a, Core.rhsOf(g, p)), alpha)) == True{} : Bool},
  +ih: {sharesOk(m, g, q, x, a, alpha) == True{} : Bool})
  -> {sharesOk(posHere(b, m), g, q, x, a, alpha) == True{} : Bool}:
  match b:
    case True{}:
      +ep = Lemma.nat_eq_sound(q, p, eb)
      Equal.trans(Bool, Bool.and(Core.lhsIs(g, q, x), C.symsEq(C.takeN(a, Core.rhsOf(g, q)), alpha)), Bool.and(Core.lhsIs(g, p, x), C.symsEq(C.takeN(a, Core.rhsOf(g, p)), alpha)), True{},
        Equal.cong(Nat, Bool, v => Bool.and(Core.lhsIs(g, v, x), C.symsEq(C.takeN(a, Core.rhsOf(g, v)), alpha)), q, p, ep), hp)
    case False{}:
      match m:
        case None{}:
          {==}
        case Some{+t}:
          ih

law shares_at:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +q: Nat
  for +x: Nat
  for +a: Nat
  for +alpha: +List<Core.Sym>
  for +hs: {C.shares(ps, g, x, a, alpha) == True{} : Bool}
  {sharesOk(posIn(ps, q), g, q, x, a, alpha) == True{} : Bool}

def shares_at(ps, g, q, x, a, alpha, hs):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hd = {Bool.and(Core.lhsIs(g, p, x), C.symsEq(C.takeN(a, Core.rhsOf(g, p)), alpha)) : Bool}
      shares_step(Nat.is_eq(q, p), posIn(rest, q), p, g, q, x, a, alpha, {==}, Lemma.and_true_left(hd, C.shares(rest, g, x, a, alpha), hs),
        shares_at(rest, g, q, x, a, alpha, Lemma.and_true_right_side(hd, C.shares(rest, g, x, a, alpha), hs)))

# The kept part has G's size.
def ek(+g: +List<Core.Production>, +p0: Nat, +rest: +List<Nat>, +dead: Nat) -> {List.length(&2, Core.Production, C.killAll(p0 <> rest, g, dead)) == List.length(&2, Core.Production, g) : Nat}:
  length_killAll(p0 <> rest, g, dead)

def topRhs(+g: +List<Core.Production>, +p0: Nat, +a: Nat, +n: Nat) -> +List<Core.Sym>:
  List.append(&2, Core.Sym, C.takeN(a, Core.rhsOf(g, p0)), [Core.Nonterminal{n, Core.Anything{}}])

law f_rhs_old_A:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  for +q: Nat
  for +hb: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  {Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), q) == Core.rhsOf(g, q) : +List<Core.Sym>}

def f_rhs_old_A(g, x, p0, rest, a, n, dead, q, hb):
  +kk = {C.killAll(p0 <> rest, g, dead) : +List<Core.Production>}
  +b = {Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a) : +List<Core.Production>}
  +hbk = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, kk)), C.below(q, List.length(&2, Core.Production, g)), True{},
    Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ek(g, p0, rest, dead)), hb)
  Equal.trans(+List<Core.Sym>, Core.rhsOf(List.append(&2, Core.Production, kk, b), q), Core.rhsOf(kk, q), Core.rhsOf(g, q), PI.rhs_app_old(kk, b, q, hbk), rhs_killAll(p0 <> rest, g, dead, q))

law f_lhs_old_A:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  for +q: Nat
  for +id: Nat
  for +hb: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  for +hn: {isNone(posIn(p0 <> rest, q)) == True{} : Bool}
  {Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), q, id) == Core.lhsIs(g, q, id) : Bool}

def f_lhs_old_A(g, x, p0, rest, a, n, dead, q, id, hb, hn):
  +kk = {C.killAll(p0 <> rest, g, dead) : +List<Core.Production>}
  +b = {Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a) : +List<Core.Production>}
  +hbk = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, kk)), C.below(q, List.length(&2, Core.Production, g)), True{},
    Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ek(g, p0, rest, dead)), hb)
  Equal.trans(Bool, Core.lhsIs(List.append(&2, Core.Production, kk, b), q, id), Core.lhsIs(kk, q, id), Core.lhsIs(g, q, id), PI.lhs_app_old(kk, b, q, id, hbk), lhs_killAll_none(p0 <> rest, g, dead, q, id, hn))

# F past G's size: the top production, then N's.
law f_rhs_at:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  for +j: Nat
  {Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), Nat.add(List.length(&2, Core.Production, g), j)) == Core.rhsOf(Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a), j) : +List<Core.Sym>}

def f_rhs_at(g, x, p0, rest, a, n, dead, j):
  +kk = {C.killAll(p0 <> rest, g, dead) : +List<Core.Production>}
  +b = {Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a) : +List<Core.Production>}
  +f = {List.append(&2, Core.Production, kk, b) : +List<Core.Production>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(f, Nat.add(List.length(&2, Core.Production, g), j)), Core.rhsOf(f, Nat.add(List.length(&2, Core.Production, kk), j)), Core.rhsOf(b, j),
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(f, Nat.add(v, j)), List.length(&2, Core.Production, g), List.length(&2, Core.Production, kk), Equal.sym(Nat, List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ek(g, p0, rest, dead))),
    PI.rhs_app_new(kk, b, j))

law f_lhs_at:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  for +j: Nat
  for +id: Nat
  {Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), Nat.add(List.length(&2, Core.Production, g), j), id) == Core.lhsIs(Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a), j, id) : Bool}

def f_lhs_at(g, x, p0, rest, a, n, dead, j, id):
  +kk = {C.killAll(p0 <> rest, g, dead) : +List<Core.Production>}
  +b = {Core.Production{x, topRhs(g, p0, a, n)} <> C.absProds(p0 <> rest, g, n, a) : +List<Core.Production>}
  +f = {List.append(&2, Core.Production, kk, b) : +List<Core.Production>}
  Equal.trans(Bool, Core.lhsIs(f, Nat.add(List.length(&2, Core.Production, g), j), id), Core.lhsIs(f, Nat.add(List.length(&2, Core.Production, kk), j), id), Core.lhsIs(b, j, id),
    Equal.cong(Nat, Bool, v => Core.lhsIs(f, Nat.add(v, j), id), List.length(&2, Core.Production, g), List.length(&2, Core.Production, kk), Equal.sym(Nat, List.length(&2, Core.Production, kk), List.length(&2, Core.Production, g), ek(g, p0, rest, dead))),
    PI.lhs_app_new(kk, b, j, id))

law f_rhs_top:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  {Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), List.length(&2, Core.Production, g)) == topRhs(g, p0, a, n) : +List<Core.Sym>}

def f_rhs_top(g, x, p0, rest, a, n, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), sz), Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), Nat.add(sz, 0n)), topRhs(g, p0, a, n),
    Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(C.abstracted(g, x, p0, rest, a, n, dead), v), sz, Nat.add(sz, 0n), Equal.sym(Nat, Nat.add(sz, 0n), sz, Lemma.add_zero_right(sz))),
    f_rhs_at(g, x, p0, rest, a, n, dead, 0n))

law f_lhs_top:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  {Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), List.length(&2, Core.Production, g), x) == True{} : Bool}

def f_lhs_top(g, x, p0, rest, a, n, dead):
  +sz = {List.length(&2, Core.Production, g) : Nat}
  Equal.trans(Bool, Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), sz, x), Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), Nat.add(sz, 0n), x), True{},
    Equal.cong(Nat, Bool, v => Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), v, x), sz, Nat.add(sz, 0n), Equal.sym(Nat, Nat.add(sz, 0n), sz, Lemma.add_zero_right(sz))),
    Equal.trans(Bool, Core.lhsIs(C.abstracted(g, x, p0, rest, a, n, dead), Nat.add(sz, 0n), x), Nat.is_eq(x, x), True{}, f_lhs_at(g, x, p0, rest, a, n, dead, 0n, x), Lemma.nat_eq_refl(x)))

# ======== FORESTS CUT AT a READ THEIR ITEMS CUT AT a ========

law reads_take:
  for a: Nat
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +gr: +List<Core.Production>
  for +input: +List<Nat>
  for +k: Nat
  for +h: {Core.reads(f, gr, items, input, k) == True{} : Bool}
  {Core.reads(takeT(a, f), gr, C.takeN(a, items), input, k) == True{} : Bool}

def reads_take(a, f, items, gr, input, k, h):
  match a f items:
    case 0n _ _:
      {==}
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{+z, +zr}:
      Empty.absurd({Core.reads([], gr, z <> C.takeN(m, zr), input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Leaf{+b}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Leaf{b} <> takeT(m, ts), gr, [], input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Node{q, ch} <> takeT(m, ts), gr, [], input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Leaf{+b}, +ts} Con{Core.Terminal{+tt}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, gr, rest, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(b, tt), more, h)
      Lemma.and_true_intro(Nat.is_eq(b, tt), Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(takeT(m, ts), gr, C.takeN(m, rest), input, 1n+k)), Lemma.and_true_left(Nat.is_eq(b, tt), more, h),
        Lemma.and_true_intro(Core.tokIs(Core.tokAt(input, k), b), Core.reads(takeT(m, ts), gr, C.takeN(m, rest), input, 1n+k), Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, gr, rest, input, 1n+k), r2),
          reads_take(m, ts, rest, gr, input, 1n+k, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, gr, rest, input, 1n+k), r2))))
    case 1n+m Con{Core.Leaf{+b}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      Empty.absurd({Core.reads(Core.Leaf{b} <> takeT(m, ts), gr, Core.Nonterminal{id, need} <> C.takeN(m, rest), input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +rest}:
      Empty.absurd({Core.reads(Core.Node{q, ch} <> takeT(m, ts), gr, Core.Terminal{tt} <> C.takeN(m, rest), input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(gr, q, id), Core.needOk(need, w)), Core.reads(ch, gr, Core.rhsOf(gr, q), input, k)) : Bool}
      Lemma.and_true_intro(own, Core.reads(takeT(m, ts), gr, C.takeN(m, rest), input, Nat.add(k, w)), Lemma.and_true_left(own, Core.reads(ts, gr, rest, input, Nat.add(k, w)), h),
        reads_take(m, ts, rest, gr, input, Nat.add(k, w), Lemma.and_true_right_side(own, Core.reads(ts, gr, rest, input, Nat.add(k, w)), h)))

law reads_drop:
  for a: Nat
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +gr: +List<Core.Production>
  for +input: +List<Nat>
  for +k: Nat
  for +h: {Core.reads(f, gr, items, input, k) == True{} : Bool}
  {Core.reads(dropT(a, f), gr, C.dropN(a, items), input, G.endOf(takeT(a, f), k)) == True{} : Bool}

def reads_drop(a, f, items, gr, input, k, h):
  match a f items:
    case 0n _ _:
      h
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{+z, +zr}:
      Empty.absurd({Core.reads([], gr, C.dropN(m, zr), input, k) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Leaf{+b}, +ts} Nil{}:
      Empty.absurd({Core.reads(dropT(m, ts), gr, [], input, G.endOf(takeT(m, ts), 1n+k)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({Core.reads(dropT(m, ts), gr, [], input, G.endOf(takeT(m, ts), Nat.add(k, Core.width(Core.Node{q, ch})))) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Leaf{+b}, +ts} Con{Core.Terminal{+tt}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, gr, rest, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(b, tt), more, h)
      reads_drop(m, ts, rest, gr, input, 1n+k, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, gr, rest, input, 1n+k), r2))
    case 1n+m Con{Core.Leaf{+b}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      Empty.absurd({Core.reads(dropT(m, ts), gr, C.dropN(m, rest), input, G.endOf(takeT(m, ts), 1n+k)) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +rest}:
      Empty.absurd({Core.reads(dropT(m, ts), gr, C.dropN(m, rest), input, G.endOf(takeT(m, ts), Nat.add(k, Core.width(Core.Node{q, ch})))) == True{} : Bool}, Lemma.false_is_not_true(h))
    case 1n+m Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(gr, q, id), Core.needOk(need, w)), Core.reads(ch, gr, Core.rhsOf(gr, q), input, k)) : Bool}
      reads_drop(m, ts, rest, gr, input, Nat.add(k, w), Lemma.and_true_right_side(own, Core.reads(ts, gr, rest, input, Nat.add(k, w)), h))

# Two left sides of one production are the same.
def lhs_unique(+g: +List<Core.Production>, +q: Nat, +x: Nat, +id: Nat,
  +hx: {Core.lhsIs(g, q, x) == True{} : Bool}, +hi: {Core.lhsIs(g, q, id) == True{} : Bool}) -> {id == x : Nat}:
  Equal.trans(Nat, id, C.lhsAt(g, q), x, Equal.sym(Nat, C.lhsAt(g, q), id, PI.lhs_at_eq(g, q, id, hi)), PI.lhs_at_eq(g, q, x, hx))

# A spliced node spells what the node spelled.
def splice_width_A(pos: Maybe<&2, Nat>, +q: Nat, +mch: +List<Core.Tree>, +ch: +List<Core.Tree>, +size: Nat, +a: Nat,
  +lv: {Core.leaves(mch) == Core.leaves(ch) : +List<Nat>}) -> {Core.width(spliceA(pos, q, mch, size, a)) == Core.width(Core.Node{q, ch}) : Nat}:
  Equal.trans(Nat, Core.width(spliceA(pos, q, mch, size, a)), List.length(&2, Nat, List.append(&2, Nat, Core.leaves(mch), [])), Core.width(Core.Node{q, ch}),
    Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([spliceA(pos, q, mch, size, a)]), List.append(&2, Nat, Core.leaves(mch), []), splice_leaves_A(pos, q, mch, size, a, [])),
    Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, List.append(&2, Nat, v, [])), Core.leaves(mch), Core.leaves(ch), lv))

# One node: kept (not among ps), or spliced (the t-th of ps).
def node_reads_A(pos: Maybe<&2, Nat>, +g: +List<Core.Production>, +x: Nat, +p0: Nat, +rest: +List<Nat>, +a: Nat, +n: Nat, +dead: Nat,
  +q: Nat, +id: Nat, +need: Core.Need, +ch: +List<Core.Tree>, +mch: +List<Core.Tree>, +mts: +List<Core.Tree>, +items: +List<Core.Sym>, +input: +List<Nat>, +k: Nat,
  +hs: {C.shares(p0 <> rest, g, x, a, C.takeN(a, Core.rhsOf(g, p0))) == True{} : Bool},
  +eq: {posIn(p0 <> rest, q) == pos : Maybe<&2, Nat>},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ihc: {Core.reads(mch, C.abstracted(g, x, p0, rest, a, n, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +iht: {Core.reads(mts, C.abstracted(g, x, p0, rest, a, n, dead), items, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  +lv: {Core.leaves(mch) == Core.leaves(ch) : +List<Nat>})
  -> {Core.reads(spliceA(pos, q, mch, List.length(&2, Core.Production, g), a) <> mts, C.abstracted(g, x, p0, rest, a, n, dead), Core.Nonterminal{id, need} <> items, input, k) == True{} : Bool}:
  match pos:
    case None{}:
      +f = {C.abstracted(g, x, p0, rest, a, n, dead) : +List<Core.Production>}
      +bq = PI.lhs_bound(g, q, id, lh)
      +hn = Equal.cong(Maybe<&2, Nat>, Bool, v => isNone(v), posIn(p0 <> rest, q), None{}, eq)
      +lf = Equal.trans(Bool, Core.lhsIs(f, q, id), Core.lhsIs(g, q, id), True{}, f_lhs_old_A(g, x, p0, rest, a, n, dead, q, id, bq, hn), lh)
      +ew = PI.width_eq(q, q, mch, ch, lv)
      +nk2 = Equal.trans(Bool, Core.needOk(need, Core.width(Core.Node{q, mch})), Core.needOk(need, Core.width(Core.Node{q, ch})), True{},
        Equal.cong(Nat, Bool, v => Core.needOk(need, v), Core.width(Core.Node{q, mch}), Core.width(Core.Node{q, ch}), ew), nk)
      +rc = Equal.trans(Bool, Core.reads(mch, f, Core.rhsOf(f, q), input, k), Core.reads(mch, f, Core.rhsOf(g, q), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(mch, f, v, input, k), Core.rhsOf(f, q), Core.rhsOf(g, q), f_rhs_old_A(g, x, p0, rest, a, n, dead, q, bq)), ihc)
      +rt = Equal.trans(Bool, Core.reads(mts, f, items, input, Nat.add(k, Core.width(Core.Node{q, mch}))), Core.reads(mts, f, items, input, Nat.add(k, Core.width(Core.Node{q, ch}))), True{},
        Equal.cong(Nat, Bool, v => Core.reads(mts, f, items, input, Nat.add(k, v)), Core.width(Core.Node{q, mch}), Core.width(Core.Node{q, ch}), ew), iht)
      +wm = {Core.width(Core.Node{q, mch}) : Nat}
      Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, wm)), Core.reads(mch, f, Core.rhsOf(f, q), input, k)), Core.reads(mts, f, items, input, Nat.add(k, wm)),
        Lemma.and_true_intro(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, wm)), Core.reads(mch, f, Core.rhsOf(f, q), input, k),
          Lemma.and_true_intro(Core.lhsIs(f, q, id), Core.needOk(need, wm), lf, nk2), rc),
        rt)
    case Some{+t}:
      +f = {C.abstracted(g, x, p0, rest, a, n, dead) : +List<Core.Production>}
      +size = {List.length(&2, Core.Production, g) : Nat}
      +alpha = {C.takeN(a, Core.rhsOf(g, p0)) : +List<Core.Sym>}
      +nq = {Nat.add(size, 1n+t) : Nat}
      +tk = {takeT(a, mch) : +List<Core.Tree>}
      +dr = {dropT(a, mch) : +List<Core.Tree>}
      +kids = {List.append(&2, Core.Tree, tk, [Core.Node{nq, dr}]) : +List<Core.Tree>}
      # q is one of X's and starts with α
      +sh = Equal.trans(Bool, sharesOk(Some{t}, g, q, x, a, alpha), sharesOk(posIn(p0 <> rest, q), g, q, x, a, alpha), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => sharesOk(v, g, q, x, a, alpha), Some{t}, posIn(p0 <> rest, q), Equal.sym(Maybe<&2, Nat>, posIn(p0 <> rest, q), Some{t}, eq)),
        shares_at(p0 <> rest, g, q, x, a, alpha, hs))
      +lx = Lemma.and_true_left(Core.lhsIs(g, q, x), C.symsEq(C.takeN(a, Core.rhsOf(g, q)), alpha), sh)
      +ea = syms_eq_sound(C.takeN(a, Core.rhsOf(g, q)), alpha, Lemma.and_true_right_side(Core.lhsIs(g, q, x), C.symsEq(C.takeN(a, Core.rhsOf(g, q)), alpha), sh))
      +eid = lhs_unique(g, q, x, id, lx, lh)
      +lid = Equal.trans(Bool, Core.lhsIs(f, size, id), Core.lhsIs(f, size, x), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(f, size, v), id, x, eid), f_lhs_top(g, x, p0, rest, a, n, dead))
      # N's production there
      +pm = Equal.trans(Bool, prodsOk(Some{t}, C.absProds(p0 <> rest, g, n, a), g, q, n, a), prodsOk(posIn(p0 <> rest, q), C.absProds(p0 <> rest, g, n, a), g, q, n, a), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => prodsOk(v, C.absProds(p0 <> rest, g, n, a), g, q, n, a), Some{t}, posIn(p0 <> rest, q), Equal.sym(Maybe<&2, Nat>, posIn(p0 <> rest, q), Some{t}, eq)),
        prods_at(p0 <> rest, g, q, n, a))
      +pr = {Core.rhsOf(C.absProds(p0 <> rest, g, n, a), t) : +List<Core.Sym>}
      +rN = Equal.trans(+List<Core.Sym>, Core.rhsOf(f, nq), pr, C.dropN(a, Core.rhsOf(g, q)), f_rhs_at(g, x, p0, rest, a, n, dead, 1n+t),
        syms_eq_sound(pr, C.dropN(a, Core.rhsOf(g, q)), Lemma.and_true_left(C.symsEq(pr, C.dropN(a, Core.rhsOf(g, q))), Core.lhsIs(C.absProds(p0 <> rest, g, n, a), t, n), pm)))
      +lN = Equal.trans(Bool, Core.lhsIs(f, nq, n), Core.lhsIs(C.absProds(p0 <> rest, g, n, a), t, n), True{}, f_lhs_at(g, x, p0, rest, a, n, dead, 1n+t, n),
        Lemma.and_true_right_side(C.symsEq(pr, C.dropN(a, Core.rhsOf(g, q))), Core.lhsIs(C.absProds(p0 <> rest, g, n, a), t, n), pm))
      # the width stays
      +ew = splice_width_A(Some{t}, q, mch, ch, size, a, lv)
      +wF = {Core.width(Core.Node{size, kids}) : Nat}
      +nk2 = Equal.trans(Bool, Core.needOk(need, wF), Core.needOk(need, Core.width(Core.Node{q, ch})), True{},
        Equal.cong(Nat, Bool, v => Core.needOk(need, v), wF, Core.width(Core.Node{q, ch}), ew), nk)
      +rt = Equal.trans(Bool, Core.reads(mts, f, items, input, Nat.add(k, wF)), Core.reads(mts, f, items, input, Nat.add(k, Core.width(Core.Node{q, ch}))), True{},
        Equal.cong(Nat, Bool, v => Core.reads(mts, f, items, input, Nat.add(k, v)), wF, Core.width(Core.Node{q, ch}), ew), iht)
      # the children: α's, then one node of N with the others
      +ht = Equal.trans(Bool, Core.reads(tk, f, alpha, input, k), Core.reads(tk, f, C.takeN(a, Core.rhsOf(g, q)), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(tk, f, v, input, k), alpha, C.takeN(a, Core.rhsOf(g, q)), Equal.sym(+List<Core.Sym>, C.takeN(a, Core.rhsOf(g, q)), alpha, ea)),
        reads_take(a, mch, Core.rhsOf(g, q), f, input, k, ihc))
      +e = {G.endOf(tk, k) : Nat}
      +hd = Equal.trans(Bool, Core.reads(dr, f, Core.rhsOf(f, nq), input, e), Core.reads(dr, f, C.dropN(a, Core.rhsOf(g, q)), input, e), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(dr, f, v, input, e), Core.rhsOf(f, nq), C.dropN(a, Core.rhsOf(g, q)), rN),
        reads_drop(a, mch, Core.rhsOf(g, q), f, input, k, ihc))
      +wn = {Core.width(Core.Node{nq, dr}) : Nat}
      +hn1 = Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, nq, n), True{}), Core.reads(dr, f, Core.rhsOf(f, nq), input, e)), True{},
        Lemma.and_true_intro(Bool.and(Core.lhsIs(f, nq, n), True{}), Core.reads(dr, f, Core.rhsOf(f, nq), input, e), Lemma.and_true_intro(Core.lhsIs(f, nq, n), True{}, lN, {==}), hd), {==})
      +rk = PI.reads_app(tk, alpha, [Core.Node{nq, dr}], [Core.Nonterminal{n, Core.Anything{}}], f, input, k, ht, hn1)
      +rk2 = Equal.trans(Bool, Core.reads(kids, f, Core.rhsOf(f, size), input, k), Core.reads(kids, f, topRhs(g, p0, a, n), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(kids, f, v, input, k), Core.rhsOf(f, size), topRhs(g, p0, a, n), f_rhs_top(g, x, p0, rest, a, n, dead)), rk)
      Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, size, id), Core.needOk(need, wF)), Core.reads(kids, f, Core.rhsOf(f, size), input, k)), Core.reads(mts, f, items, input, Nat.add(k, wF)),
        Lemma.and_true_intro(Bool.and(Core.lhsIs(f, size, id), Core.needOk(need, wF)), Core.reads(kids, f, Core.rhsOf(f, size), input, k),
          Lemma.and_true_intro(Core.lhsIs(f, size, id), Core.needOk(need, wF), lid, nk2), rk2),
        rt)

# THE MAPPED FOREST READS WHAT THE FOREST READ, in F.
law map_reads_A:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  for +input: +List<Nat>
  for +k: Nat
  for +hs: {C.shares(p0 <> rest, g, x, a, C.takeN(a, Core.rhsOf(g, p0))) == True{} : Bool}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  {Core.reads(mapA(f, p0 <> rest, List.length(&2, Core.Production, g), a), C.abstracted(g, x, p0, rest, a, n, dead), items, input, k) == True{} : Bool}

def map_reads_A(f, items, g, x, p0, rest, a, n, dead, input, k, hs, r):
  match f items:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+z, +zr}:
      Empty.absurd({Core.reads([], C.abstracted(g, x, p0, rest, a, n, dead), z <> zr, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Leaf{b} <> mapA(ts, p0 <> rest, List.length(&2, Core.Production, g), a), C.abstracted(g, x, p0, rest, a, n, dead), [], input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Nonterminal{+y, +need}, +more}:
      Empty.absurd({Core.reads(Core.Leaf{b} <> mapA(ts, p0 <> rest, List.length(&2, Core.Production, g), a), C.abstracted(g, x, p0, rest, a, n, dead), Core.Nonterminal{y, need} <> more, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Terminal{+tt}, +more}:
      +fF = {C.abstracted(g, x, p0, rest, a, n, dead) : +List<Core.Production>}
      +mt = {mapA(ts, p0 <> rest, List.length(&2, Core.Production, g), a) : +List<Core.Tree>}
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(b, tt), m2, r)
      Lemma.and_true_intro(Nat.is_eq(b, tt), Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(mt, fF, more, input, 1n+k)), Lemma.and_true_left(Nat.is_eq(b, tt), m2, r),
        Lemma.and_true_intro(Core.tokIs(Core.tokAt(input, k), b), Core.reads(mt, fF, more, input, 1n+k), Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k), r2),
          map_reads_A(ts, more, g, x, p0, rest, a, n, dead, input, 1n+k, hs, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k), r2))))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      +size = {List.length(&2, Core.Production, g) : Nat}
      Empty.absurd({Core.reads(spliceA(posIn(p0 <> rest, q), q, mapA(ch, p0 <> rest, size, a), size, a) <> mapA(ts, p0 <> rest, size, a), C.abstracted(g, x, p0, rest, a, n, dead), [], input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +more}:
      +size = {List.length(&2, Core.Production, g) : Nat}
      Empty.absurd({Core.reads(spliceA(posIn(p0 <> rest, q), q, mapA(ch, p0 <> rest, size, a), size, a) <> mapA(ts, p0 <> rest, size, a), C.abstracted(g, x, p0, rest, a, n, dead), Core.Terminal{tt} <> more, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +size = {List.length(&2, Core.Production, g) : Nat}
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      node_reads_A(posIn(p0 <> rest, q), g, x, p0, rest, a, n, dead, q, id, need, ch, mapA(ch, p0 <> rest, size, a), mapA(ts, p0 <> rest, size, a), more, input, k, hs, {==},
        Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2), Lemma.and_true_right_side(Core.lhsIs(g, q, id), Core.needOk(need, w), o2),
        map_reads_A(ch, Core.rhsOf(g, q), g, x, p0, rest, a, n, dead, input, k, hs, rc),
        map_reads_A(ts, more, g, x, p0, rest, a, n, dead, input, Nat.add(k, w), hs, rt),
        map_leaves_A(ch, p0 <> rest, size, a))

# ======== OWN STEPS AND STEPS OF A CUT FOREST ========

law own_split:
  for xs: +List<Core.Tree>
  for +ys: +List<Core.Tree>
  for +q: Nat
  for +d: Nat
  for +i: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +h1: {Core.allIn(Core.own(q, xs, d, i, kk), set) == True{} : Bool}
  for +h2: {Core.allIn(Core.own(q, ys, Nat.add(d, List.length(&2, Core.Tree, xs)), i, G.endOf(xs, kk)), set) == True{} : Bool}
  {Core.allIn(Core.own(q, List.append(&2, Core.Tree, xs, ys), d, i, kk), set) == True{} : Bool}

def own_split(xs, ys, q, d, i, kk, set, h1, h2):
  match xs:
    case Nil{}:
      Equal.trans(Bool, Core.allIn(Core.own(q, ys, d, i, kk), set), Core.allIn(Core.own(q, ys, Nat.add(d, 0n), i, kk), set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, ys, v, i, kk), set), d, Nat.add(d, 0n), Equal.sym(Nat, Nat.add(d, 0n), d, Lemma.add_zero_right(d))), h2)
    case Con{Core.Leaf{+b}, +r}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, r, 1n+d, i, Nat.add(kk, w)), set), h1)
      +h1r = Lemma.and_true_right_side(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, r, 1n+d, i, Nat.add(kk, w)), set), h1)
      +e1 = Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, ys, v, i, G.endOf(r, 1n+kk)), set), Nat.add(1n+d, L), Nat.add(d, 1n+L), Equal.sym(Nat, Nat.add(d, 1n+L), 1n+Nat.add(d, L), Lemma.add_succ_right(d, L)))
      +e2 = Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, ys, Nat.add(1n+d, L), i, G.endOf(r, v)), set), Nat.add(kk, w), 1n+kk, Equal.sym(Nat, 1n+kk, Nat.add(kk, w), PI.leaf_width(b, kk)))
      +h2r = Equal.trans(Bool, Core.allIn(Core.own(q, ys, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), set), Core.allIn(Core.own(q, ys, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), set), True{}, e2,
        Equal.trans(Bool, Core.allIn(Core.own(q, ys, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), set), Core.allIn(Core.own(q, ys, Nat.add(d, 1n+L), i, G.endOf(r, 1n+kk)), set), True{}, e1, h2))
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, List.append(&2, Core.Tree, r, ys), 1n+d, i, Nat.add(kk, w)), set), hx,
        own_split(r, ys, q, 1n+d, i, Nat.add(kk, w), set, h1r, h2r))
    case Con{Core.Node{+q2, +c2}, +r}:
      +w = {Core.width(Core.Node{q2, c2}) : Nat}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, r, 1n+d, i, Nat.add(kk, w)), set), h1)
      +h1r = Lemma.and_true_right_side(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, r, 1n+d, i, Nat.add(kk, w)), set), h1)
      +h2r = Equal.trans(Bool, Core.allIn(Core.own(q, ys, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), set), Core.allIn(Core.own(q, ys, Nat.add(d, 1n+L), i, G.endOf(r, Nat.add(kk, w))), set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, ys, v, i, G.endOf(r, Nat.add(kk, w))), set), Nat.add(1n+d, L), Nat.add(d, 1n+L), Equal.sym(Nat, Nat.add(d, 1n+L), 1n+Nat.add(d, L), Lemma.add_succ_right(d, L))), h2)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(q, List.append(&2, Core.Tree, r, ys), 1n+d, i, Nat.add(kk, w)), set), hx,
        own_split(r, ys, q, 1n+d, i, Nat.add(kk, w), set, h1r, h2r))

law steps_join:
  for xs: +List<Core.Tree>
  for +ys: +List<Core.Tree>
  for +k: Nat
  for +set: +List<Core.Bsr>
  for +h1: {Core.allIn(Core.steps(xs, k), set) == True{} : Bool}
  for +h2: {Core.allIn(Core.steps(ys, G.endOf(xs, k)), set) == True{} : Bool}
  {Core.allIn(Core.steps(List.append(&2, Core.Tree, xs, ys), k), set) == True{} : Bool}

def steps_join(xs, ys, k, set, h1, h2):
  match xs:
    case Nil{}:
      h2
    case Con{Core.Leaf{+b}, +r}:
      steps_join(r, ys, 1n+k, set, h1, h2)
    case Con{Core.Node{+q, +ch}, +r}:
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      +o = {Core.own(q, ch, 0n, k, k) : +List<Core.Bsr>}
      +sc = {Core.steps(ch, k) : +List<Core.Bsr>}
      +h1a = PP.in_app_left(o, List.append(&2, Core.Bsr, sc, Core.steps(r, far)), set, h1)
      +h1b = PP.in_app_right(o, List.append(&2, Core.Bsr, sc, Core.steps(r, far)), set, h1)
      G.all_in_app(o, List.append(&2, Core.Bsr, sc, Core.steps(List.append(&2, Core.Tree, r, ys), far)), set, h1a,
        G.all_in_app(sc, Core.steps(List.append(&2, Core.Tree, r, ys), far), set, PP.in_app_left(sc, Core.steps(r, far), set, h1b),
          steps_join(r, ys, far, set, PP.in_app_right(sc, Core.steps(r, far), set, h1b), h2)))

# ======== THE JOIN: A STEP THAT ENDS WHERE N STARTS ========

# Is there a step of (p0, d0) from yi to yj (any pivot)?
def hasStep(set: +List<Core.Bsr>, +p0: Nat, +d0: Nat, +yi: Nat, +yj: Nat) -> Bool:
  match set:
    case Nil{}:
      False{}
    case Con{Core.Bsr{+zp, +zd, +zi, +zk, +zj}, rest}:
      Bool.or(Bool.and(Nat.is_eq(p0, zp), Bool.and(Nat.is_eq(d0, zd), Bool.and(Nat.is_eq(yi, zi), Nat.is_eq(yj, zj)))), hasStep(rest, p0, d0, yi, yj))

def eq_flip(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, a), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, a), b, a, Equal.sym(Nat, a, b, Lemma.nat_eq_sound(a, b, h))), Lemma.nat_eq_refl(a))

def has_pick(+p: Nat, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +zp: Nat, +zd: Nat, +zi: Nat, +zk: Nat, +zj: Nat, +rest: +List<Core.Bsr>,
  c: Either<{Core.bsrEq(Core.Bsr{p, d, i, k, j}, Core.Bsr{zp, zd, zi, zk, zj}) == True{} : Bool}, {Core.member(Core.Bsr{p, d, i, k, j}, rest) == True{} : Bool}>,
  later: {Core.member(Core.Bsr{p, d, i, k, j}, rest) == True{} : Bool} -> {hasStep(rest, p, d, i, j) == True{} : Bool})
  -> {hasStep(Core.Bsr{zp, zd, zi, zk, zj} <> rest, p, d, i, j) == True{} : Bool}:
  match c:
    case Inl{+e}:
      +here = {Bool.and(Nat.is_eq(p, zp), Bool.and(Nat.is_eq(d, zd), Bool.and(Nat.is_eq(i, zi), Nat.is_eq(j, zj)))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(d, zd), Bool.and(Nat.is_eq(i, zi), Bool.and(Nat.is_eq(k, zk), Nat.is_eq(j, zj)))) : Bool}
      +b3 = {Bool.and(Nat.is_eq(i, zi), Bool.and(Nat.is_eq(k, zk), Nat.is_eq(j, zj))) : Bool}
      +b4 = {Bool.and(Nat.is_eq(k, zk), Nat.is_eq(j, zj)) : Bool}
      +c1 = Lemma.and_true_left(Nat.is_eq(p, zp), b2, e)
      +e2 = Lemma.and_true_right_side(Nat.is_eq(p, zp), b2, e)
      +c2 = Lemma.and_true_left(Nat.is_eq(d, zd), b3, e2)
      +e3 = Lemma.and_true_right_side(Nat.is_eq(d, zd), b3, e2)
      +c3 = Lemma.and_true_left(Nat.is_eq(i, zi), b4, e3)
      +c5 = Lemma.and_true_right_side(Nat.is_eq(k, zk), Nat.is_eq(j, zj), Lemma.and_true_right_side(Nat.is_eq(i, zi), b4, e3))
      Lemma.or_true_left_intro(here, hasStep(rest, p, d, i, j),
        Lemma.and_true_intro(Nat.is_eq(p, zp), Bool.and(Nat.is_eq(d, zd), Bool.and(Nat.is_eq(i, zi), Nat.is_eq(j, zj))), c1,
          Lemma.and_true_intro(Nat.is_eq(d, zd), Bool.and(Nat.is_eq(i, zi), Nat.is_eq(j, zj)), c2,
            Lemma.and_true_intro(Nat.is_eq(i, zi), Nat.is_eq(j, zj), c3, c5))))
    case Inr{+e}:
      +here = {Bool.and(Nat.is_eq(p, zp), Bool.and(Nat.is_eq(d, zd), Bool.and(Nat.is_eq(i, zi), Nat.is_eq(j, zj)))) : Bool}
      Lemma.or_true_right_intro(here, hasStep(rest, p, d, i, j), later(e))

law has_of_member:
  for set: +List<Core.Bsr>
  for +p: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +h: {Core.member(Core.Bsr{p, d, i, k, j}, set) == True{} : Bool}
  {hasStep(set, p, d, i, j) == True{} : Bool}

def has_of_member(set, p, d, i, k, j, h):
  match set:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Core.Bsr{+zp, +zd, +zi, +zk, +zj}, +rest}:
      has_pick(p, d, i, k, j, zp, zd, zi, zk, zj, rest,
        Lemma.or_true_cases(Core.bsrEq(Core.Bsr{p, d, i, k, j}, Core.Bsr{zp, zd, zi, zk, zj}), Core.member(Core.Bsr{p, d, i, k, j}, rest), h),
        later => has_of_member(rest, p, d, i, k, j, later))

def join_pick(+zp: Nat, +zd: Nat, +zi: Nat, +zk: Nat, +zj: Nat, +rest: +List<Core.Bsr>, +p0: Nat, +d0: Nat, +yi: Nat, +i: Nat, +q: Nat, +e: Nat, +k: Nat, +j: Nat,
  c: Either<{Bool.and(Nat.is_eq(p0, zp), Bool.and(Nat.is_eq(d0, zd), Bool.and(Nat.is_eq(yi, zi), Nat.is_eq(i, zj)))) == True{} : Bool}, {hasStep(rest, p0, d0, yi, i) == True{} : Bool}>,
  later: {hasStep(rest, p0, d0, yi, i) == True{} : Bool} -> {Core.member(Core.Bsr{q, e, yi, k, j}, C.joins(rest, p0, d0, i, q, e, k, j)) == True{} : Bool})
  -> {Core.member(Core.Bsr{q, e, yi, k, j}, C.joins(Core.Bsr{zp, zd, zi, zk, zj} <> rest, p0, d0, i, q, e, k, j)) == True{} : Bool}:
  match c:
    case Inl{+h}:
      +xx = {Core.Bsr{q, e, yi, k, j} : Core.Bsr}
      +rr = {C.joins(rest, p0, d0, i, q, e, k, j) : +List<Core.Bsr>}
      +cnd = {Bool.and(Nat.is_eq(zp, p0), Bool.and(Nat.is_eq(zd, d0), Nat.is_eq(zj, i))) : Bool}
      +b2 = {Bool.and(Nat.is_eq(d0, zd), Bool.and(Nat.is_eq(yi, zi), Nat.is_eq(i, zj))) : Bool}
      +b3 = {Bool.and(Nat.is_eq(yi, zi), Nat.is_eq(i, zj)) : Bool}
      +c1 = Lemma.and_true_left(Nat.is_eq(p0, zp), b2, h)
      +h2 = Lemma.and_true_right_side(Nat.is_eq(p0, zp), b2, h)
      +c2 = Lemma.and_true_left(Nat.is_eq(d0, zd), b3, h2)
      +h3 = Lemma.and_true_right_side(Nat.is_eq(d0, zd), b3, h2)
      +c3 = Lemma.and_true_left(Nat.is_eq(yi, zi), Nat.is_eq(i, zj), h3)
      +c4 = Lemma.and_true_right_side(Nat.is_eq(yi, zi), Nat.is_eq(i, zj), h3)
      +ct = Lemma.and_true_intro(Nat.is_eq(zp, p0), Bool.and(Nat.is_eq(zd, d0), Nat.is_eq(zj, i)), eq_flip(p0, zp, c1),
        Lemma.and_true_intro(Nat.is_eq(zd, d0), Nat.is_eq(zj, i), eq_flip(d0, zd, c2), eq_flip(i, zj, c4)))
      +s1 = Equal.cong(Bool, Bool, v => Core.member(xx, List.append(&2, Core.Bsr, C.joinOne(v, q, e, zi, k, j), rr)), cnd, True{}, ct)
      +s2 = Equal.cong(Nat, Bool, v => Core.member(xx, Core.Bsr{q, e, v, k, j} <> rr), zi, yi, Equal.sym(Nat, yi, zi, Lemma.nat_eq_sound(yi, zi, c3)))
      Equal.trans(Bool, Core.member(xx, List.append(&2, Core.Bsr, C.joinOne(cnd, q, e, zi, k, j), rr)), Core.member(xx, Core.Bsr{q, e, zi, k, j} <> rr), True{}, s1,
        Equal.trans(Bool, Core.member(xx, Core.Bsr{q, e, zi, k, j} <> rr), Core.member(xx, xx <> rr), True{}, s2,
          Lemma.or_true_left_intro(Core.bsrEq(xx, xx), Core.member(xx, rr), PD.bsr_eq_refl(xx))))
    case Inr{+h}:
      +xx = {Core.Bsr{q, e, yi, k, j} : Core.Bsr}
      +rr = {C.joins(rest, p0, d0, i, q, e, k, j) : +List<Core.Bsr>}
      +cnd = {Bool.and(Nat.is_eq(zp, p0), Bool.and(Nat.is_eq(zd, d0), Nat.is_eq(zj, i))) : Bool}
      PC.member_app_right(C.joinOne(cnd, q, e, zi, k, j), rr, xx, later(h))

# A joined step finds the step it joins: what it stands for starts where that step starts.
law join_found:
  for set: +List<Core.Bsr>
  for +p0: Nat
  for +d0: Nat
  for +yi: Nat
  for +i: Nat
  for +q: Nat
  for +e: Nat
  for +k: Nat
  for +j: Nat
  for +h: {hasStep(set, p0, d0, yi, i) == True{} : Bool}
  {Core.member(Core.Bsr{q, e, yi, k, j}, C.joins(set, p0, d0, i, q, e, k, j)) == True{} : Bool}

def join_found(set, p0, d0, yi, i, q, e, k, j, h):
  match set:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Core.Bsr{+zp, +zd, +zi, +zk, +zj}, +rest}:
      join_pick(zp, zd, zi, zk, zj, rest, p0, d0, yi, i, q, e, k, j,
        Lemma.or_true_cases(Bool.and(Nat.is_eq(p0, zp), Bool.and(Nat.is_eq(d0, zd), Bool.and(Nat.is_eq(yi, zi), Nat.is_eq(i, zj)))), hasStep(rest, p0, d0, yi, i), h),
        later => join_found(rest, p0, d0, yi, i, q, e, k, j, later))

# ======== WALKS ALONG THE CHILDREN ========

def map_cons(x: Core.Tree, +xs: +List<Core.Tree>, +ps: +List<Nat>, +size: Nat, +a: Nat) -> {PI.is_cons(mapA(x <> xs, ps, size, a)) == True{} : Bool}:
  match x:
    case Core.Leaf{+b}:
      {==}
    case Core.Node{+q, +ch}:
      {==}

# The step of the last item of xs, among a node's own steps.
law last_has:
  for xs: +List<Core.Tree>
  for +more: +List<Core.Tree>
  for +nF: Nat
  for +d: Nat
  for +i: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +ne: {PI.is_cons(xs) == True{} : Bool}
  for +h: {Core.allIn(Core.own(nF, List.append(&2, Core.Tree, xs, more), d, i, kk), set) == True{} : Bool}
  {hasStep(set, nF, Nat.add(d, List.length(&2, Core.Tree, xs)), i, G.endOf(xs, kk)) == True{} : Bool}

def last_has(xs, more, nF, d, i, kk, set, ne, h):
  match xs:
    case Nil{}:
      Empty.absurd({hasStep(set, nF, Nat.add(d, 0n), i, kk) == True{} : Bool}, Lemma.false_is_not_true(ne))
    case Con{Core.Leaf{+b}, Nil{}}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(nF, more, 1n+d, i, Nat.add(kk, w)), set), h)
      +hs = has_of_member(set, nF, 1n+d, i, kk, Nat.add(kk, w), hx)
      +e1 = Equal.cong(Nat, Bool, v => hasStep(set, nF, v, i, 1n+kk), Nat.add(d, 1n), 1n+d, Lemma.add_one_right(d))
      +e2 = Equal.cong(Nat, Bool, v => hasStep(set, nF, 1n+d, i, v), 1n+kk, Nat.add(kk, w), PI.leaf_width(b, kk))
      Equal.trans(Bool, hasStep(set, nF, Nat.add(d, 1n), i, 1n+kk), hasStep(set, nF, 1n+d, i, 1n+kk), True{}, e1,
        Equal.trans(Bool, hasStep(set, nF, 1n+d, i, 1n+kk), hasStep(set, nF, 1n+d, i, Nat.add(kk, w)), True{}, e2, hs))
    case Con{Core.Node{+q2, +c2}, Nil{}}:
      +w = {Core.width(Core.Node{q2, c2}) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(nF, more, 1n+d, i, Nat.add(kk, w)), set), h)
      +hs = has_of_member(set, nF, 1n+d, i, kk, Nat.add(kk, w), hx)
      Equal.trans(Bool, hasStep(set, nF, Nat.add(d, 1n), i, Nat.add(kk, w)), hasStep(set, nF, 1n+d, i, Nat.add(kk, w)), True{},
        Equal.cong(Nat, Bool, v => hasStep(set, nF, v, i, Nat.add(kk, w)), Nat.add(d, 1n), 1n+d, Lemma.add_one_right(d)), hs)
    case Con{Core.Leaf{+b}, Con{+t2, +r2}}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +r = {t2 <> r2 : +List<Core.Tree>}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +h2 = Lemma.and_true_right_side(Core.member(Core.Bsr{nF, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(nF, List.append(&2, Core.Tree, r, more), 1n+d, i, Nat.add(kk, w)), set), h)
      +ih = last_has(r, more, nF, 1n+d, i, Nat.add(kk, w), set, {==}, h2)
      +e1 = Equal.cong(Nat, Bool, v => hasStep(set, nF, v, i, G.endOf(r, 1n+kk)), Nat.add(d, 1n+L), Nat.add(1n+d, L), Lemma.add_succ_right(d, L))
      +e2 = Equal.cong(Nat, Bool, v => hasStep(set, nF, Nat.add(1n+d, L), i, G.endOf(r, v)), 1n+kk, Nat.add(kk, w), PI.leaf_width(b, kk))
      Equal.trans(Bool, hasStep(set, nF, Nat.add(d, 1n+L), i, G.endOf(r, 1n+kk)), hasStep(set, nF, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), True{}, e1,
        Equal.trans(Bool, hasStep(set, nF, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), hasStep(set, nF, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), True{}, e2, ih))
    case Con{Core.Node{+q2, +c2}, Con{+t2, +r2}}:
      +w = {Core.width(Core.Node{q2, c2}) : Nat}
      +r = {t2 <> r2 : +List<Core.Tree>}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +h2 = Lemma.and_true_right_side(Core.member(Core.Bsr{nF, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(nF, List.append(&2, Core.Tree, r, more), 1n+d, i, Nat.add(kk, w)), set), h)
      +ih = last_has(r, more, nF, 1n+d, i, Nat.add(kk, w), set, {==}, h2)
      Equal.trans(Bool, hasStep(set, nF, Nat.add(d, 1n+L), i, G.endOf(r, Nat.add(kk, w))), hasStep(set, nF, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), True{},
        Equal.cong(Nat, Bool, v => hasStep(set, nF, v, i, G.endOf(r, Nat.add(kk, w))), Nat.add(d, 1n+L), Nat.add(1n+d, L), Lemma.add_succ_right(d, L)), ih)

# Along α: F's steps of X = α N stand for the same steps of q.
law walk_same_A:
  for xs: +List<Core.Tree>
  for x: Core.Tree
  for +more: +List<Core.Tree>
  for +q: Nat
  for +nF: Nat
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  for +rules: +List<C.Rule>
  for +from: Nat
  for +to: Nat
  for +k: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +hn: {C.below(nF, size) == False{} : Bool}
  for +hs: {Core.allIn(Core.own(nF, List.append(&2, Core.Tree, mapA(x <> xs, ps, size, a), more), from, k, kk), set) == True{} : Bool}
  for +hsame: {PI.rulesWithin(C.shifted(List.length(&2, Core.Tree, x <> xs), nF, from, q, to, C.Same{}), rules) == True{} : Bool}
  {Core.allIn(Core.own(q, x <> xs, to, k, kk), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def walk_same_A(xs, x, more, q, nF, ps, size, a, rules, from, to, k, kk, set, hn, hs, hsame):
  match xs x:
    case Nil{} Core.Leaf{+b}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(nF, more, 1n+from, k, Nat.add(kk, w)), set), hs)
      +hr = Lemma.and_true_left(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), True{}, hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+to, k, kk, Nat.add(kk, w)}, C.lift(C.StepMap{size, rules}, set)), True{},
        PI.same_in_lift(size, rules, nF, 1n+from, k, kk, w, w, set, q, 1n+to, hx, hr, hn, {==}), {==})
    case Nil{} Core.Node{+q2, +c2}:
      +h = {spliceA(posIn(ps, q2), q2, mapA(c2, ps, size, a), size, a) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, wF)}, set), Core.allIn(Core.own(nF, more, 1n+from, k, Nat.add(kk, wF)), set), hs)
      +hr = Lemma.and_true_left(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), True{}, hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+to, k, kk, Nat.add(kk, wG)}, C.lift(C.StepMap{size, rules}, set)), True{},
        PI.same_in_lift(size, rules, nF, 1n+from, k, kk, wF, wG, set, q, 1n+to, hx, hr, hn, head_width_A(q2, c2, ps, size, a)), {==})
    case Con{+x2, +xs2} Core.Leaf{+b}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +o2 = {Core.own(nF, List.append(&2, Core.Tree, mapA(x2 <> xs2, ps, size, a), more), 1n+from, k, Nat.add(kk, w)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, w)}, set), Core.allIn(o2, set), hs)
      +hs2 = Lemma.and_true_right_side(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, w)}, set), Core.allIn(o2, set), hs)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, x2 <> xs2), nF, 1n+from, q, 1n+to, C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), PI.rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), PI.rulesWithin(sh2, rules), hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+to, k, kk, Nat.add(kk, w)}, C.lift(C.StepMap{size, rules}, set)), Core.allIn(Core.own(q, x2 <> xs2, 1n+to, k, Nat.add(kk, w)), C.lift(C.StepMap{size, rules}, set)),
        PI.same_in_lift(size, rules, nF, 1n+from, k, kk, w, w, set, q, 1n+to, hx, hr, hn, {==}),
        walk_same_A(xs2, x2, more, q, nF, ps, size, a, rules, 1n+from, 1n+to, k, Nat.add(kk, w), set, hn, hs2, hsame2))
    case Con{+x2, +xs2} Core.Node{+q2, +c2}:
      +h = {spliceA(posIn(ps, q2), q2, mapA(c2, ps, size, a), size, a) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width_A(q2, c2, ps, size, a)
      +o2 = {Core.own(nF, List.append(&2, Core.Tree, mapA(x2 <> xs2, ps, size, a), more), 1n+from, k, Nat.add(kk, wF)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, wF)}, set), Core.allIn(o2, set), hs)
      +hsF = Lemma.and_true_right_side(Core.member(Core.Bsr{nF, 1n+from, k, kk, Nat.add(kk, wF)}, set), Core.allIn(o2, set), hs)
      +hs2 = Equal.trans(Bool, Core.allIn(Core.own(nF, List.append(&2, Core.Tree, mapA(x2 <> xs2, ps, size, a), more), 1n+from, k, Nat.add(kk, wG)), set), Core.allIn(o2, set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(nF, List.append(&2, Core.Tree, mapA(x2 <> xs2, ps, size, a), more), 1n+from, k, Nat.add(kk, v)), set), wG, wF, Equal.sym(Nat, wF, wG, ew)), hsF)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, x2 <> xs2), nF, 1n+from, q, 1n+to, C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), PI.rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(PI.ruleIn(C.Rule{nF, 1n+from, q, 1n+to, C.Same{}}, rules), PI.rulesWithin(sh2, rules), hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+to, k, kk, Nat.add(kk, wG)}, C.lift(C.StepMap{size, rules}, set)), Core.allIn(Core.own(q, x2 <> xs2, 1n+to, k, Nat.add(kk, wG)), C.lift(C.StepMap{size, rules}, set)),
        PI.same_in_lift(size, rules, nF, 1n+from, k, kk, wF, wG, set, q, 1n+to, hx, hr, hn, ew),
        walk_same_A(xs2, x2, more, q, nF, ps, size, a, rules, 1n+from, 1n+to, k, Nat.add(kk, wG), set, hn, hs2, hsame2))

# Along γ: F's steps of N stand for q's steps after α, started where X = α N's node starts.
law walk_join_A:
  for xs: +List<Core.Tree>
  for +q: Nat
  for +nN: Nat
  for +ps: +List<Nat>
  for +size: Nat
  for +a: Nat
  for +rules: +List<C.Rule>
  for +from: Nat
  for +t0: Nat
  for +i0: Nat
  for +kk: Nat
  for +k: Nat
  for +set: +List<Core.Bsr>
  for +hn: {C.below(nN, size) == False{} : Bool}
  for +hj: {hasStep(set, size, a, k, i0) == True{} : Bool}
  for +hs: {Core.allIn(Core.own(nN, mapA(xs, ps, size, a), from, i0, kk), set) == True{} : Bool}
  for +hjoin: {PI.rulesWithin(C.shifted(List.length(&2, Core.Tree, xs), nN, from, q, 1n+t0, C.Joined{size, a}), rules) == True{} : Bool}
  {Core.allIn(Core.own(q, xs, 1n+t0, k, kk), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def walk_join_A(xs, q, nN, ps, size, a, rules, from, t0, i0, kk, k, set, hn, hj, hs, hjoin):
  match xs:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+b}, +r}:
      +w = {Core.width(Core.Leaf{b}) : Nat}
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +o2 = {Core.own(nN, mapA(r, ps, size, a), 1n+from, i0, Nat.add(kk, w)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nN, 1n+from, i0, kk, Nat.add(kk, w)}, set), Core.allIn(o2, set), hs)
      +hs2 = Lemma.and_true_right_side(Core.member(Core.Bsr{nN, 1n+from, i0, kk, Nat.add(kk, w)}, set), Core.allIn(o2, set), hs)
      +rl = {C.Rule{nN, 1n+from, q, 1n+(1n+t0), C.Joined{size, a}} : C.Rule}
      +sh2 = {C.shifted(List.length(&2, Core.Tree, r), nN, 1n+from, q, 1n+(1n+t0), C.Joined{size, a}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(PI.ruleIn(rl, rules), PI.rulesWithin(sh2, rules), hjoin)
      +hjoin2 = Lemma.and_true_right_side(PI.ruleIn(rl, rules), PI.rulesWithin(sh2, rules), hjoin)
      +js = {C.joins(set, size, a, i0, q, 1n+(1n+t0), kk, Nat.add(kk, w)) : +List<Core.Bsr>}
      +f = PI.fired_in_lift(size, rules, nN, 1n+from, i0, kk, Nat.add(kk, w), set, q, 1n+(1n+t0), C.Joined{size, a}, hx, hr, hn)
      +m1 = G.all_in_member(js, lift, Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, w)}, f, join_found(set, size, a, k, i0, q, 1n+(1n+t0), kk, Nat.add(kk, w), hj))
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, w)}, lift), Core.allIn(Core.own(q, r, 1n+(1n+t0), k, Nat.add(kk, w)), lift), m1,
        walk_join_A(r, q, nN, ps, size, a, rules, 1n+from, 1n+t0, i0, Nat.add(kk, w), k, set, hn, hj, hs2, hjoin2))
    case Con{Core.Node{+q2, +c2}, +r}:
      +h = {spliceA(posIn(ps, q2), q2, mapA(c2, ps, size, a), size, a) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width_A(q2, c2, ps, size, a)
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +o2 = {Core.own(nN, mapA(r, ps, size, a), 1n+from, i0, Nat.add(kk, wF)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nN, 1n+from, i0, kk, Nat.add(kk, wF)}, set), Core.allIn(o2, set), hs)
      +hsF = Lemma.and_true_right_side(Core.member(Core.Bsr{nN, 1n+from, i0, kk, Nat.add(kk, wF)}, set), Core.allIn(o2, set), hs)
      +hs2 = Equal.trans(Bool, Core.allIn(Core.own(nN, mapA(r, ps, size, a), 1n+from, i0, Nat.add(kk, wG)), set), Core.allIn(o2, set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(nN, mapA(r, ps, size, a), 1n+from, i0, Nat.add(kk, v)), set), wG, wF, Equal.sym(Nat, wF, wG, ew)), hsF)
      +rl = {C.Rule{nN, 1n+from, q, 1n+(1n+t0), C.Joined{size, a}} : C.Rule}
      +sh2 = {C.shifted(List.length(&2, Core.Tree, r), nN, 1n+from, q, 1n+(1n+t0), C.Joined{size, a}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(PI.ruleIn(rl, rules), PI.rulesWithin(sh2, rules), hjoin)
      +hjoin2 = Lemma.and_true_right_side(PI.ruleIn(rl, rules), PI.rulesWithin(sh2, rules), hjoin)
      +js = {C.joins(set, size, a, i0, q, 1n+(1n+t0), kk, Nat.add(kk, wF)) : +List<Core.Bsr>}
      +f = PI.fired_in_lift(size, rules, nN, 1n+from, i0, kk, Nat.add(kk, wF), set, q, 1n+(1n+t0), C.Joined{size, a}, hx, hr, hn)
      +m1 = G.all_in_member(js, lift, Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, wF)}, f, join_found(set, size, a, k, i0, q, 1n+(1n+t0), kk, Nat.add(kk, wF), hj))
      +m2 = Equal.trans(Bool, Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, wG)}, lift), Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, wF)}, lift), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, v)}, lift), wG, wF, Equal.sym(Nat, wF, wG, ew)), m1)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, wG)}, lift), Core.allIn(Core.own(q, r, 1n+(1n+t0), k, Nat.add(kk, wG)), lift), m2,
        walk_join_A(r, q, nN, ps, size, a, rules, 1n+from, 1n+t0, i0, Nat.add(kk, wG), k, set, hn, hj, hs2, hjoin2))

# ======== EVERY STEP OF THE G TREE, CARRIED BACK ========

def below_self(+size: Nat) -> {C.below(size, size) == False{} : Bool}:
  Equal.trans(Bool, C.below(size, size), C.below(Nat.add(size, 0n), size), False{},
    Equal.cong(Nat, Bool, v => C.below(v, size), size, Nat.add(size, 0n), Equal.sym(Nat, Nat.add(size, 0n), size, Lemma.add_zero_right(size))), PI.below_new(size, 0n))

# A spliced node: X = α N's own steps give q's over α (Same), N's give q's over γ (Joined);
# α's children and N's are F's children.
def spliced_A(+q: Nat, +c1: Core.Tree, +cr: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +p0: Nat, +rest: +List<Nat>, +a0: Nat, +size: Nat, +k: Nat, +t: Nat,
  +hlenA: {List.length(&2, Core.Tree, takeT(1n+a0, c1 <> cr)) == 1n+a0 : Nat},
  +hlenG: {List.length(&2, Core.Tree, dropT(1n+a0, c1 <> cr)) == List.length(&2, Core.Sym, C.dropN(1n+a0, Core.rhsOf(g, q))) : Nat},
  +hrules: {PI.rulesWithin(rulesFor(g, q, 1n+a0, size, Nat.add(size, 1n+t)), C.absRules(p0 <> rest, g, 1n+a0, size, 0n)) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(c1 <> cr, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(c1 <> cr, p0 <> rest, size, 1n+a0), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, c1 <> cr}))), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(ts, p0 <> rest, size, 1n+a0), Nat.add(k, Core.width(Core.Node{q, c1 <> cr}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, c1 <> cr} <> ts, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)},
       Core.steps(spliceA(Some{t}, q, mapA(c1 <> cr, p0 <> rest, size, 1n+a0), size, 1n+a0) <> mapA(ts, p0 <> rest, size, 1n+a0), k))) == True{} : Bool}:
  +ps = {p0 <> rest : +List<Nat>}
  +a = {1n+a0 : Nat}
  +rules = {C.absRules(ps, g, a, size, 0n) : +List<C.Rule>}
  +m = {C.StepMap{size, rules} : C.StepMap}
  +ch = {c1 <> cr : +List<Core.Tree>}
  +mch = {mapA(ch, ps, size, a) : +List<Core.Tree>}
  +mts = {mapA(ts, ps, size, a) : +List<Core.Tree>}
  +nq = {Nat.add(size, 1n+t) : Nat}
  +tk = {takeT(a, mch) : +List<Core.Tree>}
  +dr = {dropT(a, mch) : +List<Core.Tree>}
  +nn = {Core.Node{nq, dr} : Core.Tree}
  +kids = {List.append(&2, Core.Tree, tk, [nn]) : +List<Core.Tree>}
  +ca = {takeT(a, ch) : +List<Core.Tree>}
  +cg = {dropT(a, ch) : +List<Core.Tree>}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +wF = {Core.width(Core.Node{size, kids}) : Nat}
  +oF = {Core.own(size, kids, 0n, k, k) : +List<Core.Bsr>}
  +sF = {Core.steps(kids, k) : +List<Core.Bsr>}
  +tF = {Core.steps(mts, Nat.add(k, wF)) : +List<Core.Bsr>}
  +sf = {List.append(&2, Core.Bsr, oF, List.append(&2, Core.Bsr, sF, tF)) : +List<Core.Bsr>}
  +ls = {C.lift(m, sf) : +List<Core.Bsr>}
  +hown = PC.all_in_weaken_left(oF, oF, List.append(&2, Core.Bsr, sF, tF), PL.all_in_refl(oF))
  +hkids = PC.all_in_weaken_right(sF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_left(sF, sF, tF, PL.all_in_refl(sF)))
  +htF = PC.all_in_weaken_right(tF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_right(tF, sF, tF, PL.all_in_refl(tF)))
  # the rules: Same over α, Joined over γ
  +rS = {C.shifted(a, size, 0n, q, 0n, C.Same{}) : +List<C.Rule>}
  +rJ = {C.shifted(List.length(&2, Core.Sym, C.dropN(a, Core.rhsOf(g, q))), nq, 0n, q, a, C.Joined{size, a}) : +List<C.Rule>}
  +hS = PI.within_split_left(rS, rJ, rules, hrules)
  +hJ = PI.within_split_right(rS, rJ, rules, hrules)
  # q's own steps over α
  +etk = take_map(a, ch, ps, size, a)
  +hown2 = Equal.trans(Bool, Core.allIn(Core.own(size, List.append(&2, Core.Tree, mapA(ca, ps, size, a), [nn]), 0n, k, k), sf), Core.allIn(oF, sf), True{},
    Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.own(size, List.append(&2, Core.Tree, v, [nn]), 0n, k, k), sf), mapA(ca, ps, size, a), tk, Equal.sym(+List<Core.Tree>, tk, mapA(ca, ps, size, a), etk)), hown)
  +hS2 = Equal.trans(Bool, PI.rulesWithin(C.shifted(List.length(&2, Core.Tree, ca), size, 0n, q, 0n, C.Same{}), rules), PI.rulesWithin(rS, rules), True{},
    Equal.cong(Nat, Bool, v => PI.rulesWithin(C.shifted(v, size, 0n, q, 0n, C.Same{}), rules), List.length(&2, Core.Tree, ca), a, hlenA), hS)
  +hA1 = walk_same_A(takeT(a0, cr), c1, [nn], q, size, ps, size, a, rules, 0n, 0n, k, k, sf, below_self(size), hown2, hS2)
  # q's own steps over γ, from N's, joined to the step of α's last item
  +e = {G.endOf(tk, k) : Nat}
  +s1 = PI.steps_app_right(tk, [nn], k, sf, hkids)
  +oN = {Core.own(nq, dr, 0n, e, e) : +List<Core.Bsr>}
  +hN = PP.in_app_left(oN, List.append(&2, Core.Bsr, Core.steps(dr, e), []), sf, s1)
  +edr = drop_map(a, ch, ps, size, a)
  +hN2 = Equal.trans(Bool, Core.allIn(Core.own(nq, mapA(cg, ps, size, a), 0n, e, e), sf), Core.allIn(oN, sf), True{},
    Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.own(nq, v, 0n, e, e), sf), mapA(cg, ps, size, a), dr, Equal.sym(+List<Core.Tree>, dr, mapA(cg, ps, size, a), edr)), hN)
  +ne = Equal.trans(Bool, PI.is_cons(tk), PI.is_cons(mapA(ca, ps, size, a)), True{}, Equal.cong(+List<Core.Tree>, Bool, v => PI.is_cons(v), tk, mapA(ca, ps, size, a), etk), map_cons(c1, takeT(a0, cr), ps, size, a))
  +lt = Equal.trans(Nat, List.length(&2, Core.Tree, tk), List.length(&2, Core.Tree, mapA(ca, ps, size, a)), a, Equal.cong(+List<Core.Tree>, Nat, v => List.length(&2, Core.Tree, v), tk, mapA(ca, ps, size, a), etk),
    Equal.trans(Nat, List.length(&2, Core.Tree, mapA(ca, ps, size, a)), List.length(&2, Core.Tree, ca), a, map_length_A(ca, ps, size, a), hlenA))
  +hj = Equal.trans(Bool, hasStep(sf, size, a, k, e), hasStep(sf, size, List.length(&2, Core.Tree, tk), k, e), True{},
    Equal.cong(Nat, Bool, v => hasStep(sf, size, v, k, e), a, List.length(&2, Core.Tree, tk), Equal.sym(Nat, List.length(&2, Core.Tree, tk), a, lt)), last_has(tk, [nn], size, 0n, k, k, sf, ne, hown))
  +hJ2 = Equal.trans(Bool, PI.rulesWithin(C.shifted(List.length(&2, Core.Tree, cg), nq, 0n, q, a, C.Joined{size, a}), rules), PI.rulesWithin(rJ, rules), True{},
    Equal.cong(Nat, Bool, v => PI.rulesWithin(C.shifted(v, nq, 0n, q, a, C.Joined{size, a}), rules), List.length(&2, Core.Tree, cg), List.length(&2, Core.Sym, C.dropN(a, Core.rhsOf(g, q))), hlenG), hJ)
  +hA2r = walk_join_A(cg, q, nq, ps, size, a, rules, 0n, a0, e, e, k, sf, PI.below_new(size, 1n+t), hj, hN2, hJ2)
  +eE = Equal.trans(Nat, G.endOf(ca, k), G.endOf(mapA(ca, ps, size, a), k), e, Equal.sym(Nat, G.endOf(mapA(ca, ps, size, a), k), G.endOf(ca, k), end_map_A(ca, ps, size, a, k)),
    Equal.cong(+List<Core.Tree>, Nat, v => G.endOf(v, k), mapA(ca, ps, size, a), tk, Equal.sym(+List<Core.Tree>, tk, mapA(ca, ps, size, a), etk)))
  +hA2 = Equal.trans(Bool, Core.allIn(Core.own(q, cg, List.length(&2, Core.Tree, ca), k, G.endOf(ca, k)), ls), Core.allIn(Core.own(q, cg, a, k, G.endOf(ca, k)), ls), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, cg, v, k, G.endOf(ca, k)), ls), List.length(&2, Core.Tree, ca), a, hlenA),
    Equal.trans(Bool, Core.allIn(Core.own(q, cg, a, k, G.endOf(ca, k)), ls), Core.allIn(Core.own(q, cg, a, k, e), ls), True{},
      Equal.cong(Nat, Bool, v => Core.allIn(Core.own(q, cg, a, k, v), ls), G.endOf(ca, k), e, eE), hA2r))
  +hA0 = own_split(ca, cg, q, 0n, k, k, ls, hA1, hA2)
  +hA = Equal.trans(Bool, Core.allIn(Core.own(q, ch, 0n, k, k), ls), Core.allIn(Core.own(q, List.append(&2, Core.Tree, ca, cg), 0n, k, k), ls), True{},
    Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.own(q, v, 0n, k, k), ls), ch, List.append(&2, Core.Tree, ca, cg), Equal.sym(+List<Core.Tree>, List.append(&2, Core.Tree, ca, cg), ch, take_drop_T(a, ch))), hA0)
  # q's children
  +h1 = PI.steps_app_left(tk, [nn], k, sf, hkids)
  +h2 = PP.in_app_left(Core.steps(dr, e), [], sf, PP.in_app_right(oN, List.append(&2, Core.Bsr, Core.steps(dr, e), []), sf, s1))
  +sj = Equal.trans(Bool, Core.allIn(Core.steps(mch, k), sf), Core.allIn(Core.steps(List.append(&2, Core.Tree, tk, dr), k), sf), True{},
    Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.steps(v, k), sf), mch, List.append(&2, Core.Tree, tk, dr), Equal.sym(+List<Core.Tree>, List.append(&2, Core.Tree, tk, dr), mch, take_drop_T(a, mch))),
    steps_join(tk, dr, k, sf, h1, h2))
  +hB = PC.all_in_trans(Core.steps(ch, k), C.lift(m, Core.steps(mch, k)), ls, ihc, PC.lift_mono(m, Core.steps(mch, k), sf, sj))
  # what follows the node
  +ew = splice_width_A(Some{t}, q, mch, ch, size, a, map_leaves_A(ch, ps, size, a))
  +htF2 = Equal.trans(Bool, Core.allIn(Core.steps(mts, Nat.add(k, wG)), sf), Core.allIn(tF, sf), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mts, Nat.add(k, v)), sf), wG, wF, Equal.sym(Nat, wF, wG, ew)), htF)
  +hE = PC.all_in_trans(Core.steps(ts, Nat.add(k, wG)), C.lift(m, Core.steps(mts, Nat.add(k, wG))), ls, iht, PC.lift_mono(m, Core.steps(mts, Nat.add(k, wG)), sf, htF2))
  G.all_in_app(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG))), ls, hA,
    G.all_in_app(Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG)), ls, hB, hE))

# What the step proof needs of a G tree, read off its reads: every node is of an old production,
# and a node of one of ps has as many children as its right side, at least a of them.
def headOkA(pos: Maybe<&2, Nat>, +ch: +List<Core.Tree>, +g: +List<Core.Production>, +q: Nat, +a: Nat) -> Bool:
  match pos:
    case None{}:
      True{}
    case Some{t}:
      Bool.and(Nat.is_eq(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_eq(List.length(&2, Core.Tree, takeT(a, ch)), a))

def goodA(f: +List<Core.Tree>, +g: +List<Core.Production>, +ps: +List<Nat>, +a: Nat, +size: Nat) -> Bool:
  match f:
    case Nil{}:
      True{}
    case Con{Core.Leaf{b}, ts}:
      goodA(ts, g, ps, a, size)
    case Con{Core.Node{+q, +ch}, ts}:
      Bool.and(Bool.and(C.below(q, size), headOkA(posIn(ps, q), ch, g, q, a)), Bool.and(goodA(ch, g, ps, a, size), goodA(ts, g, ps, a, size)))

# A node of the t-th of ps: it has a children at least, so it is not empty.
def spliced_pre(ch: +List<Core.Tree>, +q: Nat, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +p0: Nat, +rest: +List<Nat>, +a0: Nat, +size: Nat, +k: Nat, +t: Nat,
  +ho: {headOkA(Some{t}, ch, g, q, 1n+a0) == True{} : Bool},
  +hrules: {PI.rulesWithin(rulesFor(g, q, 1n+a0, size, Nat.add(size, 1n+t)), C.absRules(p0 <> rest, g, 1n+a0, size, 0n)) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(ch, p0 <> rest, size, 1n+a0), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(ts, p0 <> rest, size, 1n+a0), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)},
       Core.steps(spliceA(Some{t}, q, mapA(ch, p0 <> rest, size, 1n+a0), size, 1n+a0) <> mapA(ts, p0 <> rest, size, 1n+a0), k))) == True{} : Bool}:
  match ch:
    case Nil{}:
      Empty.absurd({Core.allIn(Core.steps(Core.Node{q, []} <> ts, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)},
          Core.steps(spliceA(Some{t}, q, [], size, 1n+a0) <> mapA(ts, p0 <> rest, size, 1n+a0), k))) == True{} : Bool},
        Lemma.false_is_not_true(Lemma.and_true_right_side(Nat.is_eq(0n, List.length(&2, Core.Sym, Core.rhsOf(g, q))), False{}, ho)))
    case Con{+c1, +cr}:
      +e1b = {Nat.is_eq(List.length(&2, Core.Tree, c1 <> cr), List.length(&2, Core.Sym, Core.rhsOf(g, q))) : Bool}
      +e2b = {Nat.is_eq(List.length(&2, Core.Tree, takeT(1n+a0, c1 <> cr)), 1n+a0) : Bool}
      +hlen = Lemma.nat_eq_sound(List.length(&2, Core.Tree, c1 <> cr), List.length(&2, Core.Sym, Core.rhsOf(g, q)), Lemma.and_true_left(e1b, e2b, ho))
      +hlenA = Lemma.nat_eq_sound(List.length(&2, Core.Tree, takeT(1n+a0, c1 <> cr)), 1n+a0, Lemma.and_true_right_side(e1b, e2b, ho))
      spliced_A(q, c1, cr, ts, g, p0, rest, a0, size, k, t, hlenA, drop_len(1n+a0, c1 <> cr, Core.rhsOf(g, q), hlen), hrules, ihc, iht)

# One node: kept (not among ps), or spliced.
def node_steps_A(pos: Maybe<&2, Nat>, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +p0: Nat, +rest: +List<Nat>, +a0: Nat, +size: Nat, +k: Nat,
  +eq: {posIn(p0 <> rest, q) == pos : Maybe<&2, Nat>},
  +ho: {headOkA(pos, ch, g, q, 1n+a0) == True{} : Bool},
  +hb: {C.below(q, size) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(ch, p0 <> rest, size, 1n+a0), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(ts, p0 <> rest, size, 1n+a0), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)},
       Core.steps(spliceA(pos, q, mapA(ch, p0 <> rest, size, 1n+a0), size, 1n+a0) <> mapA(ts, p0 <> rest, size, 1n+a0), k))) == True{} : Bool}:
  match pos:
    case None{}:
      +ps = {p0 <> rest : +List<Nat>}
      PI.kept(q, ch, ts, mapA(ch, ps, size, 1n+a0), mapA(ts, ps, size, 1n+a0), k, size, C.absRules(ps, g, 1n+a0, size, 0n), hb, ihc, iht,
        own_map_A(q, ch, 0n, k, k, ps, size, 1n+a0), PI.width_eq(q, q, mapA(ch, ps, size, 1n+a0), ch, map_leaves_A(ch, ps, size, 1n+a0)))
    case Some{+t}:
      +ps = {p0 <> rest : +List<Nat>}
      +a = {1n+a0 : Nat}
      +rules = {C.absRules(ps, g, a, size, 0n) : +List<C.Rule>}
      +ro = Equal.trans(Bool, rulesOk(Some{t}, rules, g, q, a, size, 0n), rulesOk(posIn(ps, q), rules, g, q, a, size, 0n), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => rulesOk(v, rules, g, q, a, size, 0n), Some{t}, posIn(ps, q), Equal.sym(Maybe<&2, Nat>, posIn(ps, q), Some{t}, eq)), rules_at(ps, g, q, a, size, 0n))
      +hr = Equal.trans(Bool, PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+t)), rules), PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+Nat.add(t, 0n))), rules), True{},
        Equal.cong(Nat, Bool, v => PI.rulesWithin(rulesFor(g, q, a, size, Nat.add(size, 1n+v)), rules), t, Nat.add(t, 0n), Equal.sym(Nat, Nat.add(t, 0n), t, Lemma.add_zero_right(t))), ro)
      spliced_pre(ch, q, ts, g, p0, rest, a0, size, k, t, ho, hr, ihc, iht)

# THE STEPS OF A GOOD FOREST ARE AMONG ITS IMAGE'S STEPS, CARRIED BACK.
law map_steps_A:
  for f: +List<Core.Tree>
  for +g: +List<Core.Production>
  for +p0: Nat
  for +rest: +List<Nat>
  for +a0: Nat
  for +size: Nat
  for +k: Nat
  for +hg: {goodA(f, g, p0 <> rest, 1n+a0, size) == True{} : Bool}
  {Core.allIn(Core.steps(f, k), C.lift(C.StepMap{size, C.absRules(p0 <> rest, g, 1n+a0, size, 0n)}, Core.steps(mapA(f, p0 <> rest, size, 1n+a0), k))) == True{} : Bool}

def map_steps_A(f, g, p0, rest, a0, size, k, hg):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+b}, +ts}:
      map_steps_A(ts, g, p0, rest, a0, size, 1n+k, hg)
    case Con{Core.Node{+q, +ch}, +ts}:
      +ps = {p0 <> rest : +List<Nat>}
      +bb = {C.below(q, size) : Bool}
      +h = {headOkA(posIn(ps, q), ch, g, q, 1n+a0) : Bool}
      +gc = {goodA(ch, g, ps, 1n+a0, size) : Bool}
      +gt = {goodA(ts, g, ps, 1n+a0, size) : Bool}
      +hbh = Lemma.and_true_left(Bool.and(bb, h), Bool.and(gc, gt), hg)
      +hgg = Lemma.and_true_right_side(Bool.and(bb, h), Bool.and(gc, gt), hg)
      node_steps_A(posIn(ps, q), q, ch, ts, g, p0, rest, a0, size, k, {==}, Lemma.and_true_right_side(bb, h, hbh), Lemma.and_true_left(bb, h, hbh),
        map_steps_A(ch, g, p0, rest, a0, size, k, Lemma.and_true_left(gc, gt, hgg)),
        map_steps_A(ts, g, p0, rest, a0, size, Nat.add(k, Core.width(Core.Node{q, ch})), Lemma.and_true_right_side(gc, gt, hgg)))

# ======== A PARSE TREE OF G IS GOOD ========

def head_good_A(pos: Maybe<&2, Nat>, +q: Nat, +ch: +List<Core.Tree>, +g: +List<Core.Production>, +x: Nat, +p0: Nat, +rest: +List<Nat>, +a0: Nat, +input: +List<Nat>, +k: Nat,
  +hs: {C.shares(p0 <> rest, g, x, 1n+a0, C.takeN(1n+a0, Core.rhsOf(g, p0))) == True{} : Bool},
  +hal: {List.length(&2, Core.Sym, C.takeN(1n+a0, Core.rhsOf(g, p0))) == 1n+a0 : Nat},
  +eq: {posIn(p0 <> rest, q) == pos : Maybe<&2, Nat>},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool})
  -> {headOkA(pos, ch, g, q, 1n+a0) == True{} : Bool}:
  match pos:
    case None{}:
      {==}
    case Some{+t}:
      +a = {1n+a0 : Nat}
      +alpha = {C.takeN(a, Core.rhsOf(g, p0)) : +List<Core.Sym>}
      +hlen = PP.reads_length(ch, Core.rhsOf(g, q), g, input, k, rc)
      +sh = Equal.trans(Bool, sharesOk(Some{t}, g, q, x, a, alpha), sharesOk(posIn(p0 <> rest, q), g, q, x, a, alpha), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => sharesOk(v, g, q, x, a, alpha), Some{t}, posIn(p0 <> rest, q), Equal.sym(Maybe<&2, Nat>, posIn(p0 <> rest, q), Some{t}, eq)),
        shares_at(p0 <> rest, g, q, x, a, alpha, hs))
      +ea = syms_eq_sound(C.takeN(a, Core.rhsOf(g, q)), alpha, Lemma.and_true_right_side(Core.lhsIs(g, q, x), C.symsEq(C.takeN(a, Core.rhsOf(g, q)), alpha), sh))
      +lt = Equal.trans(Nat, List.length(&2, Core.Tree, takeT(a, ch)), List.length(&2, Core.Sym, C.takeN(a, Core.rhsOf(g, q))), a, take_len(a, ch, Core.rhsOf(g, q), hlen),
        Equal.trans(Nat, List.length(&2, Core.Sym, C.takeN(a, Core.rhsOf(g, q))), List.length(&2, Core.Sym, alpha), a,
          Equal.cong(+List<Core.Sym>, Nat, v => List.length(&2, Core.Sym, v), C.takeN(a, Core.rhsOf(g, q)), alpha, ea), hal))
      Lemma.and_true_intro(Nat.is_eq(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_eq(List.length(&2, Core.Tree, takeT(a, ch)), a),
        PI.eq_of_len(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q)), hlen), PI.eq_of_len(List.length(&2, Core.Tree, takeT(a, ch)), a, lt))

law reads_good_A:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a0: Nat
  for +input: +List<Nat>
  for +k: Nat
  for +hs: {C.shares(p0 <> rest, g, x, 1n+a0, C.takeN(1n+a0, Core.rhsOf(g, p0))) == True{} : Bool}
  for +hal: {List.length(&2, Core.Sym, C.takeN(1n+a0, Core.rhsOf(g, p0))) == 1n+a0 : Nat}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  {goodA(f, g, p0 <> rest, 1n+a0, List.length(&2, Core.Production, g)) == True{} : Bool}

def reads_good_A(f, items, g, x, p0, rest, a0, input, k, hs, hal, r):
  match f items:
    case Nil{} _:
      {==}
    case Con{Core.Leaf{+b}, +ts} Nil{}:
      Empty.absurd({goodA(Core.Leaf{b} <> ts, g, p0 <> rest, 1n+a0, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Nonterminal{+y, +need}, +more}:
      Empty.absurd({goodA(Core.Leaf{b} <> ts, g, p0 <> rest, 1n+a0, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Terminal{+tt}, +more}:
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(b, tt), m2, r)
      reads_good_A(ts, more, g, x, p0, rest, a0, input, 1n+k, hs, hal, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k), r2))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({goodA(Core.Node{q, ch} <> ts, g, p0 <> rest, 1n+a0, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +more}:
      Empty.absurd({goodA(Core.Node{q, ch} <> ts, g, p0 <> rest, 1n+a0, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +ps = {p0 <> rest : +List<Nat>}
      +size = {List.length(&2, Core.Production, g) : Nat}
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +bb = {C.below(q, size) : Bool}
      +h = {headOkA(posIn(ps, q), ch, g, q, 1n+a0) : Bool}
      +gc = {goodA(ch, g, ps, 1n+a0, size) : Bool}
      +gt = {goodA(ts, g, ps, 1n+a0, size) : Bool}
      Lemma.and_true_intro(Bool.and(bb, h), Bool.and(gc, gt),
        Lemma.and_true_intro(bb, h, PI.lhs_bound(g, q, id, Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)),
          head_good_A(posIn(ps, q), q, ch, g, x, p0, rest, a0, input, k, hs, hal, {==}, rc)),
        Lemma.and_true_intro(gc, gt, reads_good_A(ch, Core.rhsOf(g, q), g, x, p0, rest, a0, input, k, hs, hal, rc),
          reads_good_A(ts, more, g, x, p0, rest, a0, input, Nat.add(k, w), hs, hal, rt)))

# ======== ABSTRACT IS A COVER ========

def abstract_tree(+g: +List<Core.Production>, +start: Nat, +x: Nat, +p0: Nat, +rest: +List<Nat>, +a0: Nat, +n: Nat, +dead: Nat,
  +hs: {C.shares(p0 <> rest, g, x, 1n+a0, C.takeN(1n+a0, Core.rhsOf(g, p0))) == True{} : Bool},
  +hal: {List.length(&2, Core.Sym, C.takeN(1n+a0, Core.rhsOf(g, p0))) == 1n+a0 : Nat},
  +input: +List<Nat>, tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree))
  -> &other: Core.Tree -> Core.ParseTree(C.abstracted(g, x, p0, rest, 1n+a0, n, dead), start, input, other) &
       {Core.allIn(Core.steps([tree], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, 1n+a0, List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool}:
  match tree:
    case Core.Leaf{+b}:
      match pt:
        case (+r, l):
          Empty.absurd(&other: Core.Tree -> Core.ParseTree(C.abstracted(g, x, p0, rest, 1n+a0, n, dead), start, input, other) &
            {Core.allIn(Core.steps([Core.Leaf{b}], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, 1n+a0, List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool},
            Lemma.false_is_not_true(r))
    case Core.Node{+q, +ch}:
      match pt:
        case (+r, +l):
          +ps = {p0 <> rest : +List<Nat>}
          +size = {List.length(&2, Core.Production, g) : Nat}
          +t = {Core.Node{q, ch} : Core.Tree}
          +other = {spliceA(posIn(ps, q), q, mapA(ch, ps, size, 1n+a0), size, 1n+a0) : Core.Tree}
          +items = {[Core.Nonterminal{start, Core.Anything{}}] : +List<Core.Sym>}
          +rF = map_reads_A([t], items, g, x, p0, rest, 1n+a0, n, dead, input, 0n, hs, r)
          +lF = Equal.trans(Nat, List.length(&2, Nat, Core.leaves([other])), List.length(&2, Nat, Core.leaves([t])), List.length(&2, Nat, input),
            Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([other]), Core.leaves([t]), map_leaves_A([t], ps, size, 1n+a0)), l)
          +st = map_steps_A([t], g, p0, rest, a0, size, 0n, reads_good_A([t], items, g, x, p0, rest, a0, input, 0n, hs, hal, r))
          (other, ((rF, lF), st))

# ABSTRACT IS A COVER: for productions p0 rest of X whose first 1 + a0 items are alike (α, the
# first's), F covers G through the abstract's map. N and dead need not be fresh.
law abstract_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a0: Nat
  for +n: Nat
  for +dead: Nat
  for +hs: {C.shares(p0 <> rest, g, x, 1n+a0, C.takeN(1n+a0, Core.rhsOf(g, p0))) == True{} : Bool}
  for +hal: {List.length(&2, Core.Sym, C.takeN(1n+a0, Core.rhsOf(g, p0))) == 1n+a0 : Nat}
  C.Covers(g, start, C.abstracted(g, x, p0, rest, 1n+a0, n, dead), start, [C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, 1n+a0, List.length(&2, Core.Production, g), 0n)}])

def abstract_covers(g, start, x, p0, rest, a0, n, dead, hs, hal):
  input => tree => pt => abstract_tree(g, start, x, p0, rest, a0, n, dead, hs, hal, input, tree, pt)

# ======== WHAT `abstract` RETURNS ========

# `abstract` returns F and its map.
law abstract_is:
  for +g: +List<Core.Production>
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +a: Nat
  for +n: Nat
  for +dead: Nat
  {C.abstract(g, x, p0 <> rest, a, n, dead) == (C.abstracted(g, x, p0, rest, a, n, dead), C.StepMap{List.length(&2, Core.Production, g), C.absRules(p0 <> rest, g, a, List.length(&2, Core.Production, g), 0n)}) : +List<Core.Production> & C.StepMap}

def abstract_is(g, x, p0, rest, a, n, dead):
  {==}
