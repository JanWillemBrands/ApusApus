import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_GLL.bend as G
import ./PROOF_LL1.bend as PL
import ./PROOF_COVER.bend as PC
import ./PROOF_PRUNE.bend as PP

# INLINE IS A COVER. For X = Y γ (production p, Y ≠ X, read with need Anything) and a dead
# nonterminal unused in G, the grammar `inline` makes covers G: every parse tree of G maps to a
# parse tree of F (each node of p, with its first child a node of Y's production q, becomes one
# node of the new production |G| + q, whose children are q's children followed by p's others),
# and every step of the G tree is among the F tree's steps carried back by the map.

# ======== F, PART BY PART ========

law length_kill:
  for g: +List<Core.Production>
  for p: Nat
  for +dead: Nat
  {List.length(&2, Core.Production, C.kill(g, p, dead)) == List.length(&2, Core.Production, g) : Nat}

def length_kill(g, p, dead):
  match g p:
    case Nil{} _:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Production, C.kill(rest, n, dead)), List.length(&2, Core.Production, rest), length_kill(rest, n, dead))

law rhs_kill:
  for g: +List<Core.Production>
  for p: Nat
  for +dead: Nat
  for q: Nat
  {Core.rhsOf(C.kill(g, p, dead), q) == Core.rhsOf(g, q) : +List<Core.Sym>}

def rhs_kill(g, p, dead, q):
  match g p q:
    case Nil{} _ _:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 0n 0n:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 0n 1n+m:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 1n+n 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n 1n+m:
      rhs_kill(rest, n, dead, m)

# A production other than p has the same left side after the kill.
law lhs_kill_other:
  for g: +List<Core.Production>
  for p: Nat
  for +dead: Nat
  for q: Nat
  for +id: Nat
  for +ne: {Nat.is_eq(q, p) == False{} : Bool}
  {Core.lhsIs(C.kill(g, p, dead), q, id) == Core.lhsIs(g, q, id) : Bool}

def lhs_kill_other(g, p, dead, q, id, ne):
  match g p q:
    case Nil{} _ _:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 0n 0n:
      Empty.absurd({Core.lhsIs(C.kill(Core.Production{x, rhs} <> rest, 0n, dead), 0n, id) == Core.lhsIs(Core.Production{x, rhs} <> rest, 0n, id) : Bool}, Lemma.true_is_not_false(ne))
    case Con{Core.Production{+x, +rhs}, +rest} 0n 1n+m:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 1n+n 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n 1n+m:
      lhs_kill_other(rest, n, dead, m, id, ne)

# A production of a left side other than dead was one of G's with that left side.
law lhs_kill_true:
  for g: +List<Core.Production>
  for p: Nat
  for +dead: Nat
  for q: Nat
  for +id: Nat
  for +nd: {Nat.is_eq(dead, id) == False{} : Bool}
  for +h: {Core.lhsIs(C.kill(g, p, dead), q, id) == True{} : Bool}
  {Core.lhsIs(g, q, id) == True{} : Bool}

def lhs_kill_true(g, p, dead, q, id, nd, h):
  match g p q:
    case Nil{} _ _:
      h
    case Con{Core.Production{+x, +rhs}, +rest} 0n 0n:
      Empty.absurd({Nat.is_eq(x, id) == True{} : Bool}, Lemma.true_is_not_false(Equal.trans(Bool, True{}, Nat.is_eq(dead, id), False{}, Equal.sym(Bool, Nat.is_eq(dead, id), True{}, h), nd)))
    case Con{Core.Production{+x, +rhs}, +rest} 0n 1n+m:
      h
    case Con{Core.Production{+x, +rhs}, +rest} 1n+n 0n:
      h
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n 1n+m:
      lhs_kill_true(rest, n, dead, m, id, nd, h)

# Beyond the end of a grammar no production has a left side.
law lhs_bound:
  for g: +List<Core.Production>
  for q: Nat
  for +id: Nat
  for +h: {Core.lhsIs(g, q, id) == True{} : Bool}
  {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}

def lhs_bound(g, q, id, h):
  match g q:
    case Nil{} _:
      Empty.absurd({C.below(q, 0n) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{+hd, +rest} 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n:
      lhs_bound(rest, n, id, h)

law rhs_app_old:
  for a: +List<Core.Production>
  for +b: +List<Core.Production>
  for q: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, a)) == True{} : Bool}
  {Core.rhsOf(List.append(&2, Core.Production, a, b), q) == Core.rhsOf(a, q) : +List<Core.Sym>}

def rhs_app_old(a, b, q, h):
  match a q:
    case Nil{} _:
      Empty.absurd({Core.rhsOf(b, q) == [] : +List<Core.Sym>}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n:
      rhs_app_old(rest, b, n, h)

law lhs_app_old:
  for a: +List<Core.Production>
  for +b: +List<Core.Production>
  for q: Nat
  for +id: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, a)) == True{} : Bool}
  {Core.lhsIs(List.append(&2, Core.Production, a, b), q, id) == Core.lhsIs(a, q, id) : Bool}

def lhs_app_old(a, b, q, id, h):
  match a q:
    case Nil{} _:
      Empty.absurd({Core.lhsIs(b, q, id) == False{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest} 1n+n:
      lhs_app_old(rest, b, n, id, h)

law rhs_app_new:
  for a: +List<Core.Production>
  for +b: +List<Core.Production>
  for +k: Nat
  {Core.rhsOf(List.append(&2, Core.Production, a, b), Nat.add(List.length(&2, Core.Production, a), k)) == Core.rhsOf(b, k) : +List<Core.Sym>}

def rhs_app_new(a, b, k):
  match a:
    case Nil{}:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest}:
      rhs_app_new(rest, b, k)

law lhs_app_new:
  for a: +List<Core.Production>
  for +b: +List<Core.Production>
  for +k: Nat
  for +id: Nat
  {Core.lhsIs(List.append(&2, Core.Production, a, b), Nat.add(List.length(&2, Core.Production, a), k), id) == Core.lhsIs(b, k, id) : Bool}

def lhs_app_new(a, b, k, id):
  match a:
    case Nil{}:
      {==}
    case Con{Core.Production{+hx, +hr}, +rest}:
      lhs_app_new(rest, b, k, id)

# The new production for q: q's right side, then γ.
law rhs_block:
  for g: +List<Core.Production>
  for +y: Nat
  for +x: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for q: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  {Core.rhsOf(C.inlineBlock(g, y, x, gamma, dead), q) == List.append(&2, Core.Sym, Core.rhsOf(g, q), gamma) : +List<Core.Sym>}

def rhs_block(g, y, x, gamma, dead, q, h):
  match g q:
    case Nil{} _:
      Empty.absurd({[] == List.append(&2, Core.Sym, [], gamma) : +List<Core.Sym>}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+n:
      rhs_block(rest, y, x, gamma, dead, n, h)

def lhs_for_pick(isY: Bool, +x: Nat, +dead: Nat, +nd: {Nat.is_eq(dead, x) == False{} : Bool})
  -> {Nat.is_eq(C.lhsFor(isY, x, dead), x) == isY : Bool}:
  match isY:
    case True{}:
      Lemma.nat_eq_refl(x)
    case False{}:
      nd

# The new production for q has left side X exactly when q is a production of Y.
law lhs_block:
  for g: +List<Core.Production>
  for +y: Nat
  for +x: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for q: Nat
  for +nd: {Nat.is_eq(dead, x) == False{} : Bool}
  {Core.lhsIs(C.inlineBlock(g, y, x, gamma, dead), q, x) == Core.lhsIs(g, q, y) : Bool}

def lhs_block(g, y, x, gamma, dead, q, nd):
  match g q:
    case Nil{} _:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      lhs_for_pick(Nat.is_eq(lhs, y), x, dead, nd)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+n:
      lhs_block(rest, y, x, gamma, dead, n, nd)

def lhs_for_not(isY: Bool, +x: Nat, +dead: Nat, +y: Nat, +nx: {Nat.is_eq(x, y) == False{} : Bool}, +nd: {Nat.is_eq(dead, y) == False{} : Bool})
  -> {Nat.is_eq(C.lhsFor(isY, x, dead), y) == False{} : Bool}:
  match isY:
    case True{}:
      nx
    case False{}:
      nd

# No new production has left side Y.
law lhs_block_y:
  for g: +List<Core.Production>
  for +y: Nat
  for +x: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for q: Nat
  for +nx: {Nat.is_eq(x, y) == False{} : Bool}
  for +nd: {Nat.is_eq(dead, y) == False{} : Bool}
  {Core.lhsIs(C.inlineBlock(g, y, x, gamma, dead), q, y) == False{} : Bool}

def lhs_block_y(g, y, x, gamma, dead, q, nx, nd):
  match g q:
    case Nil{} _:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      lhs_for_not(Nat.is_eq(lhs, y), x, dead, y, nx, nd)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+n:
      lhs_block_y(rest, y, x, gamma, dead, n, nx, nd)

# Does no production of the grammar have left side y?
def noLhs(grammar: +List<Core.Production>, +y: Nat) -> Bool:
  match grammar:
    case Nil{}:
      True{}
    case Con{Core.Production{+x, rhs}, rest}:
      Bool.and(Bool.not(Nat.is_eq(x, y)), noLhs(rest, y))

def not_true_false(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

law no_lhs_lhs:
  for b: +List<Core.Production>
  for +y: Nat
  for n: Nat
  for +h: {noLhs(b, y) == True{} : Bool}
  {Core.lhsIs(b, n, y) == False{} : Bool}

def no_lhs_lhs(b, y, n, h):
  match b n:
    case Nil{} _:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      not_true_false(Nat.is_eq(x, y), Lemma.and_true_left(Bool.not(Nat.is_eq(x, y)), noLhs(rest, y), h))
    case Con{Core.Production{+x, +rhs}, +rest} 1n+m:
      no_lhs_lhs(rest, y, m, Lemma.and_true_right_side(Bool.not(Nat.is_eq(x, y)), noLhs(rest, y), h))

law lhs_app_none:
  for a: +List<Core.Production>
  for +b: +List<Core.Production>
  for n: Nat
  for +y: Nat
  for +h: {noLhs(b, y) == True{} : Bool}
  {Core.lhsIs(List.append(&2, Core.Production, a, b), n, y) == Core.lhsIs(a, n, y) : Bool}

def lhs_app_none(a, b, n, y, h):
  match a n:
    case Nil{} _:
      no_lhs_lhs(b, y, n, h)
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+x, +rhs}, +rest} 1n+m:
      lhs_app_none(rest, b, m, y, h)

def lhs_for_none(isY: Bool, +x: Nat, +dead: Nat, +y: Nat, +nx: {Nat.is_eq(x, y) == False{} : Bool}, +nd: {Nat.is_eq(dead, y) == False{} : Bool})
  -> {Bool.not(Nat.is_eq(C.lhsFor(isY, x, dead), y)) == True{} : Bool}:
  match isY:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(x, y), False{}, nx) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(dead, y), False{}, nd) : {Bool.not(_) == True{} : Bool}
      {==}

law block_no_lhs:
  for g: +List<Core.Production>
  for +y: Nat
  for +x: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +nx: {Nat.is_eq(x, y) == False{} : Bool}
  for +nd: {Nat.is_eq(dead, y) == False{} : Bool}
  {noLhs(C.inlineBlock(g, y, x, gamma, dead), y) == True{} : Bool}

def block_no_lhs(g, y, x, gamma, dead, nx, nd):
  match g:
    case Nil{}:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest}:
      Lemma.and_true_intro(Bool.not(Nat.is_eq(C.lhsFor(Nat.is_eq(lhs, y), x, dead), y)), noLhs(C.inlineBlock(rest, y, x, gamma, dead), y),
        lhs_for_none(Nat.is_eq(lhs, y), x, dead, y, nx, nd), block_no_lhs(rest, y, x, gamma, dead, nx, nd))

# ======== LOOKUPS IN F ========

law f_rhs_old:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +q: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  {Core.rhsOf(C.inlined(g, p, y, gamma, dead), q) == Core.rhsOf(g, q) : +List<Core.Sym>}

def f_rhs_old(g, p, y, gamma, dead, q, h):
  +hk = {Equal.sym(Nat, List.length(&2, Core.Production, C.kill(g, p, dead)), List.length(&2, Core.Production, g), length_kill(g, p, dead)) : {List.length(&2, Core.Production, g) == List.length(&2, Core.Production, C.kill(g, p, dead)) : Nat}}
  +h2 = {Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, g), List.length(&2, Core.Production, C.kill(g, p, dead)), hk) : {C.below(q, List.length(&2, Core.Production, g)) == C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))) : Bool}}
  +h3 = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))), C.below(q, List.length(&2, Core.Production, g)), True{}, Equal.sym(Bool, C.below(q, List.length(&2, Core.Production, g)), C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))), h2), h)
  Equal.trans(+List<Core.Sym>, Core.rhsOf(C.inlined(g, p, y, gamma, dead), q), Core.rhsOf(C.kill(g, p, dead), q), Core.rhsOf(g, q),
    rhs_app_old(C.kill(g, p, dead), C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q, h3), rhs_kill(g, p, dead, q))

law f_lhs_old:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +q: Nat
  for +id: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  for +ne: {Nat.is_eq(q, p) == False{} : Bool}
  {Core.lhsIs(C.inlined(g, p, y, gamma, dead), q, id) == Core.lhsIs(g, q, id) : Bool}

def f_lhs_old(g, p, y, gamma, dead, q, id, h, ne):
  +hk = {Equal.sym(Nat, List.length(&2, Core.Production, C.kill(g, p, dead)), List.length(&2, Core.Production, g), length_kill(g, p, dead)) : {List.length(&2, Core.Production, g) == List.length(&2, Core.Production, C.kill(g, p, dead)) : Nat}}
  +h2 = {Equal.cong(Nat, Bool, v => C.below(q, v), List.length(&2, Core.Production, g), List.length(&2, Core.Production, C.kill(g, p, dead)), hk) : {C.below(q, List.length(&2, Core.Production, g)) == C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))) : Bool}}
  +h3 = Equal.trans(Bool, C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))), C.below(q, List.length(&2, Core.Production, g)), True{}, Equal.sym(Bool, C.below(q, List.length(&2, Core.Production, g)), C.below(q, List.length(&2, Core.Production, C.kill(g, p, dead))), h2), h)
  Equal.trans(Bool, Core.lhsIs(C.inlined(g, p, y, gamma, dead), q, id), Core.lhsIs(C.kill(g, p, dead), q, id), Core.lhsIs(g, q, id),
    lhs_app_old(C.kill(g, p, dead), C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q, id, h3), lhs_kill_other(g, p, dead, q, id, ne))

law f_rhs_new:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +q: Nat
  for +h: {C.below(q, List.length(&2, Core.Production, g)) == True{} : Bool}
  {Core.rhsOf(C.inlined(g, p, y, gamma, dead), Nat.add(List.length(&2, Core.Production, g), q)) == List.append(&2, Core.Sym, Core.rhsOf(g, q), gamma) : +List<Core.Sym>}

def f_rhs_new(g, p, y, gamma, dead, q, h):
  +e1 = rhs_app_new(C.kill(g, p, dead), C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q)
  %length_kill(g, p, dead) : {Core.rhsOf(C.inlined(g, p, y, gamma, dead), Nat.add(_, q)) == List.append(&2, Core.Sym, Core.rhsOf(g, q), gamma) : +List<Core.Sym>}
  Equal.trans(+List<Core.Sym>, Core.rhsOf(C.inlined(g, p, y, gamma, dead), Nat.add(List.length(&2, Core.Production, C.kill(g, p, dead)), q)),
    Core.rhsOf(C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q), List.append(&2, Core.Sym, Core.rhsOf(g, q), gamma),
    e1, rhs_block(g, y, C.lhsAt(g, p), gamma, dead, q, h))

law f_lhs_new:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +q: Nat
  for +nd: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool}
  {Core.lhsIs(C.inlined(g, p, y, gamma, dead), Nat.add(List.length(&2, Core.Production, g), q), C.lhsAt(g, p)) == Core.lhsIs(g, q, y) : Bool}

def f_lhs_new(g, p, y, gamma, dead, q, nd):
  +e1 = lhs_app_new(C.kill(g, p, dead), C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q, C.lhsAt(g, p))
  %length_kill(g, p, dead) : {Core.lhsIs(C.inlined(g, p, y, gamma, dead), Nat.add(_, q), C.lhsAt(g, p)) == Core.lhsIs(g, q, y) : Bool}
  Equal.trans(Bool, Core.lhsIs(C.inlined(g, p, y, gamma, dead), Nat.add(List.length(&2, Core.Production, C.kill(g, p, dead)), q), C.lhsAt(g, p)),
    Core.lhsIs(C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), q, C.lhsAt(g, p)), Core.lhsIs(g, q, y),
    e1, lhs_block(g, y, C.lhsAt(g, p), gamma, dead, q, nd))

# A production of Y in F is one of Y's productions in G.
law f_lhs_y:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +n: Nat
  for +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool}
  for +nd: {Nat.is_eq(dead, y) == False{} : Bool}
  for +h: {Core.lhsIs(C.inlined(g, p, y, gamma, dead), n, y) == True{} : Bool}
  {Core.lhsIs(g, n, y) == True{} : Bool}

def f_lhs_y(g, p, y, gamma, dead, n, nx, nd, h):
  +e1 = lhs_app_none(C.kill(g, p, dead), C.inlineBlock(g, y, C.lhsAt(g, p), gamma, dead), n, y, block_no_lhs(g, y, C.lhsAt(g, p), gamma, dead, nx, nd))
  lhs_kill_true(g, p, dead, n, y, nd, Equal.trans(Bool, Core.lhsIs(C.kill(g, p, dead), n, y), Core.lhsIs(C.inlined(g, p, y, gamma, dead), n, y), True{}, Equal.sym(Bool, Core.lhsIs(C.inlined(g, p, y, gamma, dead), n, y), Core.lhsIs(C.kill(g, p, dead), n, y), e1), h))

# The left side of a production that has it is its lhsAt.
law lhs_at_eq:
  for g: +List<Core.Production>
  for q: Nat
  for +id: Nat
  for +h: {Core.lhsIs(g, q, id) == True{} : Bool}
  {C.lhsAt(g, q) == id : Nat}

def lhs_at_eq(g, q, id, h):
  match g q:
    case Nil{} _:
      Empty.absurd({0n == id : Nat}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+x, +rhs}, +rest} 0n:
      Lemma.nat_eq_sound(x, id, h)
    case Con{Core.Production{+x, +rhs}, +rest} 1n+m:
      lhs_at_eq(rest, m, id, h)

# ======== THE TREE MAP ========

def spliceHead(mch: +List<Core.Tree>, +q: Nat, +size: Nat) -> Core.Tree:
  match mch:
    case Nil{}:
      Core.Node{q, []}
    case Con{Core.Leaf{+a}, +mrest}:
      Core.Node{q, Core.Leaf{a} <> mrest}
    case Con{Core.Node{+qy, +mchy}, +mrest}:
      Core.Node{Nat.add(size, qy), List.append(&2, Core.Tree, mchy, mrest)}

# A node with its children already mapped: a node of p becomes a node of |G| + q, where q is its
# first child's production, with that child's children and its own others.
def splice(isP: Bool, +q: Nat, mch: +List<Core.Tree>, +size: Nat) -> Core.Tree:
  match isP:
    case False{}:
      Core.Node{q, mch}
    case True{}:
      spliceHead(mch, q, size)

def mapF(f: +List<Core.Tree>, +p: Nat, +size: Nat) -> +List<Core.Tree>:
  match f:
    case Nil{}:
      []
    case Con{Core.Leaf{+a}, ts}:
      Core.Leaf{a} <> mapF(ts, p, size)
    case Con{Core.Node{+q, ch}, ts}:
      splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size) <> mapF(ts, p, size)

law nat_append_assoc:
  for a: +List<Nat>
  for +b: +List<Nat>
  for +c: +List<Nat>
  {List.append(&2, Nat, List.append(&2, Nat, a, b), c) == List.append(&2, Nat, a, List.append(&2, Nat, b, c)) : +List<Nat>}

def nat_append_assoc(a, b, c):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(+List<Nat>, +List<Nat>, v => x <> v, List.append(&2, Nat, List.append(&2, Nat, rest, b), c), List.append(&2, Nat, rest, List.append(&2, Nat, b, c)), nat_append_assoc(rest, b, c))

law leaves_app:
  for a: +List<Core.Tree>
  for +b: +List<Core.Tree>
  {Core.leaves(List.append(&2, Core.Tree, a, b)) == List.append(&2, Nat, Core.leaves(a), Core.leaves(b)) : +List<Nat>}

def leaves_app(a, b):
  match a:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+k}, +ts}:
      Equal.cong(+List<Nat>, +List<Nat>, v => k <> v, Core.leaves(List.append(&2, Core.Tree, ts, b)), List.append(&2, Nat, Core.leaves(ts), Core.leaves(b)), leaves_app(ts, b))
    case Con{Core.Node{+q, +ch}, +ts}:
      +e1 = Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(ch), v), Core.leaves(List.append(&2, Core.Tree, ts, b)), List.append(&2, Nat, Core.leaves(ts), Core.leaves(b)), leaves_app(ts, b))
      Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(ch), Core.leaves(List.append(&2, Core.Tree, ts, b))), List.append(&2, Nat, Core.leaves(ch), List.append(&2, Nat, Core.leaves(ts), Core.leaves(b))),
        List.append(&2, Nat, List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)), Core.leaves(b)),
        e1, Equal.sym(+List<Nat>, List.append(&2, Nat, List.append(&2, Nat, Core.leaves(ch), Core.leaves(ts)), Core.leaves(b)), List.append(&2, Nat, Core.leaves(ch), List.append(&2, Nat, Core.leaves(ts), Core.leaves(b))), nat_append_assoc(Core.leaves(ch), Core.leaves(ts), Core.leaves(b))))

def splice_head_leaves(mch: +List<Core.Tree>, +q: Nat, +size: Nat, +rest: +List<Core.Tree>)
  -> {Core.leaves(spliceHead(mch, q, size) <> rest) == List.append(&2, Nat, Core.leaves(mch), Core.leaves(rest)) : +List<Nat>}:
  match mch:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +mrest}:
      {==}
    case Con{Core.Node{+qy, +mchy}, +mrest}:
      +e1 = Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(rest)), Core.leaves(List.append(&2, Core.Tree, mchy, mrest)), List.append(&2, Nat, Core.leaves(mchy), Core.leaves(mrest)), leaves_app(mchy, mrest))
      Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(List.append(&2, Core.Tree, mchy, mrest)), Core.leaves(rest)), List.append(&2, Nat, List.append(&2, Nat, Core.leaves(mchy), Core.leaves(mrest)), Core.leaves(rest)),
        List.append(&2, Nat, List.append(&2, Nat, Core.leaves(mchy), Core.leaves(mrest)), Core.leaves(rest)), e1, {==})

# A spliced node spells what the node with the mapped children spells.
law splice_leaves:
  for isP: Bool
  for +q: Nat
  for +mch: +List<Core.Tree>
  for +size: Nat
  for +rest: +List<Core.Tree>
  {Core.leaves(splice(isP, q, mch, size) <> rest) == List.append(&2, Nat, Core.leaves(mch), Core.leaves(rest)) : +List<Nat>}

def splice_leaves(isP, q, mch, size, rest):
  match isP:
    case False{}:
      {==}
    case True{}:
      splice_head_leaves(mch, q, size, rest)

# THE MAP KEEPS THE LEAVES.
law map_leaves:
  for f: +List<Core.Tree>
  for +p: Nat
  for +size: Nat
  {Core.leaves(mapF(f, p, size)) == Core.leaves(f) : +List<Nat>}

def map_leaves(f, p, size):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +ts}:
      Equal.cong(+List<Nat>, +List<Nat>, v => a <> v, Core.leaves(mapF(ts, p, size)), Core.leaves(ts), map_leaves(ts, p, size))
    case Con{Core.Node{+q, +ch}, +ts}:
      +e0 = splice_leaves(Nat.is_eq(q, p), q, mapF(ch, p, size), size, mapF(ts, p, size))
      +e1 = map_leaves(ch, p, size)
      +e2 = map_leaves(ts, p, size)
      %e1 : {Core.leaves(splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size) <> mapF(ts, p, size)) == List.append(&2, Nat, _, Core.leaves(ts)) : +List<Nat>}
      %e2 : {Core.leaves(splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size) <> mapF(ts, p, size)) == List.append(&2, Nat, Core.leaves(mapF(ch, p, size)), _) : +List<Nat>}
      e0

# ======== THE MAPPED TREE READS THE INPUT ========

# Two forests that read their items one after the other read the items one after the other.
law reads_app:
  for fo: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +b: +List<Core.Tree>
  for +ib: +List<Core.Sym>
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +k: Nat
  for +h1: {Core.reads(fo, grammar, items, input, k) == True{} : Bool}
  for +h2: {Core.reads(b, grammar, ib, input, G.endOf(fo, k)) == True{} : Bool}
  {Core.reads(List.append(&2, Core.Tree, fo, b), grammar, List.append(&2, Core.Sym, items, ib), input, k) == True{} : Bool}

def reads_app(fo, items, b, ib, grammar, input, k, h1, h2):
  match fo items:
    case Nil{} Nil{}:
      h2
    case Nil{} Con{+z, +zr}:
      Empty.absurd({Core.reads(b, grammar, z <> List.append(&2, Core.Sym, zr, ib), input, k) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Leaf{a} <> List.append(&2, Core.Tree, ts, b), grammar, ib, input, k) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      Empty.absurd({Core.reads(Core.Leaf{a} <> List.append(&2, Core.Tree, ts, b), grammar, Core.Nonterminal{x, need} <> List.append(&2, Core.Sym, rest, ib), input, k) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+tt}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, tt), more, h1)
      +more2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(List.append(&2, Core.Tree, ts, b), grammar, List.append(&2, Core.Sym, rest, ib), input, 1n+k)) : Bool}
      Lemma.and_true_intro(Nat.is_eq(a, tt), more2, Lemma.and_true_left(Nat.is_eq(a, tt), more, h1),
        Lemma.and_true_intro(Core.tokIs(Core.tokAt(input, k), a), Core.reads(List.append(&2, Core.Tree, ts, b), grammar, List.append(&2, Core.Sym, rest, ib), input, 1n+k), Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), r2),
          reads_app(ts, rest, b, ib, grammar, input, 1n+k, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), r2), h2)))
    case Con{Core.Node{+q2, +ch}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Node{q2, ch} <> List.append(&2, Core.Tree, ts, b), grammar, ib, input, k) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Terminal{+tt}, +rest}:
      Empty.absurd({Core.reads(Core.Node{q2, ch} <> List.append(&2, Core.Tree, ts, b), grammar, Core.Terminal{tt} <> List.append(&2, Core.Sym, rest, ib), input, k) == True{} : Bool}, Lemma.false_is_not_true(h1))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(grammar, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch}))), Core.reads(ch, grammar, Core.rhsOf(grammar, q2), input, k)) : Bool}
      Lemma.and_true_intro(own, Core.reads(List.append(&2, Core.Tree, ts, b), grammar, List.append(&2, Core.Sym, rest, ib), input, far), Lemma.and_true_left(own, Core.reads(ts, grammar, rest, input, far), h1),
        reads_app(ts, rest, b, ib, grammar, input, far, Lemma.and_true_right_side(own, Core.reads(ts, grammar, rest, input, far), h1), h2))

# Nodes with children that spell the same have the same width.
law width_eq:
  for +q1: Nat
  for +q2: Nat
  for +a: +List<Core.Tree>
  for +b: +List<Core.Tree>
  for +e: {Core.leaves(a) == Core.leaves(b) : +List<Nat>}
  {Core.width(Core.Node{q1, a}) == Core.width(Core.Node{q2, b}) : Nat}

def width_eq(q1, q2, a, b, e):
  Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, List.append(&2, Nat, v, [])), Core.leaves(a), Core.leaves(b), e)

# The spliced node reads what the node of p read: one node of |G| + n1 for p's first child n1.
def head_reads(mch: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +dead: Nat,
  +q: Nat, +id: Nat, +need: Core.Need, +ch: +List<Core.Tree>, +mts: +List<Core.Tree>, +rest: +List<Core.Sym>, +input: +List<Nat>, +k: Nat,
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool},
  +ndy: {Nat.is_eq(dead, y) == False{} : Bool},
  +hm: {Core.reads(mch, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{y, Core.Anything{}} <> gamma, input, k) == True{} : Bool},
  +eid: {C.lhsAt(g, p) == id : Nat},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +lv: {Core.leaves(mch) == Core.leaves(ch) : +List<Nat>},
  +iht: {Core.reads(mts, C.inlined(g, p, y, gamma, dead), rest, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool})
  -> {Core.reads(spliceHead(mch, q, List.length(&2, Core.Production, g)) <> mts, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{id, need} <> rest, input, k) == True{} : Bool}:
  match mch:
    case Nil{}:
      Empty.absurd({Core.reads(spliceHead([], q, List.length(&2, Core.Production, g)) <> mts, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{id, need} <> rest, input, k) == True{} : Bool}, Lemma.false_is_not_true(hm))
    case Con{Core.Leaf{+a}, +mrest}:
      Empty.absurd({Core.reads(spliceHead(Core.Leaf{a} <> mrest, q, List.length(&2, Core.Production, g)) <> mts, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{id, need} <> rest, input, k) == True{} : Bool}, Lemma.false_is_not_true(hm))
    case Con{Core.Node{+n1, +c1}, +mrest}:
      +f = {C.inlined(g, p, y, gamma, dead) : +List<Core.Production>}
      +size = {List.length(&2, Core.Production, g) : Nat}
      +w1 = {Core.width(Core.Node{n1, c1}) : Nat}
      +a1 = {Bool.and(Bool.and(Core.lhsIs(f, n1, y), Core.needOk(Core.Anything{}, w1)), Core.reads(c1, f, Core.rhsOf(f, n1), input, k)) : Bool}
      +o1 = Lemma.and_true_left(a1, Core.reads(mrest, f, gamma, input, Nat.add(k, w1)), hm)
      +rr1 = Lemma.and_true_right_side(a1, Core.reads(mrest, f, gamma, input, Nat.add(k, w1)), hm)
      +l1 = Lemma.and_true_left(Core.lhsIs(f, n1, y), Core.needOk(Core.Anything{}, w1), Lemma.and_true_left(Bool.and(Core.lhsIs(f, n1, y), Core.needOk(Core.Anything{}, w1)), Core.reads(c1, f, Core.rhsOf(f, n1), input, k), o1))
      +rc1 = Lemma.and_true_right_side(Bool.and(Core.lhsIs(f, n1, y), Core.needOk(Core.Anything{}, w1)), Core.reads(c1, f, Core.rhsOf(f, n1), input, k), o1)
      +gy = f_lhs_y(g, p, y, gamma, dead, n1, nx, ndy, l1)
      +bn = lhs_bound(g, n1, y, gy)
      # the new production's left side is id
      +lnew = Equal.trans(Bool, Core.lhsIs(f, Nat.add(size, n1), C.lhsAt(g, p)), Core.lhsIs(g, n1, y), True{}, f_lhs_new(g, p, y, gamma, dead, n1, ndx), gy)
      +lid = Equal.trans(Bool, Core.lhsIs(f, Nat.add(size, n1), id), Core.lhsIs(f, Nat.add(size, n1), C.lhsAt(g, p)), True{},
        Equal.cong(Nat, Bool, v => Core.lhsIs(f, Nat.add(size, n1), v), id, C.lhsAt(g, p), Equal.sym(Nat, C.lhsAt(g, p), id, eid)), lnew)
      # the spliced node spells what p's node spelled
      +lsp = Equal.trans(+List<Nat>, Core.leaves(List.append(&2, Core.Tree, c1, mrest)), List.append(&2, Nat, Core.leaves(c1), Core.leaves(mrest)), Core.leaves(ch), leaves_app(c1, mrest), lv)
      +ew = width_eq(Nat.add(size, n1), q, List.append(&2, Core.Tree, c1, mrest), ch, lsp)
      +nk2 = Equal.trans(Bool, Core.needOk(need, Core.width(Core.Node{Nat.add(size, n1), List.append(&2, Core.Tree, c1, mrest)})), Core.needOk(need, Core.width(Core.Node{q, ch})), True{},
        Equal.cong(Nat, Bool, v => Core.needOk(need, v), Core.width(Core.Node{Nat.add(size, n1), List.append(&2, Core.Tree, c1, mrest)}), Core.width(Core.Node{q, ch}), ew), nk)
      +iht2 = Equal.trans(Bool, Core.reads(mts, f, rest, input, Nat.add(k, Core.width(Core.Node{Nat.add(size, n1), List.append(&2, Core.Tree, c1, mrest)}))), Core.reads(mts, f, rest, input, Nat.add(k, Core.width(Core.Node{q, ch}))), True{},
        Equal.cong(Nat, Bool, v => Core.reads(mts, f, rest, input, Nat.add(k, v)), Core.width(Core.Node{Nat.add(size, n1), List.append(&2, Core.Tree, c1, mrest)}), Core.width(Core.Node{q, ch}), ew), iht)
      # the children: n1's children, then p's others
      +rc1g = Equal.trans(Bool, Core.reads(c1, f, Core.rhsOf(g, n1), input, k), Core.reads(c1, f, Core.rhsOf(f, n1), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(c1, f, v, input, k), Core.rhsOf(g, n1), Core.rhsOf(f, n1), Equal.sym(+List<Core.Sym>, Core.rhsOf(f, n1), Core.rhsOf(g, n1), f_rhs_old(g, p, y, gamma, dead, n1, bn))), rc1)
      +rr1e = Equal.trans(Bool, Core.reads(mrest, f, gamma, input, G.endOf(c1, k)), Core.reads(mrest, f, gamma, input, Nat.add(k, w1)), True{},
        Equal.cong(Nat, Bool, v => Core.reads(mrest, f, gamma, input, v), G.endOf(c1, k), Nat.add(k, w1), G.end_node(n1, c1, k)), rr1)
      +rkids = reads_app(c1, Core.rhsOf(g, n1), mrest, gamma, f, input, k, rc1g, rr1e)
      +rkids2 = Equal.trans(Bool, Core.reads(List.append(&2, Core.Tree, c1, mrest), f, Core.rhsOf(f, Nat.add(size, n1)), input, k), Core.reads(List.append(&2, Core.Tree, c1, mrest), f, List.append(&2, Core.Sym, Core.rhsOf(g, n1), gamma), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(List.append(&2, Core.Tree, c1, mrest), f, v, input, k), Core.rhsOf(f, Nat.add(size, n1)), List.append(&2, Core.Sym, Core.rhsOf(g, n1), gamma), f_rhs_new(g, p, y, gamma, dead, n1, bn)), rkids)
      +wn = {Core.width(Core.Node{Nat.add(size, n1), List.append(&2, Core.Tree, c1, mrest)}) : Nat}
      Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, Nat.add(size, n1), id), Core.needOk(need, wn)), Core.reads(List.append(&2, Core.Tree, c1, mrest), f, Core.rhsOf(f, Nat.add(size, n1)), input, k)), Core.reads(mts, f, rest, input, Nat.add(k, wn)),
        Lemma.and_true_intro(Bool.and(Core.lhsIs(f, Nat.add(size, n1), id), Core.needOk(need, wn)), Core.reads(List.append(&2, Core.Tree, c1, mrest), f, Core.rhsOf(f, Nat.add(size, n1)), input, k),
          Lemma.and_true_intro(Core.lhsIs(f, Nat.add(size, n1), id), Core.needOk(need, wn), lid, nk2), rkids2),
        iht2)

# One node: kept (not p), or spliced (p).
def node_reads(isP: Bool, +g: +List<Core.Production>, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +dead: Nat,
  +q: Nat, +id: Nat, +need: Core.Need, +ch: +List<Core.Tree>, +mch: +List<Core.Tree>, +mts: +List<Core.Tree>, +rest: +List<Core.Sym>, +input: +List<Nat>, +k: Nat,
  +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>},
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool},
  +ndy: {Nat.is_eq(dead, y) == False{} : Bool},
  +eq: {Nat.is_eq(q, p) == isP : Bool},
  +lh: {Core.lhsIs(g, q, id) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +ihc: {Core.reads(mch, C.inlined(g, p, y, gamma, dead), Core.rhsOf(g, q), input, k) == True{} : Bool},
  +iht: {Core.reads(mts, C.inlined(g, p, y, gamma, dead), rest, input, Nat.add(k, Core.width(Core.Node{q, ch}))) == True{} : Bool},
  +lv: {Core.leaves(mch) == Core.leaves(ch) : +List<Nat>})
  -> {Core.reads(splice(isP, q, mch, List.length(&2, Core.Production, g)) <> mts, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{id, need} <> rest, input, k) == True{} : Bool}:
  match isP:
    case False{}:
      +f = {C.inlined(g, p, y, gamma, dead) : +List<Core.Production>}
      +bq = lhs_bound(g, q, id, lh)
      +lf = Equal.trans(Bool, Core.lhsIs(f, q, id), Core.lhsIs(g, q, id), True{}, f_lhs_old(g, p, y, gamma, dead, q, id, bq, eq), lh)
      +ew = width_eq(q, q, mch, ch, lv)
      +nk2 = Equal.trans(Bool, Core.needOk(need, Core.width(Core.Node{q, mch})), Core.needOk(need, Core.width(Core.Node{q, ch})), True{},
        Equal.cong(Nat, Bool, v => Core.needOk(need, v), Core.width(Core.Node{q, mch}), Core.width(Core.Node{q, ch}), ew), nk)
      +rc = Equal.trans(Bool, Core.reads(mch, f, Core.rhsOf(f, q), input, k), Core.reads(mch, f, Core.rhsOf(g, q), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(mch, f, v, input, k), Core.rhsOf(f, q), Core.rhsOf(g, q), f_rhs_old(g, p, y, gamma, dead, q, bq)), ihc)
      +rt = Equal.trans(Bool, Core.reads(mts, f, rest, input, Nat.add(k, Core.width(Core.Node{q, mch}))), Core.reads(mts, f, rest, input, Nat.add(k, Core.width(Core.Node{q, ch}))), True{},
        Equal.cong(Nat, Bool, v => Core.reads(mts, f, rest, input, Nat.add(k, v)), Core.width(Core.Node{q, mch}), Core.width(Core.Node{q, ch}), ew), iht)
      +wm = {Core.width(Core.Node{q, mch}) : Nat}
      Lemma.and_true_intro(Bool.and(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, wm)), Core.reads(mch, f, Core.rhsOf(f, q), input, k)), Core.reads(mts, f, rest, input, Nat.add(k, wm)),
        Lemma.and_true_intro(Bool.and(Core.lhsIs(f, q, id), Core.needOk(need, wm)), Core.reads(mch, f, Core.rhsOf(f, q), input, k),
          Lemma.and_true_intro(Core.lhsIs(f, q, id), Core.needOk(need, wm), lf, nk2), rc),
        rt)
    case True{}:
      +ep = Lemma.nat_eq_sound(q, p, eq)
      +rq = Equal.trans(+List<Core.Sym>, Core.rhsOf(g, q), Core.rhsOf(g, p), Core.Nonterminal{y, Core.Anything{}} <> gamma, Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(g, v), q, p, ep), hp)
      +hm = Equal.trans(Bool, Core.reads(mch, C.inlined(g, p, y, gamma, dead), Core.Nonterminal{y, Core.Anything{}} <> gamma, input, k), Core.reads(mch, C.inlined(g, p, y, gamma, dead), Core.rhsOf(g, q), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(mch, C.inlined(g, p, y, gamma, dead), v, input, k), Core.Nonterminal{y, Core.Anything{}} <> gamma, Core.rhsOf(g, q), Equal.sym(+List<Core.Sym>, Core.rhsOf(g, q), Core.Nonterminal{y, Core.Anything{}} <> gamma, rq)), ihc)
      +lp = Equal.trans(Bool, Core.lhsIs(g, p, id), Core.lhsIs(g, q, id), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, v, id), p, q, Equal.sym(Nat, q, p, ep)), lh)
      head_reads(mch, g, p, y, gamma, dead, q, id, need, ch, mts, rest, input, k, nx, ndx, ndy, hm, lhs_at_eq(g, p, id, lp), nk, lv, iht)

# THE MAPPED FOREST READS WHAT THE FOREST READ, in F.
law map_reads:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +input: +List<Nat>
  for +k: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  for +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool}
  for +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool}
  for +ndy: {Nat.is_eq(dead, y) == False{} : Bool}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  {Core.reads(mapF(f, p, List.length(&2, Core.Production, g)), C.inlined(g, p, y, gamma, dead), items, input, k) == True{} : Bool}

def map_reads(f, items, g, p, y, gamma, dead, input, k, hp, nx, ndx, ndy, r):
  match f items:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+z, +zr}:
      Empty.absurd({Core.reads([], C.inlined(g, p, y, gamma, dead), z <> zr, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd({Core.reads(Core.Leaf{a} <> mapF(ts, p, List.length(&2, Core.Production, g)), C.inlined(g, p, y, gamma, dead), [], input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      Empty.absurd({Core.reads(Core.Leaf{a} <> mapF(ts, p, List.length(&2, Core.Production, g)), C.inlined(g, p, y, gamma, dead), Core.Nonterminal{x, need} <> rest, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+tt}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, tt), more, r)
      +mt = {mapF(ts, p, List.length(&2, Core.Production, g)) : +List<Core.Tree>}
      Lemma.and_true_intro(Nat.is_eq(a, tt), Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(mt, C.inlined(g, p, y, gamma, dead), rest, input, 1n+k)), Lemma.and_true_left(Nat.is_eq(a, tt), more, r),
        Lemma.and_true_intro(Core.tokIs(Core.tokAt(input, k), a), Core.reads(mt, C.inlined(g, p, y, gamma, dead), rest, input, 1n+k), Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k), r2),
          map_reads(ts, rest, g, p, y, gamma, dead, input, 1n+k, hp, nx, ndx, ndy, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k), r2))))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({Core.reads(splice(Nat.is_eq(q, p), q, mapF(ch, p, List.length(&2, Core.Production, g)), List.length(&2, Core.Production, g)) <> mapF(ts, p, List.length(&2, Core.Production, g)), C.inlined(g, p, y, gamma, dead), [], input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +rest}:
      Empty.absurd({Core.reads(splice(Nat.is_eq(q, p), q, mapF(ch, p, List.length(&2, Core.Production, g)), List.length(&2, Core.Production, g)) <> mapF(ts, p, List.length(&2, Core.Production, g)), C.inlined(g, p, y, gamma, dead), Core.Terminal{tt} <> rest, input, k) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok = Lemma.and_true_left(own, Core.reads(ts, g, rest, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, rest, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +size = {List.length(&2, Core.Production, g) : Nat}
      node_reads(Nat.is_eq(q, p), g, p, y, gamma, dead, q, id, need, ch, mapF(ch, p, size), mapF(ts, p, size), rest, input, k, hp, nx, ndx, ndy, {==},
        Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2), Lemma.and_true_right_side(Core.lhsIs(g, q, id), Core.needOk(need, w), o2),
        map_reads(ch, Core.rhsOf(g, q), g, p, y, gamma, dead, input, k, hp, nx, ndx, ndy, rc),
        map_reads(ts, rest, g, p, y, gamma, dead, input, Nat.add(k, w), hp, nx, ndx, ndy, rt),
        map_leaves(ch, p, size))

# ======== RULES IN THE MAP ========

def howEq(a: C.How, b: C.How) -> Bool:
  match a b:
    case C.Same{} C.Same{}:
      True{}
    case C.Same{} C.AtStart{}:
      False{}
    case C.Same{} C.Through{}:
      False{}
    case C.Same{} C.Joined{a2, b2}:
      False{}
    case C.Same{} C.Rooted{a2, b2}:
      False{}
    case C.Same{} C.RootedHead{a2, b2}:
      False{}
    case C.AtStart{} C.Same{}:
      False{}
    case C.AtStart{} C.AtStart{}:
      True{}
    case C.AtStart{} C.Through{}:
      False{}
    case C.AtStart{} C.Joined{a2, b2}:
      False{}
    case C.AtStart{} C.Rooted{a2, b2}:
      False{}
    case C.AtStart{} C.RootedHead{a2, b2}:
      False{}
    case C.Through{} C.Same{}:
      False{}
    case C.Through{} C.AtStart{}:
      False{}
    case C.Through{} C.Through{}:
      True{}
    case C.Through{} C.Joined{a2, b2}:
      False{}
    case C.Through{} C.Rooted{a2, b2}:
      False{}
    case C.Through{} C.RootedHead{a2, b2}:
      False{}
    case C.Joined{a1, b1} C.Same{}:
      False{}
    case C.Joined{a1, b1} C.AtStart{}:
      False{}
    case C.Joined{a1, b1} C.Through{}:
      False{}
    case C.Joined{a1, b1} C.Joined{a2, b2}:
      Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2))
    case C.Joined{a1, b1} C.Rooted{a2, b2}:
      False{}
    case C.Joined{a1, b1} C.RootedHead{a2, b2}:
      False{}
    case C.Rooted{a1, b1} C.Same{}:
      False{}
    case C.Rooted{a1, b1} C.AtStart{}:
      False{}
    case C.Rooted{a1, b1} C.Through{}:
      False{}
    case C.Rooted{a1, b1} C.Joined{a2, b2}:
      False{}
    case C.Rooted{a1, b1} C.Rooted{a2, b2}:
      Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2))
    case C.Rooted{a1, b1} C.RootedHead{a2, b2}:
      False{}
    case C.RootedHead{a1, b1} C.Same{}:
      False{}
    case C.RootedHead{a1, b1} C.AtStart{}:
      False{}
    case C.RootedHead{a1, b1} C.Through{}:
      False{}
    case C.RootedHead{a1, b1} C.Joined{a2, b2}:
      False{}
    case C.RootedHead{a1, b1} C.Rooted{a2, b2}:
      False{}
    case C.RootedHead{a1, b1} C.RootedHead{a2, b2}:
      Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2))

def ruleEq(a: C.Rule, b: C.Rule) -> Bool:
  match a b:
    case C.Rule{p1, d1, q1, e1, h1} C.Rule{p2, d2, q2, e2, h2}:
      Bool.and(Nat.is_eq(p1, p2), Bool.and(Nat.is_eq(d1, d2), Bool.and(Nat.is_eq(q1, q2), Bool.and(Nat.is_eq(e1, e2), howEq(h1, h2)))))

def ruleIn(+r: C.Rule, rules: +List<C.Rule>) -> Bool:
  match rules:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Bool.or(ruleEq(r, h), ruleIn(r, rest))

def rulesWithin(rs: +List<C.Rule>, +rules: +List<C.Rule>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      Bool.and(ruleIn(r, rules), rulesWithin(rest, rules))

law how_eq_sound:
  for a: C.How
  for b: C.How
  for +e: {howEq(a, b) == True{} : Bool}
  {a == b : C.How}

def how_eq_sound(a, b, e):
  match a b:
    case C.Same{} C.Same{}:
      {==}
    case C.Same{} C.AtStart{}:
      Empty.absurd({C.Same{} == C.AtStart{} : C.How}, Lemma.false_is_not_true(e))
    case C.Same{} C.Through{}:
      Empty.absurd({C.Same{} == C.Through{} : C.How}, Lemma.false_is_not_true(e))
    case C.Same{} C.Joined{+a2, +b2}:
      Empty.absurd({C.Same{} == C.Joined{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Same{} C.Rooted{+a2, +b2}:
      Empty.absurd({C.Same{} == C.Rooted{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Same{} C.RootedHead{+a2, +b2}:
      Empty.absurd({C.Same{} == C.RootedHead{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.AtStart{} C.Same{}:
      Empty.absurd({C.AtStart{} == C.Same{} : C.How}, Lemma.false_is_not_true(e))
    case C.AtStart{} C.AtStart{}:
      {==}
    case C.AtStart{} C.Through{}:
      Empty.absurd({C.AtStart{} == C.Through{} : C.How}, Lemma.false_is_not_true(e))
    case C.AtStart{} C.Joined{+a2, +b2}:
      Empty.absurd({C.AtStart{} == C.Joined{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.AtStart{} C.Rooted{+a2, +b2}:
      Empty.absurd({C.AtStart{} == C.Rooted{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.AtStart{} C.RootedHead{+a2, +b2}:
      Empty.absurd({C.AtStart{} == C.RootedHead{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Through{} C.Same{}:
      Empty.absurd({C.Through{} == C.Same{} : C.How}, Lemma.false_is_not_true(e))
    case C.Through{} C.AtStart{}:
      Empty.absurd({C.Through{} == C.AtStart{} : C.How}, Lemma.false_is_not_true(e))
    case C.Through{} C.Through{}:
      {==}
    case C.Through{} C.Joined{+a2, +b2}:
      Empty.absurd({C.Through{} == C.Joined{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Through{} C.Rooted{+a2, +b2}:
      Empty.absurd({C.Through{} == C.Rooted{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Through{} C.RootedHead{+a2, +b2}:
      Empty.absurd({C.Through{} == C.RootedHead{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Joined{+a1, +b1} C.Same{}:
      Empty.absurd({C.Joined{a1, b1} == C.Same{} : C.How}, Lemma.false_is_not_true(e))
    case C.Joined{+a1, +b1} C.AtStart{}:
      Empty.absurd({C.Joined{a1, b1} == C.AtStart{} : C.How}, Lemma.false_is_not_true(e))
    case C.Joined{+a1, +b1} C.Through{}:
      Empty.absurd({C.Joined{a1, b1} == C.Through{} : C.How}, Lemma.false_is_not_true(e))
    case C.Joined{+a1, +b1} C.Joined{+a2, +b2}:
      +ea = Lemma.nat_eq_sound(a1, a2, Lemma.and_true_left(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      +eb = Lemma.nat_eq_sound(b1, b2, Lemma.and_true_right_side(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      %Equal.sym(Nat, a1, a2, ea) : {C.Joined{_, b1} == C.Joined{a2, b2} : C.How}
      %Equal.sym(Nat, b1, b2, eb) : {C.Joined{a2, _} == C.Joined{a2, b2} : C.How}
      {==}
    case C.Joined{+a1, +b1} C.Rooted{+a2, +b2}:
      Empty.absurd({C.Joined{a1, b1} == C.Rooted{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Joined{+a1, +b1} C.RootedHead{+a2, +b2}:
      Empty.absurd({C.Joined{a1, b1} == C.RootedHead{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Rooted{+a1, +b1} C.Same{}:
      Empty.absurd({C.Rooted{a1, b1} == C.Same{} : C.How}, Lemma.false_is_not_true(e))
    case C.Rooted{+a1, +b1} C.AtStart{}:
      Empty.absurd({C.Rooted{a1, b1} == C.AtStart{} : C.How}, Lemma.false_is_not_true(e))
    case C.Rooted{+a1, +b1} C.Through{}:
      Empty.absurd({C.Rooted{a1, b1} == C.Through{} : C.How}, Lemma.false_is_not_true(e))
    case C.Rooted{+a1, +b1} C.Joined{+a2, +b2}:
      Empty.absurd({C.Rooted{a1, b1} == C.Joined{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.Rooted{+a1, +b1} C.Rooted{+a2, +b2}:
      +ea = Lemma.nat_eq_sound(a1, a2, Lemma.and_true_left(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      +eb = Lemma.nat_eq_sound(b1, b2, Lemma.and_true_right_side(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      %Equal.sym(Nat, a1, a2, ea) : {C.Rooted{_, b1} == C.Rooted{a2, b2} : C.How}
      %Equal.sym(Nat, b1, b2, eb) : {C.Rooted{a2, _} == C.Rooted{a2, b2} : C.How}
      {==}
    case C.Rooted{+a1, +b1} C.RootedHead{+a2, +b2}:
      Empty.absurd({C.Rooted{a1, b1} == C.RootedHead{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.Same{}:
      Empty.absurd({C.RootedHead{a1, b1} == C.Same{} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.AtStart{}:
      Empty.absurd({C.RootedHead{a1, b1} == C.AtStart{} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.Through{}:
      Empty.absurd({C.RootedHead{a1, b1} == C.Through{} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.Joined{+a2, +b2}:
      Empty.absurd({C.RootedHead{a1, b1} == C.Joined{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.Rooted{+a2, +b2}:
      Empty.absurd({C.RootedHead{a1, b1} == C.Rooted{a2, b2} : C.How}, Lemma.false_is_not_true(e))
    case C.RootedHead{+a1, +b1} C.RootedHead{+a2, +b2}:
      +ea = Lemma.nat_eq_sound(a1, a2, Lemma.and_true_left(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      +eb = Lemma.nat_eq_sound(b1, b2, Lemma.and_true_right_side(Nat.is_eq(a1, a2), Nat.is_eq(b1, b2), e))
      %Equal.sym(Nat, a1, a2, ea) : {C.RootedHead{_, b1} == C.RootedHead{a2, b2} : C.How}
      %Equal.sym(Nat, b1, b2, eb) : {C.RootedHead{a2, _} == C.RootedHead{a2, b2} : C.How}
      {==}

law how_eq_refl:
  for a: C.How
  {howEq(a, a) == True{} : Bool}

def how_eq_refl(a):
  match a:
    case C.Same{}:
      {==}
    case C.AtStart{}:
      {==}
    case C.Through{}:
      {==}
    case C.Joined{+p0, +d0}:
      Lemma.and_true_intro(Nat.is_eq(p0, p0), Nat.is_eq(d0, d0), Lemma.nat_eq_refl(p0), Lemma.nat_eq_refl(d0))
    case C.Rooted{+p0, +d0}:
      Lemma.and_true_intro(Nat.is_eq(p0, p0), Nat.is_eq(d0, d0), Lemma.nat_eq_refl(p0), Lemma.nat_eq_refl(d0))
    case C.RootedHead{+p0, +d0}:
      Lemma.and_true_intro(Nat.is_eq(p0, p0), Nat.is_eq(d0, d0), Lemma.nat_eq_refl(p0), Lemma.nat_eq_refl(d0))

law rule_eq_refl:
  for r: C.Rule
  {ruleEq(r, r) == True{} : Bool}

def rule_eq_refl(r):
  match r:
    case C.Rule{+p0, +d0, +q0, +e0, +h0}:
      Lemma.and_true_intro(Nat.is_eq(p0, p0), Bool.and(Nat.is_eq(d0, d0), Bool.and(Nat.is_eq(q0, q0), Bool.and(Nat.is_eq(e0, e0), howEq(h0, h0)))), Lemma.nat_eq_refl(p0),
        Lemma.and_true_intro(Nat.is_eq(d0, d0), Bool.and(Nat.is_eq(q0, q0), Bool.and(Nat.is_eq(e0, e0), howEq(h0, h0))), Lemma.nat_eq_refl(d0),
          Lemma.and_true_intro(Nat.is_eq(q0, q0), Bool.and(Nat.is_eq(e0, e0), howEq(h0, h0)), Lemma.nat_eq_refl(q0),
            Lemma.and_true_intro(Nat.is_eq(e0, e0), howEq(h0, h0), Lemma.nat_eq_refl(e0), how_eq_refl(h0)))))

law rule_eq_sound:
  for a: C.Rule
  for b: C.Rule
  for +e: {ruleEq(a, b) == True{} : Bool}
  {a == b : C.Rule}

def rule_eq_sound(a, b, e):
  match a b:
    case C.Rule{+p1, +d1, +q1, +e1, +h1} C.Rule{+p2, +d2, +q2, +e2, +h2}:
      +r1 = {Bool.and(Nat.is_eq(d1, d2), Bool.and(Nat.is_eq(q1, q2), Bool.and(Nat.is_eq(e1, e2), howEq(h1, h2)))) : Bool}
      +r2 = {Bool.and(Nat.is_eq(q1, q2), Bool.and(Nat.is_eq(e1, e2), howEq(h1, h2))) : Bool}
      +r3 = {Bool.and(Nat.is_eq(e1, e2), howEq(h1, h2)) : Bool}
      +x1 = Lemma.and_true_right_side(Nat.is_eq(p1, p2), r1, e)
      +x2 = Lemma.and_true_right_side(Nat.is_eq(d1, d2), r2, x1)
      +x3 = Lemma.and_true_right_side(Nat.is_eq(q1, q2), r3, x2)
      +ep = Lemma.nat_eq_sound(p1, p2, Lemma.and_true_left(Nat.is_eq(p1, p2), r1, e))
      +ed = Lemma.nat_eq_sound(d1, d2, Lemma.and_true_left(Nat.is_eq(d1, d2), r2, x1))
      +eq = Lemma.nat_eq_sound(q1, q2, Lemma.and_true_left(Nat.is_eq(q1, q2), r3, x2))
      +ee = Lemma.nat_eq_sound(e1, e2, Lemma.and_true_left(Nat.is_eq(e1, e2), howEq(h1, h2), x3))
      +eh = how_eq_sound(h1, h2, Lemma.and_true_right_side(Nat.is_eq(e1, e2), howEq(h1, h2), x3))
      %Equal.sym(Nat, p1, p2, ep) : {C.Rule{_, d1, q1, e1, h1} == C.Rule{p2, d2, q2, e2, h2} : C.Rule}
      %Equal.sym(Nat, d1, d2, ed) : {C.Rule{p2, _, q1, e1, h1} == C.Rule{p2, d2, q2, e2, h2} : C.Rule}
      %Equal.sym(Nat, q1, q2, eq) : {C.Rule{p2, d2, _, e1, h1} == C.Rule{p2, d2, q2, e2, h2} : C.Rule}
      %Equal.sym(Nat, e1, e2, ee) : {C.Rule{p2, d2, q2, _, h1} == C.Rule{p2, d2, q2, e2, h2} : C.Rule}
      %Equal.sym(C.How, h1, h2, eh) : {C.Rule{p2, d2, q2, e2, _} == C.Rule{p2, d2, q2, e2, h2} : C.Rule}
      {==}

def rule_in_app_pick(+r: C.Rule, +h: C.Rule, +rest: +List<C.Rule>, +b: +List<C.Rule>,
  c: Either<{ruleEq(r, h) == True{} : Bool}, {ruleIn(r, rest) == True{} : Bool}>,
  later: {ruleIn(r, rest) == True{} : Bool} -> {ruleIn(r, List.append(&2, C.Rule, rest, b)) == True{} : Bool})
  -> {Bool.or(ruleEq(r, h), ruleIn(r, List.append(&2, C.Rule, rest, b))) == True{} : Bool}:
  match c:
    case Inl{e}:
      Lemma.or_true_left_intro(ruleEq(r, h), ruleIn(r, List.append(&2, C.Rule, rest, b)), e)
    case Inr{m}:
      Lemma.or_true_right_intro(ruleEq(r, h), ruleIn(r, List.append(&2, C.Rule, rest, b)), later(m))

law rule_in_app_left:
  for a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +r: C.Rule
  for m: {ruleIn(r, a) == True{} : Bool}
  {ruleIn(r, List.append(&2, C.Rule, a, b)) == True{} : Bool}

def rule_in_app_left(a, b, r, m):
  match a:
    case Nil{}:
      Empty.absurd({ruleIn(r, b) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+h, +rest}:
      rule_in_app_pick(r, h, rest, b, Lemma.or_true_cases(ruleEq(r, h), ruleIn(r, rest), m), later => rule_in_app_left(rest, b, r, later))

law rule_in_app_right:
  for a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +r: C.Rule
  for m: {ruleIn(r, b) == True{} : Bool}
  {ruleIn(r, List.append(&2, C.Rule, a, b)) == True{} : Bool}

def rule_in_app_right(a, b, r, m):
  match a:
    case Nil{}:
      m
    case Con{+h, +rest}:
      Lemma.or_true_right_intro(ruleEq(r, h), ruleIn(r, List.append(&2, C.Rule, rest, b)), rule_in_app_right(rest, b, r, m))

law within_app_left:
  for rs: +List<C.Rule>
  for +a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +h: {rulesWithin(rs, a) == True{} : Bool}
  {rulesWithin(rs, List.append(&2, C.Rule, a, b)) == True{} : Bool}

def within_app_left(rs, a, b, h):
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Lemma.and_true_intro(ruleIn(r, List.append(&2, C.Rule, a, b)), rulesWithin(rest, List.append(&2, C.Rule, a, b)),
        rule_in_app_left(a, b, r, Lemma.and_true_left(ruleIn(r, a), rulesWithin(rest, a), h)),
        within_app_left(rest, a, b, Lemma.and_true_right_side(ruleIn(r, a), rulesWithin(rest, a), h)))

law within_app_right:
  for rs: +List<C.Rule>
  for +a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +h: {rulesWithin(rs, b) == True{} : Bool}
  {rulesWithin(rs, List.append(&2, C.Rule, a, b)) == True{} : Bool}

def within_app_right(rs, a, b, h):
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Lemma.and_true_intro(ruleIn(r, List.append(&2, C.Rule, a, b)), rulesWithin(rest, List.append(&2, C.Rule, a, b)),
        rule_in_app_right(a, b, r, Lemma.and_true_left(ruleIn(r, b), rulesWithin(rest, b), h)),
        within_app_right(rest, a, b, Lemma.and_true_right_side(ruleIn(r, b), rulesWithin(rest, b), h)))

law within_cons:
  for rs: +List<C.Rule>
  for +y: C.Rule
  for +set: +List<C.Rule>
  for +h: {rulesWithin(rs, set) == True{} : Bool}
  {rulesWithin(rs, y <> set) == True{} : Bool}

def within_cons(rs, y, set, h):
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Lemma.and_true_intro(Bool.or(ruleEq(r, y), ruleIn(r, set)), rulesWithin(rest, y <> set),
        Lemma.or_true_right_intro(ruleEq(r, y), ruleIn(r, set), Lemma.and_true_left(ruleIn(r, set), rulesWithin(rest, set), h)),
        within_cons(rest, y, set, Lemma.and_true_right_side(ruleIn(r, set), rulesWithin(rest, set), h)))

law within_refl:
  for rs: +List<C.Rule>
  {rulesWithin(rs, rs) == True{} : Bool}

def within_refl(rs):
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Lemma.and_true_intro(Bool.or(ruleEq(r, r), ruleIn(r, rest)), rulesWithin(rest, r <> rest),
        Lemma.or_true_left_intro(ruleEq(r, r), ruleIn(r, rest), rule_eq_refl(r)),
        within_cons(rest, r, rest, within_refl(rest)))

def within_pick(+r: C.Rule, +h: C.Rule, +rest: +List<C.Rule>, +rules: +List<C.Rule>,
  c: Either<{ruleEq(r, h) == True{} : Bool}, {ruleIn(r, rest) == True{} : Bool}>,
  +here: {ruleIn(h, rules) == True{} : Bool},
  later: {ruleIn(r, rest) == True{} : Bool} -> {ruleIn(r, rules) == True{} : Bool}) -> {ruleIn(r, rules) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(C.Rule, r, h, rule_eq_sound(r, h, e)) : {ruleIn(_, rules) == True{} : Bool}
      here
    case Inr{m}:
      later(m)

def within_member(rs: +List<C.Rule>, +rules: +List<C.Rule>, +r: C.Rule,
  +all: {rulesWithin(rs, rules) == True{} : Bool}, +m: {ruleIn(r, rs) == True{} : Bool}) -> {ruleIn(r, rules) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd({ruleIn(r, rules) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+h, +rest}:
      within_pick(r, h, rest, rules, Lemma.or_true_cases(ruleEq(r, h), ruleIn(r, rest), m),
        Lemma.and_true_left(ruleIn(h, rules), rulesWithin(rest, rules), all),
        later => within_member(rest, rules, r, Lemma.and_true_right_side(ruleIn(h, rules), rulesWithin(rest, rules), all), later))

# ======== A RULE IN THE MAP FIRES IN THE LIFT ========

def ruleP(r: C.Rule) -> Nat:
  match r:
    case C.Rule{+p0, d0, q0, e0, h0}:
      p0

def ruleD(r: C.Rule) -> Nat:
  match r:
    case C.Rule{p0, +d0, q0, e0, h0}:
      d0

def ruleQ(r: C.Rule) -> Nat:
  match r:
    case C.Rule{p0, d0, +q0, e0, h0}:
      q0

def ruleE(r: C.Rule) -> Nat:
  match r:
    case C.Rule{p0, d0, q0, +e0, h0}:
      e0

def ruleH(r: C.Rule) -> C.How:
  match r:
    case C.Rule{p0, d0, q0, e0, +h0}:
      h0

def fire_if_on(b: Bool, +e: {b == True{} : Bool}, +how: C.How, +q: Nat, +ed: Nat, +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>)
  -> {C.fireIf(b, how, q, ed, i, k, j, set) == C.fire(how, q, ed, i, k, j, set) : +List<Core.Bsr>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({C.fireIf(False{}, how, q, ed, i, k, j, set) == C.fire(how, q, ed, i, k, j, set) : +List<Core.Bsr>}, Lemma.false_is_not_true(e))

def fire_pick(+n: Nat, +d: Nat, +q: Nat, +ed: Nat, +how: C.How, +rp: Nat, +rd: Nat, +rq: Nat, +re: Nat, +rhow: C.How, +rest: +List<C.Rule>,
  +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>,
  c: Either<{ruleEq(C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}) == True{} : Bool}, {ruleIn(C.Rule{n, d, q, ed, how}, rest) == True{} : Bool}>,
  later: {ruleIn(C.Rule{n, d, q, ed, how}, rest) == True{} : Bool} -> {Core.allIn(C.fire(how, q, ed, i, k, j, set), C.byRules(rest, n, d, i, k, j, set)) == True{} : Bool})
  -> {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(rp, n), Nat.is_eq(rd, d)), rhow, rq, re, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}:
  match c:
    case Inl{e}:
      +er = rule_eq_sound(C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, e)
      +ep = Equal.cong(C.Rule, Nat, r => ruleP(r), C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, er)
      +edd = Equal.cong(C.Rule, Nat, r => ruleD(r), C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, er)
      +eq = Equal.cong(C.Rule, Nat, r => ruleQ(r), C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, er)
      +ee = Equal.cong(C.Rule, Nat, r => ruleE(r), C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, er)
      +eh = Equal.cong(C.Rule, C.How, r => ruleH(r), C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}, er)
      %ep : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(_, n), Nat.is_eq(rd, d)), rhow, rq, re, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      %edd : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(n, n), Nat.is_eq(_, d)), rhow, rq, re, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      %eq : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(n, n), Nat.is_eq(d, d)), rhow, _, re, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      %ee : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(n, n), Nat.is_eq(d, d)), rhow, q, _, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      %eh : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, C.fireIf(Bool.and(Nat.is_eq(n, n), Nat.is_eq(d, d)), _, q, ed, i, k, j, set), C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      +on = fire_if_on(Bool.and(Nat.is_eq(n, n), Nat.is_eq(d, d)), Lemma.and_true_intro(Nat.is_eq(n, n), Nat.is_eq(d, d), Lemma.nat_eq_refl(n), Lemma.nat_eq_refl(d)), how, q, ed, i, k, j, set)
      %Equal.sym(+List<Core.Bsr>, C.fireIf(Bool.and(Nat.is_eq(n, n), Nat.is_eq(d, d)), how, q, ed, i, k, j, set), C.fire(how, q, ed, i, k, j, set), on) : {Core.allIn(C.fire(how, q, ed, i, k, j, set), List.append(&2, Core.Bsr, _, C.byRules(rest, n, d, i, k, j, set))) == True{} : Bool}
      PC.all_in_weaken_left(C.fire(how, q, ed, i, k, j, set), C.fire(how, q, ed, i, k, j, set), C.byRules(rest, n, d, i, k, j, set), PL.all_in_refl(C.fire(how, q, ed, i, k, j, set)))
    case Inr{m}:
      PC.all_in_weaken_right(C.fire(how, q, ed, i, k, j, set), C.fireIf(Bool.and(Nat.is_eq(rp, n), Nat.is_eq(rd, d)), rhow, rq, re, i, k, j, set), C.byRules(rest, n, d, i, k, j, set), later(m))

# A rule of the map fires for a step of F at its production and dot.
law fire_found:
  for rules: +List<C.Rule>
  for +n: Nat
  for +d: Nat
  for +q: Nat
  for +ed: Nat
  for +how: C.How
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +set: +List<Core.Bsr>
  for m: {ruleIn(C.Rule{n, d, q, ed, how}, rules) == True{} : Bool}
  {Core.allIn(C.fire(how, q, ed, i, k, j, set), C.byRules(rules, n, d, i, k, j, set)) == True{} : Bool}

def fire_found(rules, n, d, q, ed, how, i, k, j, set, m):
  match rules:
    case Nil{}:
      Empty.absurd({Core.allIn(C.fire(how, q, ed, i, k, j, set), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{C.Rule{+rp, +rd, +rq, +re, +rhow}, +rest}:
      fire_pick(n, d, q, ed, how, rp, rd, rq, re, rhow, rest, i, k, j, set,
        Lemma.or_true_cases(ruleEq(C.Rule{n, d, q, ed, how}, C.Rule{rp, rd, rq, re, rhow}), ruleIn(C.Rule{n, d, q, ed, how}, rest), m),
        later => fire_found(rest, n, d, q, ed, how, i, k, j, set, later))

# A production at size + q is a new one.
law below_new:
  for size: Nat
  for +q: Nat
  {C.below(Nat.add(size, q), size) == False{} : Bool}

def below_new(size, q):
  match size:
    case 0n:
      {==}
    case 1n+s:
      below_new(s, q)

def age_new(+n: Nat, +size: Nat, +rules: +List<C.Rule>, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>,
  +hn: {C.below(n, size) == False{} : Bool})
  -> {C.liftStep(C.StepMap{size, rules}, Core.Bsr{n, d, i, k, j}, set) == C.byRules(rules, n, d, i, k, j, set) : +List<Core.Bsr>}:
  Equal.cong(Bool, +List<Core.Bsr>, b => C.stepByAge(b, Core.Bsr{n, d, i, k, j}, rules, set), C.below(n, size), False{}, hn)

# A step of F in the set at a new production, with a rule for it: what the rule makes is in the lift.
law fired_in_lift:
  for +size: Nat
  for +rules: +List<C.Rule>
  for +n: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +set: +List<Core.Bsr>
  for +q: Nat
  for +ed: Nat
  for +how: C.How
  for +hx: {Core.member(Core.Bsr{n, d, i, k, j}, set) == True{} : Bool}
  for +hr: {ruleIn(C.Rule{n, d, q, ed, how}, rules) == True{} : Bool}
  for +hn: {C.below(n, size) == False{} : Bool}
  {Core.allIn(C.fire(how, q, ed, i, k, j, set), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def fired_in_lift(size, rules, n, d, i, k, j, set, q, ed, how, hx, hr, hn):
  +m = {C.StepMap{size, rules} : C.StepMap}
  +a1 = fire_found(rules, n, d, q, ed, how, i, k, j, set, hr)
  +a2 = Equal.trans(Bool, Core.allIn(C.fire(how, q, ed, i, k, j, set), C.liftStep(m, Core.Bsr{n, d, i, k, j}, set)), Core.allIn(C.fire(how, q, ed, i, k, j, set), C.byRules(rules, n, d, i, k, j, set)), True{},
    Equal.cong(+List<Core.Bsr>, Bool, v => Core.allIn(C.fire(how, q, ed, i, k, j, set), v), C.liftStep(m, Core.Bsr{n, d, i, k, j}, set), C.byRules(rules, n, d, i, k, j, set), age_new(n, size, rules, d, i, k, j, set, hn)), a1)
  PC.all_in_trans(C.fire(how, q, ed, i, k, j, set), C.liftStep(m, Core.Bsr{n, d, i, k, j}, set), C.lift(m, set), a2, PC.lift_member(set, m, Core.Bsr{n, d, i, k, j}, set, hx))

# ======== OLD STEPS STAND FOR THEMSELVES ========

def allOld(xs: +List<Core.Bsr>, +size: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Core.Bsr{+q, d, i, k, j}, rest}:
      Bool.and(C.below(q, size), allOld(rest, size))

# A step of an old production that is in the set is in the lift: it stands for itself.
law old_in_lift:
  for +size: Nat
  for +rules: +List<C.Rule>
  for +q: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +set: +List<Core.Bsr>
  for +hb: {C.below(q, size) == True{} : Bool}
  for +hx: {Core.member(Core.Bsr{q, d, i, k, j}, set) == True{} : Bool}
  {Core.member(Core.Bsr{q, d, i, k, j}, C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def old_in_lift(size, rules, q, d, i, k, j, set, hb, hx):
  +m = {C.StepMap{size, rules} : C.StepMap}
  +x = {Core.Bsr{q, d, i, k, j} : Core.Bsr}
  +a = PC.lift_member(set, m, x, set, hx)
  +e = Equal.cong(Bool, +List<Core.Bsr>, b => C.stepByAge(b, x, rules, set), C.below(q, size), True{}, hb)
  +a2 = Equal.trans(Bool, Core.allIn([x], C.lift(m, set)), Core.allIn(C.liftStep(m, x, set), C.lift(m, set)), True{},
    Equal.cong(+List<Core.Bsr>, Bool, v => Core.allIn(v, C.lift(m, set)), [x], C.liftStep(m, x, set), Equal.sym(+List<Core.Bsr>, C.liftStep(m, x, set), [x], e)), a)
  Lemma.and_true_left(Core.member(x, C.lift(m, set)), True{}, a2)

# Old steps in the set are in the lift.
law old_all_in_lift:
  for xs: +List<Core.Bsr>
  for +size: Nat
  for +rules: +List<C.Rule>
  for +set: +List<Core.Bsr>
  for +ho: {allOld(xs, size) == True{} : Bool}
  for +hs: {Core.allIn(xs, set) == True{} : Bool}
  {Core.allIn(xs, C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def old_all_in_lift(xs, size, rules, set, ho, hs):
  match xs:
    case Nil{}:
      {==}
    case Con{Core.Bsr{+q, +d, +i, +k, +j}, +rest}:
      +x = {Core.Bsr{q, d, i, k, j} : Core.Bsr}
      Lemma.and_true_intro(Core.member(x, C.lift(C.StepMap{size, rules}, set)), Core.allIn(rest, C.lift(C.StepMap{size, rules}, set)),
        old_in_lift(size, rules, q, d, i, k, j, set, Lemma.and_true_left(C.below(q, size), allOld(rest, size), ho), Lemma.and_true_left(Core.member(x, set), Core.allIn(rest, set), hs)),
        old_all_in_lift(rest, size, rules, set, Lemma.and_true_right_side(C.below(q, size), allOld(rest, size), ho), Lemma.and_true_right_side(Core.member(x, set), Core.allIn(rest, set), hs)))

law own_old:
  for +q: Nat
  for ch: +List<Core.Tree>
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +size: Nat
  for +hb: {C.below(q, size) == True{} : Bool}
  {allOld(Core.own(q, ch, d, i, k), size) == True{} : Bool}

def own_old(q, ch, d, i, k, size, hb):
  match ch d:
    case Nil{} 0n:
      Lemma.and_true_intro(C.below(q, size), True{}, hb, {==})
    case Nil{} 1n+dd:
      {==}
    case Con{+t, +rest} _:
      Lemma.and_true_intro(C.below(q, size), allOld(Core.own(q, rest, 1n+d, i, Nat.add(k, Core.width(t))), size), hb,
        own_old(q, rest, 1n+d, i, Nat.add(k, Core.width(t)), size, hb))


# ======== THE BLOCK'S RULES ========

# The rules of the new production for a production t of y (numbered q0 + t) are in the block's.
law block_rules_at:
  for gs: +List<Core.Production>
  for +y: Nat
  for +p: Nat
  for +c: Nat
  for +size: Nat
  for +q0: Nat
  for t: Nat
  for +hl: {Core.lhsIs(gs, t, y) == True{} : Bool}
  {rulesWithin(C.inlineRules(Nat.add(size, Nat.add(q0, t)), Nat.add(q0, t), p, List.length(&2, Core.Sym, Core.rhsOf(gs, t)), c), C.inlineBlockRules(gs, y, p, c, size, q0)) == True{} : Bool}

def block_rules_at(gs, y, p, c, size, q0, t, hl):
  match gs t:
    case Nil{} _:
      Empty.absurd({rulesWithin(C.inlineRules(Nat.add(size, Nat.add(q0, t)), Nat.add(q0, t), p, 0n, c), []) == True{} : Bool}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      %Equal.sym(Nat, Nat.add(q0, 0n), q0, Lemma.add_zero_right(q0)) : {rulesWithin(C.inlineRules(Nat.add(size, _), _, p, List.length(&2, Core.Sym, rhs), c), C.inlineBlockRules(Core.Production{lhs, rhs} <> rest, y, p, c, size, q0)) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(lhs, y), True{}, hl) : {rulesWithin(C.inlineRules(Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c), List.append(&2, C.Rule, C.rulesIf(_, Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c), C.inlineBlockRules(rest, y, p, c, size, 1n+q0))) == True{} : Bool}
      within_app_left(C.inlineRules(Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c), C.inlineRules(Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c), C.inlineBlockRules(rest, y, p, c, size, 1n+q0),
        within_refl(C.inlineRules(Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c)))
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+tt):
      +ih = block_rules_at(rest, y, p, c, size, 1n+q0, tt, hl)
      %Equal.sym(Nat, Nat.add(q0, 1n+tt), 1n+Nat.add(q0, tt), Lemma.add_succ_right(q0, tt)) : {rulesWithin(C.inlineRules(Nat.add(size, _), _, p, List.length(&2, Core.Sym, Core.rhsOf(rest, tt)), c), C.inlineBlockRules(Core.Production{lhs, rhs} <> rest, y, p, c, size, q0)) == True{} : Bool}
      within_app_right(C.inlineRules(Nat.add(size, 1n+Nat.add(q0, tt)), 1n+Nat.add(q0, tt), p, List.length(&2, Core.Sym, Core.rhsOf(rest, tt)), c),
        C.rulesIf(Nat.is_eq(lhs, y), Nat.add(size, q0), q0, p, List.length(&2, Core.Sym, rhs), c), C.inlineBlockRules(rest, y, p, c, size, 1n+q0), ih)

# ======== WIDTHS AND OWN STEPS UNDER THE MAP ========

law splice_width:
  for isP: Bool
  for +q: Nat
  for +mch: +List<Core.Tree>
  for +size: Nat
  {Core.width(splice(isP, q, mch, size)) == Core.width(Core.Node{q, mch}) : Nat}

def splice_width(isP, q, mch, size):
  Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([splice(isP, q, mch, size)]), List.append(&2, Nat, Core.leaves(mch), []), splice_leaves(isP, q, mch, size, []))

# A mapped node has the width of the node.
law head_width:
  for +q: Nat
  for +ch: +List<Core.Tree>
  for +p: Nat
  for +size: Nat
  {Core.width(splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size)) == Core.width(Core.Node{q, ch}) : Nat}

def head_width(q, ch, p, size):
  Equal.trans(Nat, Core.width(splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size)), Core.width(Core.Node{q, mapF(ch, p, size)}), Core.width(Core.Node{q, ch}),
    splice_width(Nat.is_eq(q, p), q, mapF(ch, p, size), size), width_eq(q, q, mapF(ch, p, size), ch, map_leaves(ch, p, size)))

law map_length:
  for f: +List<Core.Tree>
  for +p: Nat
  for +size: Nat
  {List.length(&2, Core.Tree, mapF(f, p, size)) == List.length(&2, Core.Tree, f) : Nat}

def map_length(f, p, size):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +ts}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Tree, mapF(ts, p, size)), List.length(&2, Core.Tree, ts), map_length(ts, p, size))
    case Con{Core.Node{+q, +ch}, +ts}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Core.Tree, mapF(ts, p, size)), List.length(&2, Core.Tree, ts), map_length(ts, p, size))

# A node's own steps do not change when its children are mapped.
law own_map:
  for +q: Nat
  for ch: +List<Core.Tree>
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +p: Nat
  for +size: Nat
  {Core.own(q, mapF(ch, p, size), d, i, k) == Core.own(q, ch, d, i, k) : +List<Core.Bsr>}

def own_map(q, ch, d, i, k, p, size):
  match ch:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +ts}:
      +far = {Nat.add(k, Core.width(Core.Leaf{a})) : Nat}
      Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, far} <> v, Core.own(q, mapF(ts, p, size), 1n+d, i, far), Core.own(q, ts, 1n+d, i, far), own_map(q, ts, 1n+d, i, far, p, size))
    case Con{Core.Node{+q2, +c2}, +ts}:
      +h = {splice(Nat.is_eq(q2, p), q2, mapF(c2, p, size), size) : Core.Tree}
      +wh = {Core.width(h) : Nat}
      +wn = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width(q2, c2, p, size)
      Equal.trans(+List<Core.Bsr>, Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> Core.own(q, mapF(ts, p, size), 1n+d, i, Nat.add(k, wh)),
        Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, wh)),
        Core.Bsr{q, 1n+d, i, k, Nat.add(k, wn)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, wn)),
        Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, Nat.add(k, wh)} <> v, Core.own(q, mapF(ts, p, size), 1n+d, i, Nat.add(k, wh)), Core.own(q, ts, 1n+d, i, Nat.add(k, wh)), own_map(q, ts, 1n+d, i, Nat.add(k, wh), p, size)),
        Equal.cong(Nat, +List<Core.Bsr>, v => Core.Bsr{q, 1n+d, i, k, Nat.add(k, v)} <> Core.own(q, ts, 1n+d, i, Nat.add(k, v)), wh, wn, ew))

# ======== STEPS OF APPENDED FORESTS ========

law steps_app_left:
  for a: +List<Core.Tree>
  for +b: +List<Core.Tree>
  for +k: Nat
  for +set: +List<Core.Bsr>
  for +h: {Core.allIn(Core.steps(List.append(&2, Core.Tree, a, b), k), set) == True{} : Bool}
  {Core.allIn(Core.steps(a, k), set) == True{} : Bool}

def steps_app_left(a, b, k, set, h):
  match a:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+x}, +ts}:
      steps_app_left(ts, b, 1n+k, set, h)
    case Con{Core.Node{+q, +ch}, +ts}:
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      +o = {Core.own(q, ch, 0n, k, k) : +List<Core.Bsr>}
      +rest = {List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(List.append(&2, Core.Tree, ts, b), far)) : +List<Core.Bsr>}
      +h1 = PP.in_app_left(o, rest, set, h)
      +h2 = PP.in_app_right(o, rest, set, h)
      +h3 = PP.in_app_left(Core.steps(ch, k), Core.steps(List.append(&2, Core.Tree, ts, b), far), set, h2)
      +h4 = PP.in_app_right(Core.steps(ch, k), Core.steps(List.append(&2, Core.Tree, ts, b), far), set, h2)
      G.all_in_app(o, List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, far)), set, h1,
        G.all_in_app(Core.steps(ch, k), Core.steps(ts, far), set, h3, steps_app_left(ts, b, far, set, h4)))

law steps_app_right:
  for a: +List<Core.Tree>
  for +b: +List<Core.Tree>
  for +k: Nat
  for +set: +List<Core.Bsr>
  for +h: {Core.allIn(Core.steps(List.append(&2, Core.Tree, a, b), k), set) == True{} : Bool}
  {Core.allIn(Core.steps(b, G.endOf(a, k)), set) == True{} : Bool}

def steps_app_right(a, b, k, set, h):
  match a:
    case Nil{}:
      h
    case Con{Core.Leaf{+x}, +ts}:
      steps_app_right(ts, b, 1n+k, set, h)
    case Con{Core.Node{+q, +ch}, +ts}:
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      +o = {Core.own(q, ch, 0n, k, k) : +List<Core.Bsr>}
      +rest = {List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(List.append(&2, Core.Tree, ts, b), far)) : +List<Core.Bsr>}
      +h2 = PP.in_app_right(o, rest, set, h)
      +h4 = PP.in_app_right(Core.steps(ch, k), Core.steps(List.append(&2, Core.Tree, ts, b), far), set, h2)
      steps_app_right(ts, b, far, set, h4)

# ======== THE SPLICED NODE'S OWN STEPS ========

# One F step at a new production with a Same rule: the G step, with the G child's width.
def same_in_lift(+size: Nat, +rules: +List<C.Rule>, +n: Nat, +dd: Nat, +k: Nat, +kk: Nat, +wF: Nat, +wG: Nat, +set: +List<Core.Bsr>, +q: Nat, +ed: Nat,
  +hx: {Core.member(Core.Bsr{n, dd, k, kk, Nat.add(kk, wF)}, set) == True{} : Bool},
  +hr: {ruleIn(C.Rule{n, dd, q, ed, C.Same{}}, rules) == True{} : Bool},
  +hn: {C.below(n, size) == False{} : Bool},
  +ew: {wF == wG : Nat}) -> {Core.member(Core.Bsr{q, ed, k, kk, Nat.add(kk, wG)}, C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}:
  +a = fired_in_lift(size, rules, n, dd, k, kk, Nat.add(kk, wF), set, q, ed, C.Same{}, hx, hr, hn)
  +b = Lemma.and_true_left(Core.member(Core.Bsr{q, ed, k, kk, Nat.add(kk, wF)}, C.lift(C.StepMap{size, rules}, set)), True{}, a)
  Equal.trans(Bool, Core.member(Core.Bsr{q, ed, k, kk, Nat.add(kk, wG)}, C.lift(C.StepMap{size, rules}, set)), Core.member(Core.Bsr{q, ed, k, kk, Nat.add(kk, wF)}, C.lift(C.StepMap{size, rules}, set)), True{},
    Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{q, ed, k, kk, Nat.add(kk, v)}, C.lift(C.StepMap{size, rules}, set)), wG, wF, Equal.sym(Nat, wF, wG, ew)), b)

# One F step at a new production with a Through rule: the slot after the inlined nonterminal.
def thr_in_lift(+size: Nat, +rules: +List<C.Rule>, +n: Nat, +dd: Nat, +k: Nat, +kk: Nat, +j: Nat, +set: +List<Core.Bsr>, +q: Nat, +ed: Nat,
  +hx: {Core.member(Core.Bsr{n, dd, k, kk, j}, set) == True{} : Bool},
  +hr: {ruleIn(C.Rule{n, dd, q, ed, C.Through{}}, rules) == True{} : Bool},
  +hn: {C.below(n, size) == False{} : Bool}) -> {Core.member(Core.Bsr{q, ed, k, k, j}, C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}:
  +a = fired_in_lift(size, rules, n, dd, k, kk, j, set, q, ed, C.Through{}, hx, hr, hn)
  Lemma.and_true_left(Core.member(Core.Bsr{q, ed, k, k, j}, C.lift(C.StepMap{size, rules}, set)), True{}, a)

def leaf_width(+a: Nat, +kk: Nat) -> {1n+kk == Nat.add(kk, Core.width(Core.Leaf{a})) : Nat}:
  Equal.sym(Nat, Nat.add(kk, 1n), 1n+kk, Lemma.add_one_right(kk))

def is_cons(xs: +List<Core.Tree>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      True{}

# Along the children of the inlined node of q (dots d+1 …), and at the last one the slot after it.
law walk_head:
  for xs: +List<Core.Tree>
  for +more: +List<Core.Tree>
  for +qy: Nat
  for +n: Nat
  for +p: Nat
  for +size: Nat
  for +rules: +List<C.Rule>
  for +d: Nat
  for +k: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +hn: {C.below(n, size) == False{} : Bool}
  for +ne: {is_cons(xs) == True{} : Bool}
  for +hs: {Core.allIn(Core.own(n, List.append(&2, Core.Tree, mapF(xs, p, size), more), d, k, kk), set) == True{} : Bool}
  for +hsame: {rulesWithin(C.shifted(List.length(&2, Core.Tree, xs), n, d, qy, d, C.Same{}), rules) == True{} : Bool}
  for +hthr: {ruleIn(C.Rule{n, Nat.add(d, List.length(&2, Core.Tree, xs)), p, 1n, C.Through{}}, rules) == True{} : Bool}
  {Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, xs, d, k, kk), [Core.Bsr{p, 1n, k, k, G.endOf(xs, kk)}]), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def walk_head(xs, more, qy, n, p, size, rules, d, k, kk, set, hn, ne, hs, hsame, hthr):
  match xs:
    case Nil{}:
      Empty.absurd({Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, [], d, k, kk), [Core.Bsr{p, 1n, k, k, kk}]), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}, Lemma.false_is_not_true(ne))
    case Con{Core.Leaf{+a}, Nil{}}:
      +w = {Core.width(Core.Leaf{a}) : Nat}
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(n, more, 1n+d, k, Nat.add(kk, w)), set), hs)
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), True{}, hsame)
      +ht = Equal.trans(Bool, ruleIn(C.Rule{n, 1n+d, p, 1n, C.Through{}}, rules), ruleIn(C.Rule{n, Nat.add(d, 1n), p, 1n, C.Through{}}, rules), True{},
        Equal.cong(Nat, Bool, v => ruleIn(C.Rule{n, v, p, 1n, C.Through{}}, rules), 1n+d, Nat.add(d, 1n), Equal.sym(Nat, Nat.add(d, 1n), 1n+d, Lemma.add_one_right(d))), hthr)
      +m1 = same_in_lift(size, rules, n, 1n+d, k, kk, w, w, set, qy, 1n+d, hx, hr, hn, {==})
      +m2 = thr_in_lift(size, rules, n, 1n+d, k, kk, Nat.add(kk, w), set, p, 1n, hx, ht, hn)
      +m3 = Equal.trans(Bool, Core.member(Core.Bsr{p, 1n, k, k, 1n+kk}, lift), Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, w)}, lift), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{p, 1n, k, k, v}, lift), 1n+kk, Nat.add(kk, w), leaf_width(a, kk)), m2)
      Lemma.and_true_intro(Core.member(Core.Bsr{qy, 1n+d, k, kk, Nat.add(kk, w)}, lift), Bool.and(Core.member(Core.Bsr{p, 1n, k, k, 1n+kk}, lift), True{}), m1,
        Lemma.and_true_intro(Core.member(Core.Bsr{p, 1n, k, k, 1n+kk}, lift), True{}, m3, {==}))
    case Con{Core.Node{+q2, +c2}, Nil{}}:
      +h = {splice(Nat.is_eq(q2, p), q2, mapF(c2, p, size), size) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width(q2, c2, p, size)
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, wF)}, set), Core.allIn(Core.own(n, more, 1n+d, k, Nat.add(kk, wF)), set), hs)
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), True{}, hsame)
      +ht = Equal.trans(Bool, ruleIn(C.Rule{n, 1n+d, p, 1n, C.Through{}}, rules), ruleIn(C.Rule{n, Nat.add(d, 1n), p, 1n, C.Through{}}, rules), True{},
        Equal.cong(Nat, Bool, v => ruleIn(C.Rule{n, v, p, 1n, C.Through{}}, rules), 1n+d, Nat.add(d, 1n), Equal.sym(Nat, Nat.add(d, 1n), 1n+d, Lemma.add_one_right(d))), hthr)
      +m1 = same_in_lift(size, rules, n, 1n+d, k, kk, wF, wG, set, qy, 1n+d, hx, hr, hn, ew)
      +m2 = thr_in_lift(size, rules, n, 1n+d, k, kk, Nat.add(kk, wF), set, p, 1n, hx, ht, hn)
      +m3 = Equal.trans(Bool, Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, wG)}, lift), Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, wF)}, lift), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, v)}, lift), wG, wF, Equal.sym(Nat, wF, wG, ew)), m2)
      Lemma.and_true_intro(Core.member(Core.Bsr{qy, 1n+d, k, kk, Nat.add(kk, wG)}, lift), Bool.and(Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, wG)}, lift), True{}), m1,
        Lemma.and_true_intro(Core.member(Core.Bsr{p, 1n, k, k, Nat.add(kk, wG)}, lift), True{}, m3, {==}))
    case Con{Core.Leaf{+a}, Con{+t2, +r2}}:
      +w = {Core.width(Core.Leaf{a}) : Nat}
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +rest = {t2 <> r2 : +List<Core.Tree>}
      +own2 = {Core.own(n, List.append(&2, Core.Tree, mapF(rest, p, size), more), 1n+d, k, Nat.add(kk, w)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, w)}, set), Core.allIn(own2, set), hs)
      +hs2 = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, w)}, set), Core.allIn(own2, set), hs)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, rest), n, 1n+d, qy, 1n+d, C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +L = {List.length(&2, Core.Tree, rest) : Nat}
      +hthr2 = Equal.trans(Bool, ruleIn(C.Rule{n, Nat.add(1n+d, L), p, 1n, C.Through{}}, rules), ruleIn(C.Rule{n, Nat.add(d, 1n+L), p, 1n, C.Through{}}, rules), True{},
        Equal.cong(Nat, Bool, v => ruleIn(C.Rule{n, v, p, 1n, C.Through{}}, rules), Nat.add(1n+d, L), Nat.add(d, 1n+L), Equal.sym(Nat, Nat.add(d, 1n+L), 1n+Nat.add(d, L), Lemma.add_succ_right(d, L))), hthr)
      +m1 = same_in_lift(size, rules, n, 1n+d, k, kk, w, w, set, qy, 1n+d, hx, hr, hn, {==})
      +ih = walk_head(rest, more, qy, n, p, size, rules, 1n+d, k, Nat.add(kk, w), set, hn, {==}, hs2, hsame2, hthr2)
      +ih2 = Equal.trans(Bool, Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, rest, 1n+d, k, Nat.add(kk, w)), [Core.Bsr{p, 1n, k, k, G.endOf(rest, 1n+kk)}]), lift),
        Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, rest, 1n+d, k, Nat.add(kk, w)), [Core.Bsr{p, 1n, k, k, G.endOf(rest, Nat.add(kk, w))}]), lift), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, rest, 1n+d, k, Nat.add(kk, w)), [Core.Bsr{p, 1n, k, k, G.endOf(rest, v)}]), lift), 1n+kk, Nat.add(kk, w), leaf_width(a, kk)), ih)
      Lemma.and_true_intro(Core.member(Core.Bsr{qy, 1n+d, k, kk, Nat.add(kk, w)}, lift), Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, rest, 1n+d, k, Nat.add(kk, w)), [Core.Bsr{p, 1n, k, k, G.endOf(rest, 1n+kk)}]), lift), m1, ih2)
    case Con{Core.Node{+q2, +c2}, Con{+t2, +r2}}:
      +h = {splice(Nat.is_eq(q2, p), q2, mapF(c2, p, size), size) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width(q2, c2, p, size)
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +rest = {t2 <> r2 : +List<Core.Tree>}
      +ownF = {Core.own(n, List.append(&2, Core.Tree, mapF(rest, p, size), more), 1n+d, k, Nat.add(kk, wF)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, wF)}, set), Core.allIn(ownF, set), hs)
      +hsF = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+d, k, kk, Nat.add(kk, wF)}, set), Core.allIn(ownF, set), hs)
      +hs2 = Equal.trans(Bool, Core.allIn(Core.own(n, List.append(&2, Core.Tree, mapF(rest, p, size), more), 1n+d, k, Nat.add(kk, wG)), set), Core.allIn(ownF, set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, List.append(&2, Core.Tree, mapF(rest, p, size), more), 1n+d, k, Nat.add(kk, v)), set), wG, wF, Equal.sym(Nat, wF, wG, ew)), hsF)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, rest), n, 1n+d, qy, 1n+d, C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(ruleIn(C.Rule{n, 1n+d, qy, 1n+d, C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +L = {List.length(&2, Core.Tree, rest) : Nat}
      +hthr2 = Equal.trans(Bool, ruleIn(C.Rule{n, Nat.add(1n+d, L), p, 1n, C.Through{}}, rules), ruleIn(C.Rule{n, Nat.add(d, 1n+L), p, 1n, C.Through{}}, rules), True{},
        Equal.cong(Nat, Bool, v => ruleIn(C.Rule{n, v, p, 1n, C.Through{}}, rules), Nat.add(1n+d, L), Nat.add(d, 1n+L), Equal.sym(Nat, Nat.add(d, 1n+L), 1n+Nat.add(d, L), Lemma.add_succ_right(d, L))), hthr)
      +m1 = same_in_lift(size, rules, n, 1n+d, k, kk, wF, wG, set, qy, 1n+d, hx, hr, hn, ew)
      +ih = walk_head(rest, more, qy, n, p, size, rules, 1n+d, k, Nat.add(kk, wG), set, hn, {==}, hs2, hsame2, hthr2)
      Lemma.and_true_intro(Core.member(Core.Bsr{qy, 1n+d, k, kk, Nat.add(kk, wG)}, lift), Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, rest, 1n+d, k, Nat.add(kk, wG)), [Core.Bsr{p, 1n, k, k, G.endOf(rest, Nat.add(kk, wG))}]), lift), m1, ih)

# Along p's other children (dots t0+2 … of p), from F's dots from+1 ….
law walk_tail:
  for xs: +List<Core.Tree>
  for +q: Nat
  for +n: Nat
  for +p: Nat
  for +size: Nat
  for +rules: +List<C.Rule>
  for +from: Nat
  for +t0: Nat
  for +k: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +hn: {C.below(n, size) == False{} : Bool}
  for +hs: {Core.allIn(Core.own(n, mapF(xs, p, size), from, k, kk), set) == True{} : Bool}
  for +hsame: {rulesWithin(C.shifted(List.length(&2, Core.Tree, xs), n, from, q, 1n+t0, C.Same{}), rules) == True{} : Bool}
  {Core.allIn(Core.own(q, xs, 1n+t0, k, kk), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def walk_tail(xs, q, n, p, size, rules, from, t0, k, kk, set, hn, hs, hsame):
  match xs:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +r}:
      +w = {Core.width(Core.Leaf{a}) : Nat}
      +ownF = {Core.own(n, mapF(r, p, size), 1n+from, k, Nat.add(kk, w)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+from, k, kk, Nat.add(kk, w)}, set), Core.allIn(ownF, set), hs)
      +hs2 = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+from, k, kk, Nat.add(kk, w)}, set), Core.allIn(ownF, set), hs)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, r), n, 1n+from, q, 1n+(1n+t0), C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+from, q, 1n+(1n+t0), C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(ruleIn(C.Rule{n, 1n+from, q, 1n+(1n+t0), C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, w)}, C.lift(C.StepMap{size, rules}, set)), Core.allIn(Core.own(q, r, 1n+(1n+t0), k, Nat.add(kk, w)), C.lift(C.StepMap{size, rules}, set)),
        same_in_lift(size, rules, n, 1n+from, k, kk, w, w, set, q, 1n+(1n+t0), hx, hr, hn, {==}),
        walk_tail(r, q, n, p, size, rules, 1n+from, 1n+t0, k, Nat.add(kk, w), set, hn, hs2, hsame2))
    case Con{Core.Node{+q2, +c2}, +r}:
      +h = {splice(Nat.is_eq(q2, p), q2, mapF(c2, p, size), size) : Core.Tree}
      +wF = {Core.width(h) : Nat}
      +wG = {Core.width(Core.Node{q2, c2}) : Nat}
      +ew = head_width(q2, c2, p, size)
      +ownF = {Core.own(n, mapF(r, p, size), 1n+from, k, Nat.add(kk, wF)) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n+from, k, kk, Nat.add(kk, wF)}, set), Core.allIn(ownF, set), hs)
      +hsF = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+from, k, kk, Nat.add(kk, wF)}, set), Core.allIn(ownF, set), hs)
      +hs2 = Equal.trans(Bool, Core.allIn(Core.own(n, mapF(r, p, size), 1n+from, k, Nat.add(kk, wG)), set), Core.allIn(ownF, set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, mapF(r, p, size), 1n+from, k, Nat.add(kk, v)), set), wG, wF, Equal.sym(Nat, wF, wG, ew)), hsF)
      +sh2 = {C.shifted(List.length(&2, Core.Tree, r), n, 1n+from, q, 1n+(1n+t0), C.Same{}) : +List<C.Rule>}
      +hr = Lemma.and_true_left(ruleIn(C.Rule{n, 1n+from, q, 1n+(1n+t0), C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      +hsame2 = Lemma.and_true_right_side(ruleIn(C.Rule{n, 1n+from, q, 1n+(1n+t0), C.Same{}}, rules), rulesWithin(sh2, rules), hsame)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 1n+(1n+t0), k, kk, Nat.add(kk, wG)}, C.lift(C.StepMap{size, rules}, set)), Core.allIn(Core.own(q, r, 1n+(1n+t0), k, Nat.add(kk, wG)), C.lift(C.StepMap{size, rules}, set)),
        same_in_lift(size, rules, n, 1n+from, k, kk, wF, wG, set, q, 1n+(1n+t0), hx, hr, hn, ew),
        walk_tail(r, q, n, p, size, rules, 1n+from, 1n+t0, k, Nat.add(kk, wG), set, hn, hs2, hsame2))

# The own steps of a node for the children after the first part a.
law own_suffix:
  for a: +List<Core.Tree>
  for +b: +List<Core.Tree>
  for +n: Nat
  for +d: Nat
  for +i: Nat
  for +kk: Nat
  for +set: +List<Core.Bsr>
  for +h: {Core.allIn(Core.own(n, List.append(&2, Core.Tree, a, b), d, i, kk), set) == True{} : Bool}
  {Core.allIn(Core.own(n, b, Nat.add(d, List.length(&2, Core.Tree, a)), i, G.endOf(a, kk)), set) == True{} : Bool}

def own_suffix(a, b, n, d, i, kk, set, h):
  match a:
    case Nil{}:
      Equal.trans(Bool, Core.allIn(Core.own(n, b, Nat.add(d, 0n), i, kk), set), Core.allIn(Core.own(n, b, d, i, kk), set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, b, v, i, kk), set), Nat.add(d, 0n), d, Lemma.add_zero_right(d)), h)
    case Con{Core.Leaf{+x}, +r}:
      +w = {Core.width(Core.Leaf{x}) : Nat}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +h2 = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(n, List.append(&2, Core.Tree, r, b), 1n+d, i, Nat.add(kk, w)), set), h)
      +ih = own_suffix(r, b, n, 1n+d, i, Nat.add(kk, w), set, h2)
      +e1 = Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, b, v, i, G.endOf(r, 1n+kk)), set), Nat.add(d, 1n+L), Nat.add(1n+d, L), Lemma.add_succ_right(d, L))
      +e2 = Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, b, Nat.add(1n+d, L), i, G.endOf(r, v)), set), 1n+kk, Nat.add(kk, w), leaf_width(x, kk))
      Equal.trans(Bool, Core.allIn(Core.own(n, b, Nat.add(d, 1n+L), i, G.endOf(r, 1n+kk)), set), Core.allIn(Core.own(n, b, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), set), True{}, e1,
        Equal.trans(Bool, Core.allIn(Core.own(n, b, Nat.add(1n+d, L), i, G.endOf(r, 1n+kk)), set), Core.allIn(Core.own(n, b, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), set), True{}, e2, ih))
    case Con{Core.Node{+q2, +c2}, +r}:
      +w = {Core.width(Core.Node{q2, c2}) : Nat}
      +L = {List.length(&2, Core.Tree, r) : Nat}
      +h2 = Lemma.and_true_right_side(Core.member(Core.Bsr{n, 1n+d, i, kk, Nat.add(kk, w)}, set), Core.allIn(Core.own(n, List.append(&2, Core.Tree, r, b), 1n+d, i, Nat.add(kk, w)), set), h)
      +ih = own_suffix(r, b, n, 1n+d, i, Nat.add(kk, w), set, h2)
      Equal.trans(Bool, Core.allIn(Core.own(n, b, Nat.add(d, 1n+L), i, G.endOf(r, Nat.add(kk, w))), set), Core.allIn(Core.own(n, b, Nat.add(1n+d, L), i, G.endOf(r, Nat.add(kk, w))), set), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(n, b, v, i, G.endOf(r, Nat.add(kk, w))), set), Nat.add(d, 1n+L), Nat.add(1n+d, L), Lemma.add_succ_right(d, L)), ih)

law within_split_left:
  for a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +rules: +List<C.Rule>
  for +h: {rulesWithin(List.append(&2, C.Rule, a, b), rules) == True{} : Bool}
  {rulesWithin(a, rules) == True{} : Bool}

def within_split_left(a, b, rules, h):
  match a:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Lemma.and_true_intro(ruleIn(r, rules), rulesWithin(rest, rules), Lemma.and_true_left(ruleIn(r, rules), rulesWithin(List.append(&2, C.Rule, rest, b), rules), h),
        within_split_left(rest, b, rules, Lemma.and_true_right_side(ruleIn(r, rules), rulesWithin(List.append(&2, C.Rule, rest, b), rules), h)))

law within_split_right:
  for a: +List<C.Rule>
  for +b: +List<C.Rule>
  for +rules: +List<C.Rule>
  for +h: {rulesWithin(List.append(&2, C.Rule, a, b), rules) == True{} : Bool}
  {rulesWithin(b, rules) == True{} : Bool}

def within_split_right(a, b, rules, h):
  match a:
    case Nil{}:
      h
    case Con{+r, +rest}:
      within_split_right(rest, b, rules, Lemma.and_true_right_side(ruleIn(r, rules), rulesWithin(List.append(&2, C.Rule, rest, b), rules), h))

# β reads nothing: Y's step and the step after Y, both at the start, from F's first (or only) step.
def nil_head(+size: Nat, +rules: +List<C.Rule>, +qy: Nat, +p: Nat, +rch: +List<Core.Tree>, +d: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>,
  +hx: {Core.member(Core.Bsr{Nat.add(size, qy), d, k, k, j}, set) == True{} : Bool},
  +h1: {ruleIn(C.Rule{Nat.add(size, qy), d, qy, 0n, C.AtStart{}}, rules) == True{} : Bool},
  +h2: {ruleIn(C.Rule{Nat.add(size, qy), d, p, 1n, C.AtStart{}}, rules) == True{} : Bool},
  +ht: {Core.allIn(Core.own(p, rch, 1n, k, k), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool})
  -> {Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, [], 0n, k, k), Core.own(p, Core.Node{qy, []} <> rch, 0n, k, k)), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}:
  +n = {Nat.add(size, qy) : Nat}
  +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
  +hn = below_new(size, qy)
  +m1 = Lemma.and_true_left(Core.member(Core.Bsr{qy, 0n, k, k, k}, lift), True{}, fired_in_lift(size, rules, n, d, k, k, j, set, qy, 0n, C.AtStart{}, hx, h1, hn))
  +m2 = Lemma.and_true_left(Core.member(Core.Bsr{p, 1n, k, k, k}, lift), True{}, fired_in_lift(size, rules, n, d, k, k, j, set, p, 1n, C.AtStart{}, hx, h2, hn))
  +at = Lemma.and_true_intro(Core.member(Core.Bsr{qy, 0n, k, k, k}, lift), Bool.and(Core.member(Core.Bsr{p, 1n, k, k, k}, lift), Core.allIn(Core.own(p, rch, 1n, k, k), lift)), m1,
    Lemma.and_true_intro(Core.member(Core.Bsr{p, 1n, k, k, k}, lift), Core.allIn(Core.own(p, rch, 1n, k, k), lift), m2, ht))
  Equal.trans(Bool, Core.allIn(Core.Bsr{qy, 0n, k, k, k} <> (Core.Bsr{p, 1n, k, k, Nat.add(k, 0n)} <> Core.own(p, rch, 1n, k, Nat.add(k, 0n))), lift),
    Core.allIn(Core.Bsr{qy, 0n, k, k, k} <> (Core.Bsr{p, 1n, k, k, k} <> Core.own(p, rch, 1n, k, k)), lift), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.Bsr{qy, 0n, k, k, k} <> (Core.Bsr{p, 1n, k, k, v} <> Core.own(p, rch, 1n, k, v)), lift), Nat.add(k, 0n), k, Lemma.add_zero_right(k)), at)

# The mapped children of Y end where Y's node ends.
law end_map:
  for +chy: +List<Core.Tree>
  for +qy: Nat
  for +p: Nat
  for +size: Nat
  for +k: Nat
  {G.endOf(mapF(chy, p, size), k) == Nat.add(k, Core.width(Core.Node{qy, chy})) : Nat}

def end_map(chy, qy, p, size, k):
  +mchy = {mapF(chy, p, size) : +List<Core.Tree>}
  +e2 = Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves(mchy), Core.leaves(chy), map_leaves(chy, p, size))
  +e3 = Equal.sym(Nat, G.endOf(chy, k), Nat.add(k, List.length(&2, Nat, Core.leaves(chy))), G.end_eq(chy, k))
  Equal.trans(Nat, G.endOf(mchy, k), Nat.add(k, List.length(&2, Nat, Core.leaves(mchy))), Nat.add(k, Core.width(Core.Node{qy, chy})), G.end_eq(mchy, k),
    Equal.trans(Nat, Nat.add(k, List.length(&2, Nat, Core.leaves(mchy))), Nat.add(k, List.length(&2, Nat, Core.leaves(chy))), Nat.add(k, Core.width(Core.Node{qy, chy})), e2,
      Equal.trans(Nat, Nat.add(k, List.length(&2, Nat, Core.leaves(chy))), G.endOf(chy, k), Nat.add(k, Core.width(Core.Node{qy, chy})), e3, G.end_node(qy, chy, k))))

# THE SPLICED NODE'S OWN STEPS, carried back, give the own steps of p's node and of Y's node.
law spliced_own:
  for chy: +List<Core.Tree>
  for +rch: +List<Core.Tree>
  for +qy: Nat
  for +p: Nat
  for +size: Nat
  for +rules: +List<C.Rule>
  for +k: Nat
  for +set: +List<Core.Bsr>
  for +hown: {Core.allIn(Core.own(Nat.add(size, qy), List.append(&2, Core.Tree, mapF(chy, p, size), mapF(rch, p, size)), 0n, k, k), set) == True{} : Bool}
  for +hr: {rulesWithin(C.inlineRules(Nat.add(size, qy), qy, p, List.length(&2, Core.Tree, chy), List.length(&2, Core.Tree, rch)), rules) == True{} : Bool}
  {Core.allIn(List.append(&2, Core.Bsr, Core.own(qy, chy, 0n, k, k), Core.own(p, Core.Node{qy, chy} <> rch, 0n, k, k)), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}

def spliced_own(chy, rch, qy, p, size, rules, k, set, hown, hr):
  match chy rch:
    case Nil{} Nil{}:
      +n = {Nat.add(size, qy) : Nat}
      +r1 = {C.Rule{n, 0n, qy, 0n, C.AtStart{}} : C.Rule}
      +r2 = {C.Rule{n, 0n, p, 1n, C.AtStart{}} : C.Rule}
      +h1 = Lemma.and_true_left(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), True{}), hr)
      +h2 = Lemma.and_true_left(ruleIn(r2, rules), True{}, Lemma.and_true_right_side(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), True{}), hr))
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 0n, k, k, k}, set), True{}, hown)
      nil_head(size, rules, qy, p, [], 0n, k, k, set, hx, h1, h2, {==})
    case Nil{} Con{Core.Leaf{+a}, +r}:
      +n = {Nat.add(size, qy) : Nat}
      +xs = {Core.Leaf{a} <> r : +List<Core.Tree>}
      +r1 = {C.Rule{n, 1n, qy, 0n, C.AtStart{}} : C.Rule}
      +r2 = {C.Rule{n, 1n, p, 1n, C.AtStart{}} : C.Rule}
      +sh = {C.shifted(List.length(&2, Core.Tree, xs), n, 0n, p, 1n, C.Same{}) : +List<C.Rule>}
      +h1 = Lemma.and_true_left(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), rulesWithin(sh, rules)), hr)
      +hr2 = Lemma.and_true_right_side(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), rulesWithin(sh, rules)), hr)
      +h2 = Lemma.and_true_left(ruleIn(r2, rules), rulesWithin(sh, rules), hr2)
      +hsh = Lemma.and_true_right_side(ruleIn(r2, rules), rulesWithin(sh, rules), hr2)
      +j = {Nat.add(k, Core.width(Core.Leaf{a})) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n, k, k, j}, set), Core.allIn(Core.own(n, mapF(r, p, size), 1n, k, j), set), hown)
      nil_head(size, rules, qy, p, xs, 1n, k, j, set, hx, h1, h2, walk_tail(xs, p, n, p, size, rules, 0n, 0n, k, k, set, below_new(size, qy), hown, hsh))
    case Nil{} Con{Core.Node{+q2, +c2}, +r}:
      +n = {Nat.add(size, qy) : Nat}
      +xs = {Core.Node{q2, c2} <> r : +List<Core.Tree>}
      +r1 = {C.Rule{n, 1n, qy, 0n, C.AtStart{}} : C.Rule}
      +r2 = {C.Rule{n, 1n, p, 1n, C.AtStart{}} : C.Rule}
      +sh = {C.shifted(List.length(&2, Core.Tree, xs), n, 0n, p, 1n, C.Same{}) : +List<C.Rule>}
      +h1 = Lemma.and_true_left(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), rulesWithin(sh, rules)), hr)
      +hr2 = Lemma.and_true_right_side(ruleIn(r1, rules), Bool.and(ruleIn(r2, rules), rulesWithin(sh, rules)), hr)
      +h2 = Lemma.and_true_left(ruleIn(r2, rules), rulesWithin(sh, rules), hr2)
      +hsh = Lemma.and_true_right_side(ruleIn(r2, rules), rulesWithin(sh, rules), hr2)
      +j = {Nat.add(k, Core.width(splice(Nat.is_eq(q2, p), q2, mapF(c2, p, size), size))) : Nat}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{n, 1n, k, k, j}, set), Core.allIn(Core.own(n, mapF(r, p, size), 1n, k, j), set), hown)
      nil_head(size, rules, qy, p, xs, 1n, k, j, set, hx, h1, h2, walk_tail(xs, p, n, p, size, rules, 0n, 0n, k, k, set, below_new(size, qy), hown, hsh))
    case Con{+t, +r} _:
      +n = {Nat.add(size, qy) : Nat}
      +hn = below_new(size, qy)
      +chy2 = {t <> r : +List<Core.Tree>}
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +b1 = {1n+List.length(&2, Core.Tree, r) : Nat}
      +c = {List.length(&2, Core.Tree, rch) : Nat}
      +sh1 = {C.shifted(b1, n, 0n, qy, 0n, C.Same{}) : +List<C.Rule>}
      +th = {C.Rule{n, b1, p, 1n, C.Through{}} : C.Rule}
      +sh2 = {C.shifted(c, n, b1, p, 1n, C.Same{}) : +List<C.Rule>}
      +hsame = within_split_left(sh1, th <> sh2, rules, hr)
      +hrest = within_split_right(sh1, th <> sh2, rules, hr)
      +hthr = Lemma.and_true_left(ruleIn(th, rules), rulesWithin(sh2, rules), hrest)
      +htail = Lemma.and_true_right_side(ruleIn(th, rules), rulesWithin(sh2, rules), hrest)
      # along Y's children, and the step after Y
      +wh = walk_head(chy2, mapF(rch, p, size), qy, n, p, size, rules, 0n, k, k, set, hn, {==}, hown, hsame, hthr)
      # along p's others
      +mchy = {mapF(chy2, p, size) : +List<Core.Tree>}
      +suf = own_suffix(mchy, mapF(rch, p, size), n, 0n, k, k, set, hown)
      +hsame2 = Equal.trans(Bool, rulesWithin(C.shifted(c, n, List.length(&2, Core.Tree, mchy), p, 1n, C.Same{}), rules), rulesWithin(sh2, rules), True{},
        Equal.cong(Nat, Bool, v => rulesWithin(C.shifted(c, n, v, p, 1n, C.Same{}), rules), List.length(&2, Core.Tree, mchy), b1, map_length(chy2, p, size)), htail)
      +wt = walk_tail(rch, p, n, p, size, rules, List.length(&2, Core.Tree, mchy), 0n, k, G.endOf(mchy, k), set, hn, suf, hsame2)
      # both end where Y's node does
      +e = {Nat.add(k, Core.width(Core.Node{qy, chy2})) : Nat}
      +x = {Core.Bsr{p, 1n, k, k, e} : Core.Bsr}
      +hB = PP.in_app_left(Core.own(qy, chy2, 0n, k, k), [Core.Bsr{p, 1n, k, k, G.endOf(chy2, k)}], lift, wh)
      +hx1 = Lemma.and_true_left(Core.member(Core.Bsr{p, 1n, k, k, G.endOf(chy2, k)}, lift), True{}, PP.in_app_right(Core.own(qy, chy2, 0n, k, k), [Core.Bsr{p, 1n, k, k, G.endOf(chy2, k)}], lift, wh))
      +hx = Equal.trans(Bool, Core.member(x, lift), Core.member(Core.Bsr{p, 1n, k, k, G.endOf(chy2, k)}, lift), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{p, 1n, k, k, v}, lift), e, G.endOf(chy2, k), Equal.sym(Nat, G.endOf(chy2, k), e, G.end_node(qy, chy2, k))), hx1)
      +ht = Equal.trans(Bool, Core.allIn(Core.own(p, rch, 1n, k, e), lift), Core.allIn(Core.own(p, rch, 1n, k, G.endOf(mchy, k)), lift), True{},
        Equal.cong(Nat, Bool, v => Core.allIn(Core.own(p, rch, 1n, k, v), lift), e, G.endOf(mchy, k), Equal.sym(Nat, G.endOf(mchy, k), e, end_map(chy2, qy, p, size, k))), wt)
      G.all_in_app(Core.own(qy, chy2, 0n, k, k), x <> Core.own(p, rch, 1n, k, e), lift, hB,
        Lemma.and_true_intro(Core.member(x, lift), Core.allIn(Core.own(p, rch, 1n, k, e), lift), hx, ht))

# ======== EVERY STEP OF THE G TREE, CARRIED BACK ========

# What the step proof needs of a G tree, all read off its reads: every node is of an old
# production, and a node of p has as first child a node of Y's production qy ≠ p, whose children
# match qy's right side in number, followed by |γ| others.
def isFalse(b: Bool) -> Bool:
  match b:
    case True{}:
      False{}
    case False{}:
      True{}

law is_false_eq:
  for b: Bool
  for +h: {isFalse(b) == True{} : Bool}
  {b == False{} : Bool}

def is_false_eq(b, h):
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

def headIs(ch: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +c: Nat) -> Bool:
  match ch:
    case Nil{}:
      False{}
    case Con{Core.Leaf{a}, rest}:
      False{}
    case Con{Core.Node{+qy, +chy}, +rch}:
      Bool.and(Core.lhsIs(g, qy, y), Bool.and(isFalse(Nat.is_eq(qy, p)),
        Bool.and(Nat.is_eq(List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy))), Nat.is_eq(List.length(&2, Core.Tree, rch), c))))

def headOk(isP: Bool, +ch: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +c: Nat) -> Bool:
  match isP:
    case False{}:
      True{}
    case True{}:
      headIs(ch, g, p, y, c)

def good(f: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +c: Nat, +size: Nat) -> Bool:
  match f:
    case Nil{}:
      True{}
    case Con{Core.Leaf{a}, ts}:
      good(ts, g, p, y, c, size)
    case Con{Core.Node{+q, +ch}, ts}:
      Bool.and(Bool.and(C.below(q, size), headOk(Nat.is_eq(q, p), ch, g, p, y, c)), Bool.and(good(ch, g, p, y, c, size), good(ts, g, p, y, c, size)))

# A kept node: its own steps are old and stand for themselves.
def kept(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +mch: +List<Core.Tree>, +mts: +List<Core.Tree>, +k: Nat, +size: Nat, +rules: +List<C.Rule>,
  +hb: {C.below(q, size) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, rules}, Core.steps(mch, k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, rules}, Core.steps(mts, Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool},
  +eo: {Core.own(q, mch, 0n, k, k) == Core.own(q, ch, 0n, k, k) : +List<Core.Bsr>},
  +ew: {Core.width(Core.Node{q, mch}) == Core.width(Core.Node{q, ch}) : Nat})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, rules}, Core.steps(Core.Node{q, mch} <> mts, k))) == True{} : Bool}:
  +m = {C.StepMap{size, rules} : C.StepMap}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +wF = {Core.width(Core.Node{q, mch}) : Nat}
  +oF = {Core.own(q, mch, 0n, k, k) : +List<Core.Bsr>}
  +sF = {Core.steps(mch, k) : +List<Core.Bsr>}
  +tF = {Core.steps(mts, Nat.add(k, wF)) : +List<Core.Bsr>}
  +sf = {List.append(&2, Core.Bsr, oF, List.append(&2, Core.Bsr, sF, tF)) : +List<Core.Bsr>}
  +ls = {C.lift(m, sf) : +List<Core.Bsr>}
  +ho = PC.all_in_weaken_left(oF, oF, List.append(&2, Core.Bsr, sF, tF), PL.all_in_refl(oF))
  +ho2 = Equal.trans(Bool, Core.allIn(Core.own(q, ch, 0n, k, k), sf), Core.allIn(oF, sf), True{},
    Equal.cong(+List<Core.Bsr>, Bool, v => Core.allIn(v, sf), Core.own(q, ch, 0n, k, k), oF, Equal.sym(+List<Core.Bsr>, oF, Core.own(q, ch, 0n, k, k), eo)), ho)
  +hA = old_all_in_lift(Core.own(q, ch, 0n, k, k), size, rules, sf, own_old(q, ch, 0n, k, k, size, hb), ho2)
  +hs = PC.all_in_weaken_right(sF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_left(sF, sF, tF, PL.all_in_refl(sF)))
  +hC = PC.all_in_trans(Core.steps(ch, k), C.lift(m, sF), ls, ihc, PC.lift_mono(m, sF, sf, hs))
  +ht = PC.all_in_weaken_right(tF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_right(tF, sF, tF, PL.all_in_refl(tF)))
  +ht2 = Equal.trans(Bool, Core.allIn(Core.steps(mts, Nat.add(k, wG)), sf), Core.allIn(tF, sf), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mts, Nat.add(k, v)), sf), wG, wF, Equal.sym(Nat, wF, wG, ew)), ht)
  +hE = PC.all_in_trans(Core.steps(ts, Nat.add(k, wG)), C.lift(m, Core.steps(mts, Nat.add(k, wG))), ls, iht, PC.lift_mono(m, Core.steps(mts, Nat.add(k, wG)), sf, ht2))
  G.all_in_app(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG))), ls, hA,
    G.all_in_app(Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG)), ls, hC, hE))

# A spliced node: its own steps give p's and Y's; Y's children and p's others are F's children.
def spliced(+p: Nat, +qy: Nat, +chy: +List<Core.Tree>, +rch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +y: Nat, +c: Nat, +size: Nat, +k: Nat,
  +hl: {Core.lhsIs(g, qy, y) == True{} : Bool},
  +hlen: {List.length(&2, Core.Tree, chy) == List.length(&2, Core.Sym, Core.rhsOf(g, qy)) : Nat},
  +hc: {List.length(&2, Core.Tree, rch) == c : Nat},
  +ihy: {Core.allIn(Core.steps(chy, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(chy, p, size), k))) == True{} : Bool},
  +ihr: {Core.allIn(Core.steps(rch, Nat.add(k, Core.width(Core.Node{qy, chy}))), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(rch, p, size), Nat.add(k, Core.width(Core.Node{qy, chy}))))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{p, Core.Node{qy, chy} <> rch}))), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(ts, p, size), Nat.add(k, Core.width(Core.Node{p, Core.Node{qy, chy} <> rch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{p, Core.Node{qy, chy} <> rch} <> ts, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)},
       Core.steps(Core.Node{Nat.add(size, qy), List.append(&2, Core.Tree, mapF(chy, p, size), mapF(rch, p, size))} <> mapF(ts, p, size), k))) == True{} : Bool}:
  +rules = {C.inlineBlockRules(g, y, p, c, size, 0n) : +List<C.Rule>}
  +m = {C.StepMap{size, rules} : C.StepMap}
  +n = {Nat.add(size, qy) : Nat}
  +mchy = {mapF(chy, p, size) : +List<Core.Tree>}
  +mrch = {mapF(rch, p, size) : +List<Core.Tree>}
  +mts = {mapF(ts, p, size) : +List<Core.Tree>}
  +kids = {List.append(&2, Core.Tree, mchy, mrch) : +List<Core.Tree>}
  +ch = {Core.Node{qy, chy} <> rch : +List<Core.Tree>}
  +wY = {Core.width(Core.Node{qy, chy}) : Nat}
  +wG = {Core.width(Core.Node{p, ch}) : Nat}
  +wF = {Core.width(Core.Node{n, kids}) : Nat}
  +oF = {Core.own(n, kids, 0n, k, k) : +List<Core.Bsr>}
  +sF = {Core.steps(kids, k) : +List<Core.Bsr>}
  +tF = {Core.steps(mts, Nat.add(k, wF)) : +List<Core.Bsr>}
  +sf = {List.append(&2, Core.Bsr, oF, List.append(&2, Core.Bsr, sF, tF)) : +List<Core.Bsr>}
  +ls = {C.lift(m, sf) : +List<Core.Bsr>}
  +hown = PC.all_in_weaken_left(oF, oF, List.append(&2, Core.Bsr, sF, tF), PL.all_in_refl(oF))
  +hkids = PC.all_in_weaken_right(sF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_left(sF, sF, tF, PL.all_in_refl(sF)))
  +htF = PC.all_in_weaken_right(tF, oF, List.append(&2, Core.Bsr, sF, tF), PC.all_in_weaken_right(tF, sF, tF, PL.all_in_refl(tF)))
  # the new production's rules, with |β| and |γ| read off the tree
  +br = block_rules_at(g, y, p, c, size, 0n, qy, hl)
  +br1 = Equal.trans(Bool, rulesWithin(C.inlineRules(n, qy, p, List.length(&2, Core.Tree, chy), c), rules), rulesWithin(C.inlineRules(n, qy, p, List.length(&2, Core.Sym, Core.rhsOf(g, qy)), c), rules), True{},
    Equal.cong(Nat, Bool, v => rulesWithin(C.inlineRules(n, qy, p, v, c), rules), List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy)), hlen), br)
  +hr = Equal.trans(Bool, rulesWithin(C.inlineRules(n, qy, p, List.length(&2, Core.Tree, chy), List.length(&2, Core.Tree, rch)), rules), rulesWithin(C.inlineRules(n, qy, p, List.length(&2, Core.Tree, chy), c), rules), True{},
    Equal.cong(Nat, Bool, v => rulesWithin(C.inlineRules(n, qy, p, List.length(&2, Core.Tree, chy), v), rules), List.length(&2, Core.Tree, rch), c, hc), br1)
  # own steps of p's node and of Y's node
  +so = spliced_own(chy, rch, qy, p, size, rules, k, sf, hown, hr)
  +oA = {Core.own(p, ch, 0n, k, k) : +List<Core.Bsr>}
  +oB = {Core.own(qy, chy, 0n, k, k) : +List<Core.Bsr>}
  +hB = PP.in_app_left(oB, oA, ls, so)
  +hA = PP.in_app_right(oB, oA, ls, so)
  # Y's children
  +oC = {Core.steps(chy, k) : +List<Core.Bsr>}
  +hC = PC.all_in_trans(oC, C.lift(m, Core.steps(mchy, k)), ls, ihy, PC.lift_mono(m, Core.steps(mchy, k), sf, steps_app_left(mchy, mrch, k, sf, hkids)))
  # p's others
  +oD = {Core.steps(rch, Nat.add(k, wY)) : +List<Core.Bsr>}
  +s5 = Equal.trans(Bool, Core.allIn(Core.steps(mrch, Nat.add(k, wY)), sf), Core.allIn(Core.steps(mrch, G.endOf(mchy, k)), sf), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mrch, v), sf), Nat.add(k, wY), G.endOf(mchy, k), Equal.sym(Nat, G.endOf(mchy, k), Nat.add(k, wY), end_map(chy, qy, p, size, k))),
    steps_app_right(mchy, mrch, k, sf, hkids))
  +hD = PC.all_in_trans(oD, C.lift(m, Core.steps(mrch, Nat.add(k, wY))), ls, ihr, PC.lift_mono(m, Core.steps(mrch, Nat.add(k, wY)), sf, s5))
  # what follows the node
  +lv = Equal.trans(+List<Nat>, Core.leaves(kids), List.append(&2, Nat, Core.leaves(mchy), Core.leaves(mrch)), List.append(&2, Nat, Core.leaves(chy), Core.leaves(rch)), leaves_app(mchy, mrch),
    Equal.trans(+List<Nat>, List.append(&2, Nat, Core.leaves(mchy), Core.leaves(mrch)), List.append(&2, Nat, Core.leaves(chy), Core.leaves(mrch)), List.append(&2, Nat, Core.leaves(chy), Core.leaves(rch)),
      Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, v, Core.leaves(mrch)), Core.leaves(mchy), Core.leaves(chy), map_leaves(chy, p, size)),
      Equal.cong(+List<Nat>, +List<Nat>, v => List.append(&2, Nat, Core.leaves(chy), v), Core.leaves(mrch), Core.leaves(rch), map_leaves(rch, p, size))))
  +ew = width_eq(n, p, kids, ch, lv)
  +oE = {Core.steps(ts, Nat.add(k, wG)) : +List<Core.Bsr>}
  +htF2 = Equal.trans(Bool, Core.allIn(Core.steps(mts, Nat.add(k, wG)), sf), Core.allIn(tF, sf), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mts, Nat.add(k, v)), sf), wG, wF, Equal.sym(Nat, wF, wG, ew)), htF)
  +hE = PC.all_in_trans(oE, C.lift(m, Core.steps(mts, Nat.add(k, wG))), ls, iht, PC.lift_mono(m, Core.steps(mts, Nat.add(k, wG)), sf, htF2))
  G.all_in_app(oA, List.append(&2, Core.Bsr, List.append(&2, Core.Bsr, oB, List.append(&2, Core.Bsr, oC, oD)), oE), ls, hA,
    G.all_in_app(List.append(&2, Core.Bsr, oB, List.append(&2, Core.Bsr, oC, oD)), oE, ls,
      G.all_in_app(oB, List.append(&2, Core.Bsr, oC, oD), ls, hB, G.all_in_app(oC, oD, ls, hC, hD)), hE))

# A node whose first child is not a node: it cannot be of p, so it is kept.
def node_a(isP: Bool, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +c: Nat, +size: Nat, +k: Nat,
  +hh: {headIs(ch, g, p, y, c) == False{} : Bool},
  +ho: {headOk(isP, ch, g, p, y, c) == True{} : Bool},
  +hb: {C.below(q, size) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(ch, p, size), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(ts, p, size), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(splice(isP, q, mapF(ch, p, size), size) <> mapF(ts, p, size), k))) == True{} : Bool}:
  match isP:
    case False{}:
      kept(q, ch, ts, mapF(ch, p, size), mapF(ts, p, size), k, size, C.inlineBlockRules(g, y, p, c, size, 0n), hb, ihc, iht,
        own_map(q, ch, 0n, k, k, p, size), width_eq(q, q, mapF(ch, p, size), ch, map_leaves(ch, p, size)))
    case True{}:
      Empty.absurd({Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(splice(True{}, q, mapF(ch, p, size), size) <> mapF(ts, p, size), k))) == True{} : Bool},
        Lemma.false_is_not_true(Equal.trans(Bool, False{}, headIs(ch, g, p, y, c), True{}, Equal.sym(Bool, headIs(ch, g, p, y, c), False{}, hh), ho)))

# A node whose first child is a node: kept, or (of p) spliced.
def node_b(isP: Bool, +q: Nat, +qy: Nat, +chy: +List<Core.Tree>, +rch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +c: Nat, +size: Nat, +k: Nat,
  +eq: {Nat.is_eq(q, p) == isP : Bool},
  +ho: {headOk(isP, Core.Node{qy, chy} <> rch, g, p, y, c) == True{} : Bool},
  +hb: {C.below(q, size) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(Core.Node{qy, chy} <> rch, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(Core.Node{qy, chy} <> rch, p, size), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, Core.Node{qy, chy} <> rch}))), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(ts, p, size), Nat.add(k, Core.width(Core.Node{q, Core.Node{qy, chy} <> rch}))))) == True{} : Bool},
  +ihy: {Core.allIn(Core.steps(chy, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(chy, p, size), k))) == True{} : Bool},
  +ihr: {Core.allIn(Core.steps(rch, Nat.add(k, Core.width(Core.Node{qy, chy}))), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(rch, p, size), Nat.add(k, Core.width(Core.Node{qy, chy}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, Core.Node{qy, chy} <> rch} <> ts, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)},
       Core.steps(splice(isP, q, mapF(Core.Node{qy, chy} <> rch, p, size), size) <> mapF(ts, p, size), k))) == True{} : Bool}:
  match isP:
    case False{}:
      +ch = {Core.Node{qy, chy} <> rch : +List<Core.Tree>}
      kept(q, ch, ts, mapF(ch, p, size), mapF(ts, p, size), k, size, C.inlineBlockRules(g, y, p, c, size, 0n), hb, ihc, iht,
        own_map(q, ch, 0n, k, k, p, size), width_eq(q, q, mapF(ch, p, size), ch, map_leaves(ch, p, size)))
    case True{}:
      +ch = {Core.Node{qy, chy} <> rch : +List<Core.Tree>}
      +m = {C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)} : C.StepMap}
      +mchy = {mapF(chy, p, size) : +List<Core.Tree>}
      +mrch = {mapF(rch, p, size) : +List<Core.Tree>}
      +mts = {mapF(ts, p, size) : +List<Core.Tree>}
      +e1b = {Nat.is_eq(List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy))) : Bool}
      +e2b = {Nat.is_eq(List.length(&2, Core.Tree, rch), c) : Bool}
      +fb = {isFalse(Nat.is_eq(qy, p)) : Bool}
      +hl = Lemma.and_true_left(Core.lhsIs(g, qy, y), Bool.and(fb, Bool.and(e1b, e2b)), ho)
      +ho2 = Lemma.and_true_right_side(Core.lhsIs(g, qy, y), Bool.and(fb, Bool.and(e1b, e2b)), ho)
      +hq = is_false_eq(Nat.is_eq(qy, p), Lemma.and_true_left(fb, Bool.and(e1b, e2b), ho2))
      +ho3 = Lemma.and_true_right_side(fb, Bool.and(e1b, e2b), ho2)
      +hlen = Lemma.nat_eq_sound(List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy)), Lemma.and_true_left(e1b, e2b, ho3))
      +hc = Lemma.nat_eq_sound(List.length(&2, Core.Tree, rch), c, Lemma.and_true_right_side(e1b, e2b, ho3))
      +sp = spliced(p, qy, chy, rch, ts, g, y, c, size, k, hl, hlen, hc, ihy, ihr, iht)
      +lsf = {C.lift(m, Core.steps(Core.Node{Nat.add(size, qy), List.append(&2, Core.Tree, mchy, mrch)} <> mts, k)) : +List<Core.Bsr>}
      +e2 = Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(Core.Node{v, ch} <> ts, k), lsf), q, p, Lemma.nat_eq_sound(q, p, eq))
      +e1 = Equal.cong(Bool, Bool, v => Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(m, Core.steps(spliceHead(splice(v, qy, mchy, size) <> mrch, q, size) <> mts, k))), Nat.is_eq(qy, p), False{}, hq)
      Equal.trans(Bool, Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(m, Core.steps(spliceHead(splice(Nat.is_eq(qy, p), qy, mchy, size) <> mrch, q, size) <> mts, k))),
        Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), lsf), True{}, e1,
        Equal.trans(Bool, Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), lsf), Core.allIn(Core.steps(Core.Node{p, ch} <> ts, k), lsf), True{}, e2, sp))

# THE STEPS OF A GOOD FOREST ARE AMONG ITS IMAGE'S STEPS, CARRIED BACK.
law map_steps:
  for f: +List<Core.Tree>
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +c: Nat
  for +size: Nat
  for +k: Nat
  for +hg: {good(f, g, p, y, c, size) == True{} : Bool}
  {Core.allIn(Core.steps(f, k), C.lift(C.StepMap{size, C.inlineBlockRules(g, y, p, c, size, 0n)}, Core.steps(mapF(f, p, size), k))) == True{} : Bool}

def map_steps(f, g, p, y, c, size, k, hg):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+a}, +ts}:
      map_steps(ts, g, p, y, c, size, 1n+k, hg)
    case Con{Core.Node{+q, Nil{}}, +ts}:
      +b = {C.below(q, size) : Bool}
      +h = {headOk(Nat.is_eq(q, p), [], g, p, y, c) : Bool}
      +gt = {good(ts, g, p, y, c, size) : Bool}
      +hbh = Lemma.and_true_left(Bool.and(b, h), Bool.and(True{}, gt), hg)
      +gts = Lemma.and_true_right_side(True{}, gt, Lemma.and_true_right_side(Bool.and(b, h), Bool.and(True{}, gt), hg))
      node_a(Nat.is_eq(q, p), q, [], ts, g, p, y, c, size, k, {==}, Lemma.and_true_right_side(b, h, hbh), Lemma.and_true_left(b, h, hbh), {==},
        map_steps(ts, g, p, y, c, size, Nat.add(k, Core.width(Core.Node{q, []})), gts))
    case Con{Core.Node{+q, Con{Core.Leaf{+a}, +r}}, +ts}:
      +ch = {Core.Leaf{a} <> r : +List<Core.Tree>}
      +b = {C.below(q, size) : Bool}
      +h = {headOk(Nat.is_eq(q, p), ch, g, p, y, c) : Bool}
      +gc = {good(r, g, p, y, c, size) : Bool}
      +gt = {good(ts, g, p, y, c, size) : Bool}
      +hbh = Lemma.and_true_left(Bool.and(b, h), Bool.and(gc, gt), hg)
      +hgg = Lemma.and_true_right_side(Bool.and(b, h), Bool.and(gc, gt), hg)
      node_a(Nat.is_eq(q, p), q, ch, ts, g, p, y, c, size, k, {==}, Lemma.and_true_right_side(b, h, hbh), Lemma.and_true_left(b, h, hbh),
        map_steps(r, g, p, y, c, size, 1n+k, Lemma.and_true_left(gc, gt, hgg)),
        map_steps(ts, g, p, y, c, size, Nat.add(k, Core.width(Core.Node{q, ch})), Lemma.and_true_right_side(gc, gt, hgg)))
    case Con{Core.Node{+q, Con{Core.Node{+qy, +chy}, +rch}}, +ts}:
      +ch = {Core.Node{qy, chy} <> rch : +List<Core.Tree>}
      +b = {C.below(q, size) : Bool}
      +h = {headOk(Nat.is_eq(q, p), ch, g, p, y, c) : Bool}
      +gc = {good(ch, g, p, y, c, size) : Bool}
      +gt = {good(ts, g, p, y, c, size) : Bool}
      +hbh = Lemma.and_true_left(Bool.and(b, h), Bool.and(gc, gt), hg)
      +hgg = Lemma.and_true_right_side(Bool.and(b, h), Bool.and(gc, gt), hg)
      +gch = Lemma.and_true_left(gc, gt, hgg)
      +by = {Bool.and(C.below(qy, size), headOk(Nat.is_eq(qy, p), chy, g, p, y, c)) : Bool}
      +gy = {good(chy, g, p, y, c, size) : Bool}
      +gr = {good(rch, g, p, y, c, size) : Bool}
      +gkids = Lemma.and_true_right_side(by, Bool.and(gy, gr), gch)
      node_b(Nat.is_eq(q, p), q, qy, chy, rch, ts, g, p, y, c, size, k, {==}, Lemma.and_true_right_side(b, h, hbh), Lemma.and_true_left(b, h, hbh),
        map_steps(ch, g, p, y, c, size, k, gch),
        map_steps(ts, g, p, y, c, size, Nat.add(k, Core.width(Core.Node{q, ch})), Lemma.and_true_right_side(gc, gt, hgg)),
        map_steps(chy, g, p, y, c, size, k, Lemma.and_true_left(gy, gr, gkids)),
        map_steps(rch, g, p, y, c, size, Nat.add(k, Core.width(Core.Node{qy, chy})), Lemma.and_true_right_side(gy, gr, gkids)))

# ======== A PARSE TREE OF G IS GOOD ========

# Y's production is not p: p's left side is X, not Y.
def not_p(b: Bool, +qy: Nat, +g: +List<Core.Production>, +p: Nat, +y: Nat,
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +eq: {Nat.is_eq(qy, p) == b : Bool},
  +hl: {Core.lhsIs(g, qy, y) == True{} : Bool}) -> {isFalse(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +ep = Lemma.nat_eq_sound(qy, p, eq)
      +lp = Equal.trans(Bool, Core.lhsIs(g, p, y), Core.lhsIs(g, qy, y), True{}, Equal.cong(Nat, Bool, v => Core.lhsIs(g, v, y), p, qy, Equal.sym(Nat, qy, p, ep)), hl)
      +ex = lhs_at_eq(g, p, y, lp)
      +isx = Equal.trans(Bool, Nat.is_eq(C.lhsAt(g, p), y), Nat.is_eq(y, y), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, y), C.lhsAt(g, p), y, ex), Lemma.nat_eq_refl(y))
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(Equal.trans(Bool, False{}, Nat.is_eq(C.lhsAt(g, p), y), True{}, Equal.sym(Bool, Nat.is_eq(C.lhsAt(g, p), y), False{}, nx), isx)))

def eq_of_len(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(a, a), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(a, v), b, a, Equal.sym(Nat, a, b, e)), Lemma.nat_eq_refl(a))

# The children of a node of p, read as Y γ.
def head_is(ch: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +input: +List<Nat>, +k: Nat,
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +hm: {Core.reads(ch, g, Core.Nonterminal{y, Core.Anything{}} <> gamma, input, k) == True{} : Bool})
  -> {headIs(ch, g, p, y, List.length(&2, Core.Sym, gamma)) == True{} : Bool}:
  match ch:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(hm))
    case Con{Core.Leaf{+a}, +r}:
      Empty.absurd({False{} == True{} : Bool}, Lemma.false_is_not_true(hm))
    case Con{Core.Node{+qy, +chy}, +rch}:
      +w = {Core.width(Core.Node{qy, chy}) : Nat}
      +a1 = {Bool.and(Bool.and(Core.lhsIs(g, qy, y), Core.needOk(Core.Anything{}, w)), Core.reads(chy, g, Core.rhsOf(g, qy), input, k)) : Bool}
      +o1 = Lemma.and_true_left(a1, Core.reads(rch, g, gamma, input, Nat.add(k, w)), hm)
      +rr = Lemma.and_true_right_side(a1, Core.reads(rch, g, gamma, input, Nat.add(k, w)), hm)
      +hl = Lemma.and_true_left(Core.lhsIs(g, qy, y), Core.needOk(Core.Anything{}, w), Lemma.and_true_left(Bool.and(Core.lhsIs(g, qy, y), Core.needOk(Core.Anything{}, w)), Core.reads(chy, g, Core.rhsOf(g, qy), input, k), o1))
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, qy, y), Core.needOk(Core.Anything{}, w)), Core.reads(chy, g, Core.rhsOf(g, qy), input, k), o1)
      +e1 = eq_of_len(List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy)), PP.reads_length(chy, Core.rhsOf(g, qy), g, input, k, rc))
      +e2 = eq_of_len(List.length(&2, Core.Tree, rch), List.length(&2, Core.Sym, gamma), PP.reads_length(rch, gamma, g, input, Nat.add(k, w), rr))
      +e1b = {Nat.is_eq(List.length(&2, Core.Tree, chy), List.length(&2, Core.Sym, Core.rhsOf(g, qy))) : Bool}
      +e2b = {Nat.is_eq(List.length(&2, Core.Tree, rch), List.length(&2, Core.Sym, gamma)) : Bool}
      +fb = {isFalse(Nat.is_eq(qy, p)) : Bool}
      Lemma.and_true_intro(Core.lhsIs(g, qy, y), Bool.and(fb, Bool.and(e1b, e2b)), hl,
        Lemma.and_true_intro(fb, Bool.and(e1b, e2b), not_p(Nat.is_eq(qy, p), qy, g, p, y, nx, {==}, hl),
          Lemma.and_true_intro(e1b, e2b, e1, e2)))

def head_good(isP: Bool, +q: Nat, +ch: +List<Core.Tree>, +g: +List<Core.Production>, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +input: +List<Nat>, +k: Nat,
  +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>},
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +eq: {Nat.is_eq(q, p) == isP : Bool},
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool})
  -> {headOk(isP, ch, g, p, y, List.length(&2, Core.Sym, gamma)) == True{} : Bool}:
  match isP:
    case False{}:
      {==}
    case True{}:
      +ep = Lemma.nat_eq_sound(q, p, eq)
      +rq = Equal.trans(+List<Core.Sym>, Core.rhsOf(g, q), Core.rhsOf(g, p), Core.Nonterminal{y, Core.Anything{}} <> gamma, Equal.cong(Nat, +List<Core.Sym>, v => Core.rhsOf(g, v), q, p, ep), hp)
      +hm = Equal.trans(Bool, Core.reads(ch, g, Core.Nonterminal{y, Core.Anything{}} <> gamma, input, k), Core.reads(ch, g, Core.rhsOf(g, q), input, k), True{},
        Equal.cong(+List<Core.Sym>, Bool, v => Core.reads(ch, g, v, input, k), Core.Nonterminal{y, Core.Anything{}} <> gamma, Core.rhsOf(g, q), Equal.sym(+List<Core.Sym>, Core.rhsOf(g, q), Core.Nonterminal{y, Core.Anything{}} <> gamma, rq)), rc)
      head_is(ch, g, p, y, gamma, input, k, nx, hm)

law reads_good:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +input: +List<Nat>
  for +k: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  for +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool}
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  {good(f, g, p, y, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g)) == True{} : Bool}

def reads_good(f, items, g, p, y, gamma, input, k, hp, nx, r):
  match f items:
    case Nil{} _:
      {==}
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd({good(Core.Leaf{a} <> ts, g, p, y, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      Empty.absurd({good(Core.Leaf{a} <> ts, g, p, y, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+tt}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(a, tt), more, r)
      reads_good(ts, rest, g, p, y, gamma, input, 1n+k, hp, nx, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, g, rest, input, 1n+k), r2))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({good(Core.Node{q, ch} <> ts, g, p, y, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +rest}:
      Empty.absurd({good(Core.Node{q, ch} <> ts, g, p, y, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +rest}:
      +size = {List.length(&2, Core.Production, g) : Nat}
      +c = {List.length(&2, Core.Sym, gamma) : Nat}
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok = Lemma.and_true_left(own, Core.reads(ts, g, rest, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, rest, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +b = {C.below(q, size) : Bool}
      +h = {headOk(Nat.is_eq(q, p), ch, g, p, y, c) : Bool}
      +gc = {good(ch, g, p, y, c, size) : Bool}
      +gt = {good(ts, g, p, y, c, size) : Bool}
      Lemma.and_true_intro(Bool.and(b, h), Bool.and(gc, gt),
        Lemma.and_true_intro(b, h, lhs_bound(g, q, id, Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)),
          head_good(Nat.is_eq(q, p), q, ch, g, p, y, gamma, input, k, hp, nx, {==}, rc)),
        Lemma.and_true_intro(gc, gt, reads_good(ch, Core.rhsOf(g, q), g, p, y, gamma, input, k, hp, nx, rc),
          reads_good(ts, rest, g, p, y, gamma, input, Nat.add(k, w), hp, nx, rt)))

# ======== INLINE IS A COVER ========

def inline_tree(+g: +List<Core.Production>, +start: Nat, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +dead: Nat,
  +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>},
  +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool},
  +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool},
  +ndy: {Nat.is_eq(dead, y) == False{} : Bool},
  +input: +List<Nat>, tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree))
  -> &other: Core.Tree -> Core.ParseTree(C.inlined(g, p, y, gamma, dead), start, input, other) &
       {Core.allIn(Core.steps([tree], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool}:
  match tree:
    case Core.Leaf{+a}:
      match pt:
        case (+r, l):
          Empty.absurd(&other: Core.Tree -> Core.ParseTree(C.inlined(g, p, y, gamma, dead), start, input, other) &
            {Core.allIn(Core.steps([Core.Leaf{a}], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool},
            Lemma.false_is_not_true(r))
    case Core.Node{+q, +ch}:
      match pt:
        case (+r, +l):
          +size = {List.length(&2, Core.Production, g) : Nat}
          +t = {Core.Node{q, ch} : Core.Tree}
          +other = {splice(Nat.is_eq(q, p), q, mapF(ch, p, size), size) : Core.Tree}
          +items = {[Core.Nonterminal{start, Core.Anything{}}] : +List<Core.Sym>}
          +rF = map_reads([t], items, g, p, y, gamma, dead, input, 0n, hp, nx, ndx, ndy, r)
          +lF = Equal.trans(Nat, List.length(&2, Nat, Core.leaves([other])), List.length(&2, Nat, Core.leaves([t])), List.length(&2, Nat, input),
            Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([other]), Core.leaves([t]), map_leaves([t], p, size)), l)
          +st = map_steps([t], g, p, y, List.length(&2, Core.Sym, gamma), size, 0n, reads_good([t], items, g, p, y, gamma, input, 0n, hp, nx, r))
          (other, ((rF, lF), st))

# INLINE IS A COVER: for X = Y γ (production p, Y read with need Anything, Y ≠ X) and a dead
# nonterminal that is neither X nor Y, F covers G through the inline's map.
law inline_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  for +nx: {Nat.is_eq(C.lhsAt(g, p), y) == False{} : Bool}
  for +ndx: {Nat.is_eq(dead, C.lhsAt(g, p)) == False{} : Bool}
  for +ndy: {Nat.is_eq(dead, y) == False{} : Bool}
  C.Covers(g, start, C.inlined(g, p, y, gamma, dead), start, [C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}])

def inline_covers(g, start, p, y, gamma, dead, hp, nx, ndx, ndy):
  input => tree => pt => inline_tree(g, start, p, y, gamma, dead, hp, nx, ndx, ndy, input, tree, pt)

# `inline` returns F and its map, when p is X = Y γ.
law inline_is:
  for +g: +List<Core.Production>
  for +p: Nat
  for +y: Nat
  for +gamma: +List<Core.Sym>
  for +dead: Nat
  for +hp: {Core.rhsOf(g, p) == Core.Nonterminal{y, Core.Anything{}} <> gamma : +List<Core.Sym>}
  {C.inline(g, p, dead) == (C.inlined(g, p, y, gamma, dead), C.StepMap{List.length(&2, Core.Production, g), C.inlineBlockRules(g, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, g), 0n)}) : +List<Core.Production> & C.StepMap}

def inline_is(g, p, y, gamma, dead, hp):
  Equal.cong(+List<Core.Sym>, +List<Core.Production> & C.StepMap, v => C.inlineAt(v, g, p, dead), Core.rhsOf(g, p), Core.Nonterminal{y, Core.Anything{}} <> gamma, hp)
