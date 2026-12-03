import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_LL1.bend as PL
import ./PROOF_COVER.bend as PC
import ./PROOF_INLINE.bend as PI
import ./PROOF_ABSTRACT.bend as PA
import ./PROOF_GROUP.bend as PG
import ./PROOF_LOOP.bend as PLoop

# A FACTORING IS A COVER. The primitives of a factoring (COVER.bend, `Prim`), each admitted by
# its check (`okPrims`), make a grammar that covers the grammar as written through their maps:
# each primitive is a cover (inline_covers, abstract_covers, group_covers, loop_covers), and
# covers compose (covers_chain).
# Stated on data, so it can be used again and again.

# No primitive: the grammar covers itself, each tree by itself.
law cover_refl:
  for +g: +List<Core.Production>
  for +start: Nat
  C.Covers(g, start, g, start, [])

def refl_tree(+g: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree))
  -> &other: Core.Tree -> Core.ParseTree(g, start, input, other) & {Core.allIn(Core.steps([tree], 0n), C.liftChain([], Core.steps([other], 0n))) == True{} : Bool}:
  (tree, (pt, PL.all_in_refl(Core.steps([tree], 0n))))

def cover_refl(g, start):
  input => tree => pt => refl_tree(g, start, input, tree, pt)

law not_true_false:
  for b: Bool
  for +e: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def not_true_false(b, e):
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(e))
    case False{}:
      {==}

# ======== INLINE ========

def InlineGoal(+rhs: +List<Core.Sym>, +g: +List<Core.Production>, +start: Nat, +p: Nat, +dead: Nat) -> Type:
  C.Covers(g, start, C.grammarPart(C.inlineAt(rhs, g, p, dead)), start, [C.mapPart(C.inlineAt(rhs, g, p, dead))])

def inline_at(rhs: +List<Core.Sym>, +g: +List<Core.Production>, +start: Nat, +p: Nat, +dead: Nat,
  +hr: {Core.rhsOf(g, p) == rhs : +List<Core.Sym>},
  +ok: {C.inlineOkAt(rhs, C.lhsAt(g, p), dead) == True{} : Bool})
  -> C.Covers(g, start, C.grammarPart(C.inlineAt(rhs, g, p, dead)), start, [C.mapPart(C.inlineAt(rhs, g, p, dead))]):
  match rhs:
    case Con{Core.Nonterminal{+y, Core.Anything{}}, +gamma}:
      +x = C.lhsAt(g, p)
      +a = Lemma.and_true_left(Bool.not(Nat.is_eq(x, y)), Bool.and(Bool.not(Nat.is_eq(dead, x)), Bool.not(Nat.is_eq(dead, y))), ok)
      +bc = Lemma.and_true_right_side(Bool.not(Nat.is_eq(x, y)), Bool.and(Bool.not(Nat.is_eq(dead, x)), Bool.not(Nat.is_eq(dead, y))), ok)
      +b = Lemma.and_true_left(Bool.not(Nat.is_eq(dead, x)), Bool.not(Nat.is_eq(dead, y)), bc)
      +c = Lemma.and_true_right_side(Bool.not(Nat.is_eq(dead, x)), Bool.not(Nat.is_eq(dead, y)), bc)
      PI.inline_covers(g, start, p, y, gamma, dead, hr,
        not_true_false(Nat.is_eq(x, y), a), not_true_false(Nat.is_eq(dead, x), b), not_true_false(Nat.is_eq(dead, y), c))
    case Con{Core.Nonterminal{+y, Core.Something{}}, +gamma}:
      Empty.absurd(InlineGoal(Core.Nonterminal{y, Core.Something{}} <> gamma, g, start, p, dead), Lemma.false_is_not_true(ok))
    case Con{Core.Nonterminal{+y, Core.Nothing{}}, +gamma}:
      Empty.absurd(InlineGoal(Core.Nonterminal{y, Core.Nothing{}} <> gamma, g, start, p, dead), Lemma.false_is_not_true(ok))
    case Con{Core.Terminal{+t}, +gamma}:
      Empty.absurd(InlineGoal(Core.Terminal{t} <> gamma, g, start, p, dead), Lemma.false_is_not_true(ok))
    case Nil{}:
      Empty.absurd(InlineGoal([], g, start, p, dead), Lemma.false_is_not_true(ok))

# ======== ABSTRACT ========

def AbstractGoal(+ps: +List<Nat>, +a: Nat, +g: +List<Core.Production>, +start: Nat, +x: Nat, +n: Nat, +dead: Nat) -> Type:
  C.Covers(g, start, C.grammarPart(C.abstract(g, x, ps, a, n, dead)), start, [C.mapPart(C.abstract(g, x, ps, a, n, dead))])

def abstract_at(ps: +List<Nat>, a: Nat, +g: +List<Core.Production>, +start: Nat, +x: Nat, +n: Nat, +dead: Nat,
  +ok: {C.abstractOkAt(ps, a, g, x) == True{} : Bool})
  -> C.Covers(g, start, C.grammarPart(C.abstract(g, x, ps, a, n, dead)), start, [C.mapPart(C.abstract(g, x, ps, a, n, dead))]):
  match ps a:
    case Con{+p0, +rest} 1n+(+a0):
      +al = C.takeN(1n+a0, Core.rhsOf(g, p0))
      +hs = Lemma.and_true_left(C.shares(p0 <> rest, g, x, 1n+a0, al), Nat.is_eq(List.length(&2, Core.Sym, al), 1n+a0), ok)
      +hl = Lemma.and_true_right_side(C.shares(p0 <> rest, g, x, 1n+a0, al), Nat.is_eq(List.length(&2, Core.Sym, al), 1n+a0), ok)
      PA.abstract_covers(g, start, x, p0, rest, a0, n, dead, hs, Lemma.nat_eq_sound(List.length(&2, Core.Sym, al), 1n+a0, hl))
    case Con{+p0, +rest} 0n:
      Empty.absurd(AbstractGoal(p0 <> rest, 0n, g, start, x, n, dead), Lemma.false_is_not_true(ok))
    case Nil{} 0n:
      Empty.absurd(AbstractGoal([], 0n, g, start, x, n, dead), Lemma.false_is_not_true(ok))
    case Nil{} 1n+(+a0):
      Empty.absurd(AbstractGoal([], 1n+a0, g, start, x, n, dead), Lemma.false_is_not_true(ok))

# ======== GROUP ========

def GroupGoal(+ps: +List<Nat>, +g: +List<Core.Production>, +start: Nat, +x: Nat, +b: Nat, +dead: Nat) -> Type:
  C.Covers(g, start, C.grammarPart(C.group(g, x, ps, b, dead)), start, [C.mapPart(C.group(g, x, ps, b, dead))])

def group_at(ps: +List<Nat>, +g: +List<Core.Production>, +start: Nat, +x: Nat, +b: Nat, +dead: Nat,
  +ok: {C.groupOkAt(ps, g, x) == True{} : Bool}) -> GroupGoal(ps, g, start, x, b, dead):
  match ps:
    case Con{+p0, +rest}:
      PG.group_covers(g, start, x, p0, rest, b, dead, ok)
    case Nil{}:
      Empty.absurd(GroupGoal([], g, start, x, b, dead), Lemma.false_is_not_true(ok))

# ======== ONE PRIMITIVE, THEN ALL ========

law prim_covers:
  for prim: C.Prim
  for +g: +List<Core.Production>
  for +start: Nat
  for +ok: {C.primOk(prim, g) == True{} : Bool}
  C.Covers(g, start, C.grammarPart(C.applyPrim(prim, g)), start, [C.mapPart(C.applyPrim(prim, g))])

def prim_covers(prim, g, start, ok):
  match prim:
    case C.Inline{+p, +dead}:
      inline_at(Core.rhsOf(g, p), g, start, p, dead, {==}, ok)
    case C.Abstract{+x, +ps, +a, +n, +dead}:
      abstract_at(ps, a, g, start, x, n, dead, ok)
    case C.Group{+x, +ps, +b, +dead}:
      group_at(ps, g, start, x, b, dead, ok)
    case C.Loop{+x, +pb, +pr, +l, +dead}:
      PLoop.loop_covers(g, start, x, pb, pr, l, dead, ok)

# A FACTORING IS A COVER: the primitives, each admitted on the grammar it is applied to, make a
# grammar that covers G through their maps.
law factor_covers:
  for prims: +List<C.Prim>
  for +g: +List<Core.Production>
  for +start: Nat
  for +ok: {C.okPrims(prims, g) == True{} : Bool}
  C.Covers(g, start, C.grammarOf(prims, g), start, C.chainOf(prims, g))

def factor_covers(prims, g, start, ok):
  match prims:
    case Nil{}:
      cover_refl(g, start)
    case Con{+prim, +rest}:
      +g1 = C.grammarPart(C.applyPrim(prim, g))
      +here = Lemma.and_true_left(C.primOk(prim, g), C.okPrims(rest, g1), ok)
      +more = Lemma.and_true_right_side(C.primOk(prim, g), C.okPrims(rest, g1), ok)
      PC.covers_chain(g, start, g1, start, C.grammarOf(rest, g1), start, [C.mapPart(C.applyPrim(prim, g))], C.chainOf(rest, g1),
        prim_covers(prim, g, start, here), factor_covers(rest, g1, start, more))
