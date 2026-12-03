import Base
import ./CORE.bend as Core
import ./EXACT.bend as Exact
import ./COVER.bend as C
import ./GUARD.bend as Guard
import ./PREFER.bend as Prefer
import ./ORACLE.bend as Oracle
import ./EXTENT.bend as Extent

# COVERS ON EXAMPLES. For each primitive, and for a chain of them, the exact steps of the
# grammar as written are among the exact steps of the new grammar, carried back by the map: what
# `Covers` claims for every parse tree, checked here on small grammars and inputs.

def t(+k: Nat) -> Core.Sym:
  Core.Terminal{k}

def n(+x: Nat) -> Core.Sym:
  Core.Nonterminal{x, Core.Anything{}}

def unwrap(m: Maybe<&2, +List<Core.Bsr>>) -> +List<Core.Bsr>:
  match m:
    case Some{+s}:
      s
    case None{}:
      []

def exact(+g: +List<Core.Production>, +input: +List<Nat>) -> +List<Core.Bsr>:
  unwrap(Exact.exactSteps(100n, g, 0n, input))

def gOf(r: +List<Core.Production> & C.StepMap) -> +List<Core.Production>:
  match r:
    case (+g, m):
      g

def mOf(r: +List<Core.Production> & C.StepMap) -> C.StepMap:
  match r:
    case (g, +m):
      m

def isEmpty(xs: +List<Core.Bsr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      False{}

# The exact steps of g on the input are among the exact steps of f, carried back by the chain;
# and g has at least one parse tree there (so the check is not empty).
def covered(+g: +List<Core.Production>, +f: +List<Core.Production>, +chain: +List<C.StepMap>, +input: +List<Nat>) -> Bool:
  Bool.and(Bool.not(isEmpty(exact(g, input))), Core.allIn(exact(g, input), C.liftChain(chain, exact(f, input))))

# Terminals: a 1, b 2, c 3, d 4, e 5. Nonterminal 9 is the dead one, 7 and 8 are new.

# ======== INLINE ========

# S = A b, A = a | a c: inline A in production 0.
def inl() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n), t(2n)]}, Core.Production{1n, [t(1n)]}, Core.Production{1n, [t(1n), t(3n)]}]

law inline_covers:
  {Bool.and(covered(inl(), gOf(C.inline(inl(), 0n, 9n)), [mOf(C.inline(inl(), 0n, 9n))], [1n, 2n]),
     covered(inl(), gOf(C.inline(inl(), 0n, 9n)), [mOf(C.inline(inl(), 0n, 9n))], [1n, 3n, 2n])) == True{} : Bool}

def inline_covers():
  {==}

# S = A b, A = ε | a: an inlined alternate that reads nothing.
def inlEps() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n), t(2n)]}, Core.Production{1n, []}, Core.Production{1n, [t(1n)]}]

law inline_empty_covers:
  {Bool.and(covered(inlEps(), gOf(C.inline(inlEps(), 0n, 9n)), [mOf(C.inline(inlEps(), 0n, 9n))], [2n]),
     covered(inlEps(), gOf(C.inline(inlEps(), 0n, 9n)), [mOf(C.inline(inlEps(), 0n, 9n))], [1n, 2n])) == True{} : Bool}

def inline_empty_covers():
  {==}

# ======== ABSTRACT ========

# S = a b c | a b d: abstract a b, N = c | d.
def abs() -> +List<Core.Production>:
  [Core.Production{0n, [t(1n), t(2n), t(3n)]}, Core.Production{0n, [t(1n), t(2n), t(4n)]}]

law abstract_covers:
  {Bool.and(covered(abs(), gOf(C.abstract(abs(), 0n, [0n, 1n], 2n, 7n, 9n)), [mOf(C.abstract(abs(), 0n, [0n, 1n], 2n, 7n, 9n))], [1n, 2n, 3n]),
     covered(abs(), gOf(C.abstract(abs(), 0n, [0n, 1n], 2n, 7n, 9n)), [mOf(C.abstract(abs(), 0n, [0n, 1n], 2n, 7n, 9n))], [1n, 2n, 4n])) == True{} : Bool}

def abstract_covers():
  {==}

# S = a S b | a c: abstract a, N = S b | c; S nests in N.
def absRec() -> +List<Core.Production>:
  [Core.Production{0n, [t(1n), n(0n), t(2n)]}, Core.Production{0n, [t(1n), t(3n)]}]

law abstract_nested_covers:
  {Bool.and(covered(absRec(), gOf(C.abstract(absRec(), 0n, [0n, 1n], 1n, 7n, 9n)), [mOf(C.abstract(absRec(), 0n, [0n, 1n], 1n, 7n, 9n))], [1n, 3n]),
     covered(absRec(), gOf(C.abstract(absRec(), 0n, [0n, 1n], 1n, 7n, 9n)), [mOf(C.abstract(absRec(), 0n, [0n, 1n], 1n, 7n, 9n))], [1n, 1n, 3n, 2n])) == True{} : Bool}

def abstract_nested_covers():
  {==}

# ======== A CHAIN: M2 ========

# S = A c | B d, A = a b, B = a e: inline A (production 0), inline B (production 1), then
# abstract the two new productions of S on their first item a. An inline places the new
# production for G's production q at |G| + q: S = a b c at 4 + 2, S = a e d at 8 + 3.
def m2() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n), t(3n)]}, Core.Production{0n, [n(2n), t(4n)]}, Core.Production{1n, [t(1n), t(2n)]}, Core.Production{2n, [t(1n), t(5n)]}]

def m2a() -> +List<Core.Production> & C.StepMap:
  C.inline(m2(), 0n, 9n)

def m2b() -> +List<Core.Production> & C.StepMap:
  C.inline(gOf(m2a()), 1n, 9n)

def m2c() -> +List<Core.Production> & C.StepMap:
  C.abstract(gOf(m2b()), 0n, [6n, 11n], 1n, 7n, 9n)

law chain_covers:
  {Bool.and(covered(m2(), gOf(m2c()), [mOf(m2a()), mOf(m2b()), mOf(m2c())], [1n, 2n, 3n]),
     covered(m2(), gOf(m2c()), [mOf(m2a()), mOf(m2b()), mOf(m2c())], [1n, 5n, 4n])) == True{} : Bool}

def chain_covers():
  {==}

# ======== TWO READINGS MERGE: M4 ========

# S = A | B, A = a, B = a: inline both, abstract a; N = ε | ε, and both parse trees come back.
def m4() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n)]}, Core.Production{0n, [n(2n)]}, Core.Production{1n, [t(1n)]}, Core.Production{2n, [t(1n)]}]

def m4a() -> +List<Core.Production> & C.StepMap:
  C.inline(m4(), 0n, 9n)

def m4b() -> +List<Core.Production> & C.StepMap:
  C.inline(gOf(m4a()), 1n, 9n)

def m4c() -> +List<Core.Production> & C.StepMap:
  C.abstract(gOf(m4b()), 0n, [6n, 11n], 1n, 7n, 9n)

law merged_covers:
  {covered(m4(), gOf(m4c()), [mOf(m4a()), mOf(m4b()), mOf(m4c())], [1n]) == True{} : Bool}

def merged_covers():
  {==}

# ======== LEFT RECURSION AS A LOOP ========
#
# leftLoop(g, X, bases, recursive alternates, B, R, L, dead): group, abstract, loop, giving
# X = B L, B = the bases, L = R L | ε, R = the recursive alternates without their leading X.
# Nonterminals 6, 7, 8 are B, R, L.

def loopPrims(+g: +List<Core.Production>, +bs: +List<Nat>, +ts: +List<Nat>) -> +List<C.Prim>:
  C.leftLoop(g, 0n, bs, ts, 6n, 7n, 8n, 9n)

def loopCovered(+g: +List<Core.Production>, +bs: +List<Nat>, +ts: +List<Nat>, +input: +List<Nat>) -> Bool:
  covered(g, C.grammarOf(loopPrims(g, bs, ts), g), C.chainOf(loopPrims(g, bs, ts), g), input)

# E = E a b | c: one base, one round of two items.
def leftSeq() -> +List<Core.Production>:
  [Core.Production{0n, [n(0n), t(1n), t(2n)]}, Core.Production{0n, [t(3n)]}]

law loop_covers:
  {Bool.and(loopCovered(leftSeq(), [1n], [0n], [3n]),
     Bool.and(loopCovered(leftSeq(), [1n], [0n], [3n, 1n, 2n]), loopCovered(leftSeq(), [1n], [0n], [3n, 1n, 2n, 1n, 2n]))) == True{} : Bool}

def loop_covers():
  {==}

# E = E a E | b: ambiguous; every reading of b a b a b comes back.
def leftAmb() -> +List<Core.Production>:
  [Core.Production{0n, [n(0n), t(1n), n(0n)]}, Core.Production{0n, [t(2n)]}]

law loop_ambiguous_covers:
  {Bool.and(loopCovered(leftAmb(), [1n], [0n], [2n, 1n, 2n, 1n, 2n]), loopCovered(leftAmb(), [1n], [0n], [2n, 1n, 2n, 1n, 2n, 1n, 2n])) == True{} : Bool}

def loop_ambiguous_covers():
  {==}

# E = ε | E a: an empty base.
def leftEmpty() -> +List<Core.Production>:
  [Core.Production{0n, []}, Core.Production{0n, [n(0n), t(1n)]}]

law loop_empty_base_covers:
  {Bool.and(loopCovered(leftEmpty(), [0n], [1n], []), loopCovered(leftEmpty(), [0n], [1n], [1n, 1n, 1n])) == True{} : Bool}

def loop_empty_base_covers():
  {==}

# E = E a c | E b | c | d: two bases, two rounds.
def leftTwo() -> +List<Core.Production>:
  [Core.Production{0n, [n(0n), t(1n), t(3n)]}, Core.Production{0n, [n(0n), t(2n)]}, Core.Production{0n, [t(3n)]}, Core.Production{0n, [t(4n)]}]

law loop_two_covers:
  {Bool.and(loopCovered(leftTwo(), [2n, 3n], [0n, 1n], [4n, 2n, 1n, 3n, 2n]), loopCovered(leftTwo(), [2n, 3n], [0n, 1n], [3n, 1n, 3n, 1n, 3n])) == True{} : Bool}

def loop_two_covers():
  {==}

# Indirect: E = F | b, F = E a. Inline F into E = F (production 0, F's production 2 lands at
# 3 + 2 = 5 as E = E a), then loop E with base 1 and round 5.
def indirect() -> +List<Core.Production>:
  [Core.Production{0n, [n(1n)]}, Core.Production{0n, [t(2n)]}, Core.Production{1n, [n(0n), t(1n)]}]

def indA() -> +List<Core.Production> & C.StepMap:
  C.inline(indirect(), 0n, 9n)

def indB() -> +List<C.Prim>:
  C.Inline{0n, 9n} <> C.leftLoop(gOf(indA()), 0n, [1n], [5n], 6n, 7n, 8n, 9n)

law loop_indirect_covers:
  {Bool.and(covered(indirect(), C.grammarOf(indB(), indirect()), C.chainOf(indB(), indirect()), [2n]),
     covered(indirect(), C.grammarOf(indB(), indirect()), C.chainOf(indB(), indirect()), [2n, 1n, 1n, 1n])) == True{} : Bool}

def loop_indirect_covers():
  {==}

# ======== THE ORACLE THROUGH A COVER ========
#
# The oracle of G run on F's exact steps carried back, instead of on G's own: the chosen set
# (phases 1 and 2, without dead wood) and the selected set (phase 3) come out the same, with the
# marks as written on G. Carried-back steps no parse tree of G uses are dropped as dead wood.

def isSome(m: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  match m:
    case Some{s}:
      True{}
    case None{}:
      False{}

def setOf(m: Maybe<&2, +List<Core.Bsr>>) -> +List<Core.Bsr>:
  match m:
    case Some{+s}:
      s
    case None{}:
      []

# Both answered, with the same steps.
def sameAnswer(+a: Maybe<&2, +List<Core.Bsr>>, +b: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  Bool.and(Bool.and(isSome(a), isSome(b)), Bool.and(Core.allIn(setOf(a), setOf(b)), Core.allIn(setOf(b), setOf(a))))

def chosenVia(+g: +List<Core.Production>, +f: +List<Core.Production>, +chain: +List<C.StepMap>, +gm: +List<Guard.GuardMark>, +rm: +List<Prefer.RankMark>, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  Extent.coverFrom(Extent.liveFrom(Oracle.oracleFrom(Some{C.liftChain(chain, exact(f, input))}, 60n, g, gm, rm, 0n, input), 60n, g, 0n, input), 60n, g, 0n, input)

# Chosen and selected sets agree, through the cover and directly.
def agree(+g: +List<Core.Production>, +f: +List<Core.Production>, +chain: +List<C.StepMap>, +gm: +List<Guard.GuardMark>, +rm: +List<Prefer.RankMark>, +em: +List<Extent.ExtentMark>, +input: +List<Nat>) -> Bool:
  Bool.and(sameAnswer(chosenVia(g, f, chain, gm, rm, input), Extent.chosenSteps(60n, g, gm, rm, 0n, input)),
    sameAnswer(Extent.selectFrom(chosenVia(g, f, chain, gm, rm, input), g, em), Extent.selectedSteps(60n, g, gm, rm, em, 0n, input)))

def loopAgree(+g: +List<Core.Production>, +bs: +List<Nat>, +ts: +List<Nat>, +gm: +List<Guard.GuardMark>, +rm: +List<Prefer.RankMark>, +em: +List<Extent.ExtentMark>, +input: +List<Nat>) -> Bool:
  agree(g, C.grammarOf(loopPrims(g, bs, ts), g), C.chainOf(loopPrims(g, bs, ts), g), gm, rm, em, input)

# The trees of b a b a b under E = E a E | b.
def b() -> Core.Tree:
  Core.Node{1n, [Core.Leaf{2n}]}

def ea(+x: Core.Tree, +y: Core.Tree) -> Core.Tree:
  Core.Node{0n, [x, Core.Leaf{1n}, y]}

def kept(m: Maybe<&2, +List<Core.Bsr>>, +tr: Core.Tree) -> Bool:
  match m:
    case Some{+s}:
      Core.allIn(Core.steps([tr], 0n), s)
    case None{}:
      False{}

def bab() -> +List<Nat>:
  [2n, 1n, 2n, 1n, 2n]

# @left on E a E: through the loop, (b a b) a b stays and b a (b a b) goes.
law cover_left:
  {Bool.and(kept(chosenVia(leftAmb(), C.grammarOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), C.chainOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [], bab()), ea(ea(b(), b()), b())),
     Bool.not(kept(chosenVia(leftAmb(), C.grammarOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), C.chainOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [], bab()), ea(b(), ea(b(), b()))))) == True{} : Bool}

def cover_left():
  {==}

# @right: the other way round.
law cover_right:
  {Bool.and(kept(chosenVia(leftAmb(), C.grammarOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), C.chainOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), [Guard.GuardMark{0n, Guard.RightAssoc{[]}}], [], bab()), ea(b(), ea(b(), b()))),
     Bool.not(kept(chosenVia(leftAmb(), C.grammarOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), C.chainOf(loopPrims(leftAmb(), [1n], [0n]), leftAmb()), [Guard.GuardMark{0n, Guard.RightAssoc{[]}}], [], bab()), ea(ea(b(), b()), b())))) == True{} : Bool}

def cover_right():
  {==}

# No marks, @left, @right, and >!>( E ) after E a E: the same chosen and selected sets.
law cover_guards_agree:
  {Bool.and(loopAgree(leftAmb(), [1n], [0n], [], [], [], bab()),
     Bool.and(loopAgree(leftAmb(), [1n], [0n], [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [], [], bab()),
       Bool.and(loopAgree(leftAmb(), [1n], [0n], [Guard.GuardMark{0n, Guard.RightAssoc{[]}}], [], [], bab()),
         loopAgree(leftAmb(), [1n], [0n], [Guard.GuardMark{0n, Guard.NotAhead{[0n]}}], [], [], bab())))) == True{} : Bool}

def cover_guards_agree():
  {==}

# E = E a E | E a b | b: two rounds that overlap. @prefer and @avoid on a round, alone and
# with @left.
def leftPref() -> +List<Core.Production>:
  [Core.Production{0n, [n(0n), t(1n), n(0n)]}, Core.Production{0n, [n(0n), t(1n), t(2n)]}, Core.Production{0n, [t(2n)]}]

law cover_ranks_agree:
  {Bool.and(loopAgree(leftPref(), [2n], [0n, 1n], [], [Prefer.RankMark{1n, Prefer.Preferred{}}], [], bab()),
     Bool.and(loopAgree(leftPref(), [2n], [0n, 1n], [], [Prefer.RankMark{0n, Prefer.Avoided{}}], [], bab()),
       loopAgree(leftPref(), [2n], [0n, 1n], [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [Prefer.RankMark{0n, Prefer.Preferred{}}], [], bab()))) == True{} : Bool}

def cover_ranks_agree():
  {==}

# @longest and @shortest on E, and on the item after E in E a E; with @left too.
law cover_extent_agree:
  {Bool.and(loopAgree(leftAmb(), [1n], [0n], [], [], [Extent.NtExtent{0n, Extent.Longest{}}], bab()),
     Bool.and(loopAgree(leftAmb(), [1n], [0n], [], [], [Extent.ItemExtent{0n, 1n, Extent.Shortest{}}], bab()),
       loopAgree(leftPref(), [2n], [0n, 1n], [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [Prefer.RankMark{1n, Prefer.Avoided{}}], [Extent.ItemExtent{0n, 3n, Extent.Longest{}}], bab()))) == True{} : Bool}

def cover_extent_agree():
  {==}

# Through a chain: the indirect grammar, inline then loop, with @left... on its only round.
law cover_chain_agree:
  {agree(indirect(), C.grammarOf(indB(), indirect()), C.chainOf(indB(), indirect()), [], [], [Extent.NtExtent{0n, Extent.Longest{}}], [2n, 1n, 1n]) == True{} : Bool}

def cover_chain_agree():
  {==}

# The oracles on a source (ORACLE.bend, `Source`): M2's factoring as data, admitted by its
# checks, gives the same chosen and selected sets as the exact parser on G.
def m2prims() -> +List<C.Prim>:
  [C.Inline{0n, 9n}, C.Inline{1n, 9n}, C.Abstract{0n, [6n, 11n], 1n, 7n, 9n}]

law source_agrees:
  {Bool.and(C.okPrims(m2prims(), m2()),
     Bool.and(sameAnswer(Extent.chosenWith(60n, m2(), Oracle.Factored{m2prims()}, [], [], 0n, [1n, 2n, 3n]), Extent.chosenSteps(60n, m2(), [], [], 0n, [1n, 2n, 3n])),
       Bool.and(sameAnswer(Extent.selectedWith(60n, m2(), Oracle.Factored{m2prims()}, [], [], [Extent.NtExtent{0n, Extent.Longest{}}], 0n, [1n, 5n, 4n]), Extent.selectedSteps(60n, m2(), [], [], [Extent.NtExtent{0n, Extent.Longest{}}], 0n, [1n, 5n, 4n])),
         True{}))) == True{} : Bool}

def source_agrees():
  {==}

# Left recursion as a source: group, abstract and loop are admitted, so the chosen and selected
# sets through the loop are the ones `oracle_with` and `extent_with` speak of. @left, and the
# indirect grammar through inline first.
def ambLoop() -> Oracle.Source:
  Oracle.Factored{loopPrims(leftAmb(), [1n], [0n])}

law source_loop_agrees:
  {Bool.and(C.okPrims(loopPrims(leftAmb(), [1n], [0n]), leftAmb()),
     Bool.and(sameAnswer(Extent.chosenWith(60n, leftAmb(), ambLoop(), [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [], 0n, bab()), Extent.chosenSteps(60n, leftAmb(), [Guard.GuardMark{0n, Guard.LeftAssoc{[]}}], [], 0n, bab())),
       Bool.and(C.okPrims(indB(), indirect()),
         sameAnswer(Extent.selectedWith(60n, indirect(), Oracle.Factored{indB()}, [], [], [Extent.NtExtent{0n, Extent.Longest{}}], 0n, [2n, 1n, 1n]), Extent.selectedSteps(60n, indirect(), [], [], [Extent.NtExtent{0n, Extent.Longest{}}], 0n, [2n, 1n, 1n]))))) == True{} : Bool}

def source_loop_agrees():
  {==}
