import Base
import ./CORE.bend as Core

# COVERS: parsing with another grammar, answering for the grammar as written.
#
# A grammar F covers a grammar G when every parse tree of G has a parse tree of F, of the same
# input, whose steps, carried back to G by a map, include the steps of the G tree. Then a parser
# that finds every step of every parse tree of F finds, through the map, every step of every
# parse tree of G (cover_every_parse_step), and covers compose (covers_chain). LazyCNP.md,
# section 9 item 9: the factored grammar the engines run on is reached from the grammar as
# written by two primitives, each a cover:
#
#   inline     X = Y γ   with Y = β₁ | … | βₘ   becomes   X = β₁ γ | … | βₘ γ
#              (a leading nonterminal; Y keeps its own productions for other callers)
#   abstract   X = α γ₁ | … | α γₘ   becomes   X = α N,  N = γ₁ | … | γₘ
#              (left factoring: the alternates share α, N is a new nonterminal)
#
# and left recursion runs as a loop (LazyCNP.md, section 10), with two more:
#
#   group      X = β₁ | … | βₙ   becomes   X = B,  B = β₁ | … | βₙ
#   loop       X = B | X R   becomes   X = B L,  L = R L | ε
#              (B, L new; a round R starts where the X it extends ends)
#
# group, abstract on the leading X, and loop together turn X = β₁ | … | X α₁ | … into
# X = B L, B = β₁ | …, L = R L | ε, R = α₁ | … (`leftLoop`).
#
# A production a primitive removes keeps its place, with a left side no tree can use (`dead`),
# so the productions of G keep their numbers in F; the new ones follow them.
#
# Covers are Gray and Harrison's (On the covering and reduction problems for context-free
# grammars, JACM 19(4), 1972), with the theory in Nijholt (Context-Free Grammars: Covers, Normal
# Forms, and Parsing, LNCS 93, 1980). The primitives are classic: inline is the substitution of a
# leading nonterminal (Nijholt §5.2.1), abstract is left factoring. Our cover is stated on parse
# steps (BSR) rather than on left or right parses, since a step set records whole trees.

# ======== THE MAP ========

# How a step of F at (production p, dot d) stands for a step of G, given its extents i, k, j:
#   Same      the same extents
#   AtStart   i, i, i: a node that starts at i and reads nothing (an inlined ε)
#   Through   i, i, j: an inlined nonterminal, from where its alternate starts to where it ends
#   Joined    i from another step: the step of F at (production p0, dot d0) that ends at this
#             step's i (where a new nonterminal N starts; that step is the item before N)
#   Rooted    i from a root: this step's i is where a round R starts, and the X node it extends
#             starts at a root of that position (`rootsAfter`, through X = B L and L = R L)
#   RootedHead  the step of G's X α after X: root, root, and this step's i (where X ends)
type How is Data:
  Same{}
  AtStart{}
  Through{}
  Joined{p0: Nat, d0: Nat}
  Rooted{xp: Nat, lp: Nat}
  RootedHead{xp: Nat, lp: Nat}




# A step of F at (p, d) stands for the step of G at (q, e), as `how` says.
type Rule is Data:
  Rule{p: Nat, d: Nat, q: Nat, e: Nat, how: How}




# A map from F's steps to G's: G has `size` productions, and a step of one of those stands for
# itself; a step of a newer production stands for what the rules say.
type StepMap is Data:
  StepMap{size: Nat, rules: +List<Rule>}




def joinOne(found: Bool, +q: Nat, +e: Nat, +i: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match found:
    case True{}:
      [Core.Bsr{q, e, i, k, j}]
    case False{}:
      []





# The step of G a joined step (q, e, ?, k, j) stands for with the step y of F, if y is at
# (p0, d0) and ends at i: then its i is the joined step's.
def joinOf(+y: Core.Bsr, +p0: Nat, +d0: Nat, +i: Nat, +q: Nat, +e: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match y:
    case Core.Bsr{+yp, +yd, +yi, yk, +yj}:
      joinOne(Bool.and(Nat.is_eq(yp, p0), Bool.and(Nat.is_eq(yd, d0), Nat.is_eq(yj, i))), q, e, yi, k, j)



# The steps of G a joined step stands for, with every step of F in the set.
def joins(set: +List<Core.Bsr>, +p0: Nat, +d0: Nat, +i: Nat, +q: Nat, +e: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match set:
    case Nil{}:
      []
    case Con{+y, rest}:
      List.append(&2, Core.Bsr, joinOf(y, p0, d0, i, q, e, k, j), joins(rest, p0, d0, i, q, e, k, j))



# ---- roots ----
#
# A root says which X node a round serves. It is written as the step of X = B L after L,
# (xp, 2, i, k, j): an L that starts at k serves the X that starts at i. The steps of X = B L
# are roots, and a round extends a root: the step of L = R L after L, (lp, 2, k, k', j'), has
# the next L start at k', serving the same X.

def stepIf(b: Bool, +x: Core.Bsr) -> +List<Core.Bsr>:
  match b:
    case True{}:
      [x]
    case False{}:
      []

def isLink(+y: Core.Bsr, +p0: Nat) -> Bool:
  match y:
    case Core.Bsr{+p, +d, i, k, j}:
      Bool.and(Nat.is_eq(p, p0), Nat.is_eq(d, 2n))

# The steps of X = B L after L.
def baseRoots(set: +List<Core.Bsr>, +xp: Nat) -> +List<Core.Bsr>:
  match set:
    case Nil{}:
      []
    case Con{+y, rest}:
      List.append(&2, Core.Bsr, stepIf(isLink(y, xp), y), baseRoots(rest, xp))

# What the round step (p, d, i, k, j) makes of the roots: each root of an L that starts at i,
# moved on to k.
def extendRoot(+z: Core.Bsr, +p: Nat, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +lp: Nat) -> +List<Core.Bsr>:
  match z:
    case Core.Bsr{+rp, +rd, +from, +at, rj}:
      stepIf(Bool.and(Bool.and(Nat.is_eq(p, lp), Nat.is_eq(d, 2n)), Nat.is_eq(i, at)), Core.Bsr{rp, rd, from, k, j})

def extendBy(roots: +List<Core.Bsr>, +p: Nat, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +lp: Nat) -> +List<Core.Bsr>:
  match roots:
    case Nil{}:
      []
    case Con{+z, rest}:
      List.append(&2, Core.Bsr, extendRoot(z, p, d, i, k, j, lp), extendBy(rest, p, d, i, k, j, lp))

def extendOne(+y: Core.Bsr, +lp: Nat, +roots: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match y:
    case Core.Bsr{+p, +d, +i, +k, +j}:
      extendBy(roots, p, d, i, k, j, lp)

def extendAll(set: +List<Core.Bsr>, +lp: Nat, +roots: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match set:
    case Nil{}:
      []
    case Con{+y, rest}:
      List.append(&2, Core.Bsr, extendOne(y, lp, roots), extendAll(rest, lp, roots))

# The roots reached through at most `fuel` rounds. A round reads at least one token when
# every α starts with a terminal, so for a round that starts at i, fuel i is enough.
def rootsAfter(fuel: Nat, +set: +List<Core.Bsr>, +xp: Nat, +lp: Nat) -> +List<Core.Bsr>:
  match fuel:
    case 0n:
      baseRoots(set, xp)
    case 1n+f:
      List.append(&2, Core.Bsr, baseRoots(set, xp), extendAll(set, lp, rootsAfter(f, set, xp, lp)))

# For each root of an L that starts at i: the step (q, e) of G from its X's start.
def rootedOne(+z: Core.Bsr, +i: Nat, +q: Nat, +e: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match z:
    case Core.Bsr{rp, rd, +from, +at, rj}:
      stepIf(Nat.is_eq(at, i), Core.Bsr{q, e, from, k, j})

def rooted(roots: +List<Core.Bsr>, +i: Nat, +q: Nat, +e: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match roots:
    case Nil{}:
      []
    case Con{+z, rest}:
      List.append(&2, Core.Bsr, rootedOne(z, i, q, e, k, j), rooted(rest, i, q, e, k, j))

# The same for the step after X in X = X α: from X's start to i, where X ends.
def headOne(+z: Core.Bsr, +i: Nat, +q: Nat, +e: Nat) -> +List<Core.Bsr>:
  match z:
    case Core.Bsr{rp, rd, +from, +at, rj}:
      stepIf(Nat.is_eq(at, i), Core.Bsr{q, e, from, from, i})

def rootedHead(roots: +List<Core.Bsr>, +i: Nat, +q: Nat, +e: Nat) -> +List<Core.Bsr>:
  match roots:
    case Nil{}:
      []
    case Con{+z, rest}:
      List.append(&2, Core.Bsr, headOne(z, i, q, e), rootedHead(rest, i, q, e))

# The steps of G one rule makes of a step of F with extents i, k, j.
def fire(how: How, +q: Nat, +e: Nat, +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match how:
    case Same{}:
      [Core.Bsr{q, e, i, k, j}]
    case AtStart{}:
      [Core.Bsr{q, e, i, i, i}]
    case Through{}:
      [Core.Bsr{q, e, i, i, j}]
    case Joined{+p0, +d0}:
      joins(set, p0, d0, i, q, e, k, j)
    case Rooted{+xp, +lp}:
      rooted(rootsAfter(i, set, xp, lp), i, q, e, k, j)
    case RootedHead{+xp, +lp}:
      rootedHead(rootsAfter(i, set, xp, lp), i, q, e)




def fireIf(applies: Bool, how: How, +q: Nat, +e: Nat, +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match applies:
    case True{}:
      fire(how, q, e, i, k, j, set)
    case False{}:
      []




# The steps of G the rules make of one step of F.
def byRules(rules: +List<Rule>, +p: Nat, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match rules:
    case Nil{}:
      []
    case Con{Rule{+rp, +rd, +q, +e, how}, rest}:
      List.append(&2, Core.Bsr, fireIf(Bool.and(Nat.is_eq(rp, p), Nat.is_eq(rd, d)), how, q, e, i, k, j, set),
        byRules(rest, p, d, i, k, j, set))




# Is q below n (q < n)? Defined on both numbers, so it always computes.
def under(n: Nat, q: Nat) -> Bool:
  match n q:
    case 0n _:
      False{}
    case 1n+m 0n:
      True{}
    case 1n+m 1n+a:
      under(m, a)

def below(+q: Nat, +n: Nat) -> Bool:
  under(n, q)

def stepByAge(old: Bool, +x: Core.Bsr, +rules: +List<Rule>, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match old x:
    case True{} _:
      [x]
    case False{} Core.Bsr{+p, +d, +i, +k, +j}:
      byRules(rules, p, d, i, k, j, set)




# The steps of G one step of F stands for (`set`: all steps of F, for the joins).
def liftStep(+m: StepMap, +x: Core.Bsr, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match m x:
    case StepMap{+size, +rules} Core.Bsr{+p, d, i, k, j}:
      stepByAge(below(p, size), x, rules, set)




def liftFrom(xs: +List<Core.Bsr>, +m: StepMap, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      List.append(&2, Core.Bsr, liftStep(m, x, set), liftFrom(rest, m, set))




# The steps of G a set of steps of F stands for.
def lift(+m: StepMap, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  liftFrom(set, m, set)




# A chain of maps, the first one last applied: G ← F₁ ← F₂ ← … (a map per primitive).
def liftChain(chain: +List<StepMap>, +set: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match chain:
    case Nil{}:
      set
    case Con{+m, rest}:
      lift(m, liftChain(rest, set))




# ======== WHAT A COVER IS ========

# Every step of every parse tree of F (of this input) is in the set: EveryParseStep, stated
# per tree, so one use gives a whole tree's steps.
def EveryTreeIn(+grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +set: +List<Core.Bsr>) -> Type:
  @tree: Core.Tree -> Core.ParseTree(grammar, start, input, tree) -> {Core.allIn(Core.steps([tree], 0n), set) == True{} : Bool}




# F, through the chain, covers G: every parse tree of G has a parse tree of F, of the same input,
# whose steps carried back include the G tree's steps.
def Covers(+g: +List<Core.Production>, +start: Nat, +f: +List<Core.Production>, +startF: Nat, +chain: +List<StepMap>) -> Type:
  @input: +List<Nat> -> @tree: Core.Tree -> Core.ParseTree(g, start, input, tree) ->
    &other: Core.Tree -> Core.ParseTree(f, startF, input, other) & {Core.allIn(Core.steps([tree], 0n), liftChain(chain, Core.steps([other], 0n))) == True{} : Bool}




def unusedInItems(items: +List<Core.Sym>, +id: Nat) -> Bool:
  match items:
    case Nil{}:
      True{}
    case Con{Core.Terminal{t}, rest}:
      unusedInItems(rest, id)
    case Con{Core.Nonterminal{+y, need}, rest}:
      Bool.and(Bool.not(Nat.is_eq(y, id)), unusedInItems(rest, id))




# ======== THE PRIMITIVES ========

# Is nonterminal `id` unused in the grammar: no production of it, no occurrence of it?
def unusedIn(+grammar: +List<Core.Production>, +id: Nat) -> Bool:
  match grammar:
    case Nil{}:
      True{}
    case Con{Core.Production{+x, +rhs}, rest}:
      Bool.and(Bool.not(Nat.is_eq(x, id)), Bool.and(unusedInItems(rhs, id), unusedIn(rest, id)))




# The grammar with production p given the left side `dead`: it stays in place, unusable.
def kill(grammar: +List<Core.Production>, p: Nat, +dead: Nat) -> +List<Core.Production>:
  match grammar p:
    case Nil{} _:
      []
    case Con{Core.Production{x, +rhs}, rest} 0n:
      Core.Production{dead, rhs} <> rest
    case Con{+q, rest} 1n+n:
      q <> kill(rest, n, dead)




# Rules at dots from+1 … from+n of F's production p, for dots to+1 … to+n of G's production q.
def shifted(n: Nat, +p: Nat, +from: Nat, +q: Nat, +to: Nat, +how: How) -> +List<Rule>:
  match n:
    case 0n:
      []
    case 1n+m:
      Rule{p, 1n+from, q, 1n+to, how} <> shifted(m, p, 1n+from, q, 1n+to, how)









# β reads nothing: Y's step and the step after Y start where F's first step (or only step) does.
def startRules(c: Nat, +pk: Nat, +q: Nat, +p: Nat) -> +List<Rule>:
  match c:
    case 0n:
      [Rule{pk, 0n, q, 0n, AtStart{}}, Rule{pk, 0n, p, 1n, AtStart{}}]
    case 1n+cc:
      [Rule{pk, 1n, q, 0n, AtStart{}}, Rule{pk, 1n, p, 1n, AtStart{}}]




# The rules of one inlined alternate: F's production pk = β γ for G's production p = Y γ and Y's
# production q = β, with |β| = b and |γ| = c.
def inlineRules(+pk: Nat, +q: Nat, +p: Nat, b: Nat, +c: Nat) -> +List<Rule>:
  match b:
    case 0n:
      List.append(&2, Rule, startRules(c, pk, q, p), shifted(c, pk, 0n, p, 1n, Same{}))
    case 1n+bb:
      +b1 = {1n+bb : Nat}
      List.append(&2, Rule, shifted(b1, pk, 0n, q, 0n, Same{}),
        Rule{pk, b1, p, 1n, Through{}} <> shifted(c, pk, b1, p, 1n, Same{}))




# The left side of production p (0 past the end).
def lhsAt(grammar: +List<Core.Production>, p: Nat) -> Nat:
  match grammar p:
    case Nil{} _:
      0n
    case Con{Core.Production{+x, rhs}, rest} 0n:
      x
    case Con{q, rest} 1n+n:
      lhsAt(rest, n)








def dropN(n: Nat, xs: +List<Core.Sym>) -> +List<Core.Sym>:
  match n xs:
    case 0n _:
      xs
    case 1n+m Nil{}:
      []
    case 1n+m Con{x, rest}:
      dropN(m, rest)




# --- abstract ---

# N's productions: the productions ps of X without their first a items (the shared prefix α).
def absProds(ps: +List<Nat>, +grammar: +List<Core.Production>, +n: Nat, +a: Nat) -> +List<Core.Production>:
  match ps:
    case Nil{}:
      []
    case Con{+p, rest}:
      Core.Production{n, dropN(a, Core.rhsOf(grammar, p))} <> absProds(rest, grammar, n, a)




# Their rules, for the t-th of ps (counted from t0) at size + 1 + t: X = α N's steps over α stand
# for p's, and N's steps join the step of α's last item (at dot a of production `size`).
def absRules(ps: +List<Nat>, +grammar: +List<Core.Production>, +a: Nat, +size: Nat, +t0: Nat) -> +List<Rule>:
  match ps:
    case Nil{}:
      []
    case Con{+p, rest}:
      List.append(&2, Rule, List.append(&2, Rule, shifted(a, size, 0n, p, 0n, Same{}),
          shifted(List.length(&2, Core.Sym, dropN(a, Core.rhsOf(grammar, p))), Nat.add(size, 1n+t0), 0n, p, a, Joined{size, a})),
        absRules(rest, grammar, a, size, 1n+t0))




def takeN(n: Nat, xs: +List<Core.Sym>) -> +List<Core.Sym>:
  match n xs:
    case 0n _:
      []
    case 1n+m Nil{}:
      []
    case 1n+m Con{+x, rest}:
      x <> takeN(m, rest)




def killAll(ps: +List<Nat>, grammar: +List<Core.Production>, +dead: Nat) -> +List<Core.Production>:
  match ps:
    case Nil{}:
      grammar
    case Con{+p, rest}:
      killAll(rest, kill(grammar, p, dead), dead)




# Are two right sides alike, item by item (needs included)?
def needEq(a: Core.Need, b: Core.Need) -> Bool:
  match a b:
    case Core.Anything{} Core.Anything{}:
      True{}
    case Core.Something{} Core.Something{}:
      True{}
    case Core.Nothing{} Core.Nothing{}:
      True{}
    case _ _:
      False{}

def symEq(a: Core.Sym, b: Core.Sym) -> Bool:
  match a b:
    case Core.Terminal{k1} Core.Terminal{k2}:
      Nat.is_eq(k1, k2)
    case Core.Nonterminal{i1, n1} Core.Nonterminal{i2, n2}:
      Bool.and(Nat.is_eq(i1, i2), needEq(n1, n2))
    case _ _:
      False{}

def symsEq(a: +List<Core.Sym>, b: +List<Core.Sym>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Bool.and(symEq(x, y), symsEq(xs, ys))
    case _ _:
      False{}




# Every production of ps is one of X's and starts with α.
def shares(ps: +List<Nat>, +g: +List<Core.Production>, +x: Nat, +a: Nat, +alpha: +List<Core.Sym>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      Bool.and(Bool.and(Core.lhsIs(g, p, x), symsEq(takeN(a, Core.rhsOf(g, p)), alpha)), shares(rest, g, x, a, alpha))




# The new grammar, for ps = p0 rest.
def abstracted(+g: +List<Core.Production>, +x: Nat, +p0: Nat, +rest: +List<Nat>, +a: Nat, +n: Nat, +dead: Nat) -> +List<Core.Production>:
  List.append(&2, Core.Production, killAll(p0 <> rest, g, dead),
    Core.Production{x, List.append(&2, Core.Sym, takeN(a, Core.rhsOf(g, p0)), [Core.Nonterminal{n, Core.Anything{}}])} <> absProds(p0 <> rest, g, n, a))




def abstractAt(ps: +List<Nat>, +grammar: +List<Core.Production>, +x: Nat, +a: Nat, +n: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  match ps:
    case Nil{}:
      (grammar, StepMap{List.length(&2, Core.Production, grammar), []})
    case Con{+p, +rest}:
      +size = {List.length(&2, Core.Production, grammar) : Nat}
      (abstracted(grammar, x, p, rest, a, n, dead), StepMap{size, absRules(p <> rest, grammar, a, size, 0n)})




# ABSTRACT the productions ps of X (all with the first a items alike, a ≥ 1) into X = α N and
# N = γ₁ | … | γₘ, with N the new nonterminal n: F and the map back to G.
def abstract(+grammar: +List<Core.Production>, +x: Nat, +ps: +List<Nat>, +a: Nat, +n: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  abstractAt(ps, grammar, x, a, n, dead)


# --- inline ---

# The left side of a new production: X for a production of y, else dead.
def lhsFor(isY: Bool, +x: Nat, +dead: Nat) -> Nat:
  match isY:
    case True{}:
      x
    case False{}:
      dead


# The new productions for X = Y γ: one per production q of G, at size + q, X = (q's right side) γ
# when q is a production of y, else dead. Placing them by q keeps the map simple.
def inlineBlock(grammar: +List<Core.Production>, +y: Nat, +x: Nat, +gamma: +List<Core.Sym>, +dead: Nat) -> +List<Core.Production>:
  match grammar:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      Core.Production{lhsFor(Nat.is_eq(lhs, y), x, dead), List.append(&2, Core.Sym, rhs, gamma)} <> inlineBlock(rest, y, x, gamma, dead)


def rulesIf(isY: Bool, +n: Nat, +q: Nat, +p: Nat, +b: Nat, +c: Nat) -> +List<Rule>:
  match isY:
    case True{}:
      inlineRules(n, q, p, b, c)
    case False{}:
      []


# The rules of the new productions, for G's productions from number q on.
def inlineBlockRules(grammar: +List<Core.Production>, +y: Nat, +p: Nat, +c: Nat, +size: Nat, +q: Nat) -> +List<Rule>:
  match grammar:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      List.append(&2, Rule, rulesIf(Nat.is_eq(lhs, y), Nat.add(size, q), q, p, List.length(&2, Core.Sym, rhs), c),
        inlineBlockRules(rest, y, p, c, size, 1n+q))


# The new grammar, for p's right side Y γ.
def inlined(+g: +List<Core.Production>, +p: Nat, +y: Nat, +gamma: +List<Core.Sym>, +dead: Nat) -> +List<Core.Production>:
  List.append(&2, Core.Production, kill(g, p, dead), inlineBlock(g, y, lhsAt(g, p), gamma, dead))


def inlineAt(rhs: +List<Core.Sym>, +grammar: +List<Core.Production>, +p: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  match rhs:
    case Con{Core.Nonterminal{+y, Core.Anything{}}, +gamma}:
      (inlined(grammar, p, y, gamma, dead),
        StepMap{List.length(&2, Core.Production, grammar), inlineBlockRules(grammar, y, p, List.length(&2, Core.Sym, gamma), List.length(&2, Core.Production, grammar), 0n)})
    case _:
      (grammar, StepMap{List.length(&2, Core.Production, grammar), []})


# INLINE production p = X = Y γ (Y read with need Anything): F and the map back to G. Anything
# else (p is not of that shape) leaves the grammar as it is.
def inline(+grammar: +List<Core.Production>, +p: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  inlineAt(Core.rhsOf(grammar, p), grammar, p, dead)


# --- group ---

# B = β at (pb, d) stands for the base's step at (p, d); an empty β has its step at dot 0.
def sameRules(n: Nat, +pb: Nat, +p: Nat) -> +List<Rule>:
  match n:
    case 0n:
      [Rule{pb, 0n, p, 0n, Same{}}]
    case 1n+m:
      shifted(1n+m, pb, 0n, p, 0n, Same{})

# The rules of B's productions, for the t-th of ps (counted from t0) at size + 1 + t.
def groupRules(ps: +List<Nat>, +grammar: +List<Core.Production>, +size: Nat, +t0: Nat) -> +List<Rule>:
  match ps:
    case Nil{}:
      []
    case Con{+p, rest}:
      List.append(&2, Rule, sameRules(List.length(&2, Core.Sym, Core.rhsOf(grammar, p)), Nat.add(size, 1n+t0), p), groupRules(rest, grammar, size, 1n+t0))

def groupAt(ps: +List<Nat>, +grammar: +List<Core.Production>, +x: Nat, +b: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  match ps:
    case Nil{}:
      (grammar, StepMap{List.length(&2, Core.Production, grammar), []})
    case Con{+p, +rest}:
      +size = {List.length(&2, Core.Production, grammar) : Nat}
      (abstracted(grammar, x, p, rest, 0n, b, dead), StepMap{size, groupRules(p <> rest, grammar, size, 0n)})

# GROUP the productions ps of X into X = B and B = β₁ | … | βₘ, B the new nonterminal b: what
# abstract makes with nothing shared, but B starts where X does, so its steps stand for the same
# steps (Same).
def group(+grammar: +List<Core.Production>, +x: Nat, +ps: +List<Nat>, +b: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  groupAt(ps, grammar, x, b, dead)

# --- loop ---

# LOOP X = B | X R (productions pb and pr) into X = B L, L = R L | ε, L the new nonterminal l,
# at |G|, |G| + 1, |G| + 2: the left recursion of X as a right recursion of L. X = B L's step
# after B stands for X = B's (Same); L = R L's step after R stands for the steps of X = X R,
# from the start of the X node the round extends (Rooted, RootedHead).
def loop(+grammar: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +l: Nat, +dead: Nat) -> +List<Core.Production> & StepMap:
  +size = {List.length(&2, Core.Production, grammar) : Nat}
  (List.append(&2, Core.Production, killAll([pb, pr], grammar, dead),
     [Core.Production{x, List.append(&2, Core.Sym, Core.rhsOf(grammar, pb), [Core.Nonterminal{l, Core.Anything{}}])},
      Core.Production{l, List.append(&2, Core.Sym, dropN(1n, Core.rhsOf(grammar, pr)), [Core.Nonterminal{l, Core.Anything{}}])},
      Core.Production{l, []}]),
   StepMap{size, [Rule{size, 1n, pb, 1n, Same{}}, Rule{1n+size, 1n, pr, 2n, Rooted{size, 1n+size}}, Rule{1n+size, 1n, pr, 1n, RootedHead{size, 1n+size}}]})


# ======== A FACTORING, AS DATA ========

# One primitive, as its function takes it.
type Prim is Data:
  Inline{p: Nat, dead: Nat}
  Abstract{x: Nat, ps: +List<Nat>, a: Nat, n: Nat, dead: Nat}
  Group{x: Nat, ps: +List<Nat>, b: Nat, dead: Nat}
  Loop{x: Nat, pb: Nat, pr: Nat, l: Nat, dead: Nat}

def applyPrim(+prim: Prim, +grammar: +List<Core.Production>) -> +List<Core.Production> & StepMap:
  match prim:
    case Inline{+p, +dead}:
      inline(grammar, p, dead)
    case Abstract{+x, +ps, +a, +n, +dead}:
      abstract(grammar, x, ps, a, n, dead)
    case Group{+x, +ps, +b, +dead}:
      group(grammar, x, ps, b, dead)
    case Loop{+x, +pb, +pr, +l, +dead}:
      loop(grammar, x, pb, pr, l, dead)

def grammarPart(r: +List<Core.Production> & StepMap) -> +List<Core.Production>:
  match r:
    case (+g, m):
      g

def mapPart(r: +List<Core.Production> & StepMap) -> StepMap:
  match r:
    case (g, +m):
      m

# The grammar the primitives make, applied first to last.
def grammarOf(prims: +List<Prim>, +grammar: +List<Core.Production>) -> +List<Core.Production>:
  match prims:
    case Nil{}:
      grammar
    case Con{+prim, rest}:
      grammarOf(rest, grammarPart(applyPrim(prim, grammar)))

# Their maps back, the first one first: liftChain applies the last one first.
def chainOf(prims: +List<Prim>, +grammar: +List<Core.Production>) -> +List<StepMap>:
  match prims:
    case Nil{}:
      []
    case Con{+prim, rest}:
      mapPart(applyPrim(prim, grammar)) <> chainOf(rest, grammarPart(applyPrim(prim, grammar)))

# What inline asks: production p is X = Y γ with Y read with need Anything, X is not Y, and dead
# is neither.
def inlineOkAt(rhs: +List<Core.Sym>, +x: Nat, +dead: Nat) -> Bool:
  match rhs:
    case Con{Core.Nonterminal{+y, Core.Anything{}}, gamma}:
      Bool.and(Bool.not(Nat.is_eq(x, y)), Bool.and(Bool.not(Nat.is_eq(dead, x)), Bool.not(Nat.is_eq(dead, y))))
    case _:
      False{}

# What abstract asks: at least one production, all of X, sharing their first a ≥ 1 items.
def abstractOkAt(ps: +List<Nat>, a: Nat, +grammar: +List<Core.Production>, +x: Nat) -> Bool:
  match ps a:
    case Con{+p0, +rest} 1n+(+a0):
      Bool.and(shares(p0 <> rest, grammar, x, 1n+a0, takeN(1n+a0, Core.rhsOf(grammar, p0))),
        Nat.is_eq(List.length(&2, Core.Sym, takeN(1n+a0, Core.rhsOf(grammar, p0))), 1n+a0))
    case _ _:
      False{}

# What group asks: at least one production, all of X.
def groupOkAt(ps: +List<Nat>, +grammar: +List<Core.Production>, +x: Nat) -> Bool:
  match ps:
    case Con{+p0, +rest}:
      shares(p0 <> rest, grammar, x, 0n, [])
    case Nil{}:
      False{}

# What loop asks: X = B (one item) and X = X R are X's only productions, two of them, and
# every production of R starts with a terminal, so a round reads at least one token.
def oneItem(rhs: +List<Core.Sym>) -> Bool:
  match rhs:
    case Con{s, Nil{}}:
      True{}
    case _:
      False{}

def startsT(rhs: +List<Core.Sym>) -> Bool:
  match rhs:
    case Con{Core.Terminal{t}, rest}:
      True{}
    case _:
      False{}

# Every production of r starts with a terminal.
def roundsRead(grammar: +List<Core.Production>, +r: Nat) -> Bool:
  match grammar:
    case Nil{}:
      True{}
    case Con{Core.Production{+lhs, +rhs}, rest}:
      Bool.and(Bool.or(Bool.not(Nat.is_eq(lhs, r)), startsT(rhs)), roundsRead(rest, r))

def recShape(rhs: +List<Core.Sym>, +x: Nat, +grammar: +List<Core.Production>) -> Bool:
  match rhs:
    case Con{Core.Nonterminal{+y, nx}, Con{Core.Nonterminal{+r, nr}, Nil{}}}:
      Bool.and(Nat.is_eq(y, x), roundsRead(grammar, r))
    case _:
      False{}

# Every production of x, from number i on, is pb or pr.
def onlyTwo(grammar: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat, +i: Nat) -> Bool:
  match grammar:
    case Nil{}:
      True{}
    case Con{Core.Production{+lhs, rhs}, rest}:
      Bool.and(Bool.or(Bool.not(Nat.is_eq(lhs, x)), Bool.or(Nat.is_eq(i, pb), Nat.is_eq(i, pr))), onlyTwo(rest, x, pb, pr, 1n+i))

def loopOkAt(+grammar: +List<Core.Production>, +x: Nat, +pb: Nat, +pr: Nat) -> Bool:
  Bool.and(Bool.and(Core.lhsIs(grammar, pb, x), Core.lhsIs(grammar, pr, x)),
    Bool.and(Bool.and(Bool.not(Nat.is_eq(pb, pr)), oneItem(Core.rhsOf(grammar, pb))),
      Bool.and(recShape(Core.rhsOf(grammar, pr), x, grammar), onlyTwo(grammar, x, pb, pr, 0n))))

# What each primitive asks of the grammar it is applied to.
def primOk(+prim: Prim, +grammar: +List<Core.Production>) -> Bool:
  match prim:
    case Inline{+p, +dead}:
      inlineOkAt(Core.rhsOf(grammar, p), lhsAt(grammar, p), dead)
    case Abstract{+x, +ps, +a, +n, +dead}:
      abstractOkAt(ps, a, grammar, x)
    case Group{+x, +ps, +b, +dead}:
      groupOkAt(ps, grammar, x)
    case Loop{+x, +pb, +pr, +l, +dead}:
      loopOkAt(grammar, x, pb, pr)

def okPrims(prims: +List<Prim>, +grammar: +List<Core.Production>) -> Bool:
  match prims:
    case Nil{}:
      True{}
    case Con{+prim, rest}:
      Bool.and(primOk(prim, grammar), okPrims(rest, grammarPart(applyPrim(prim, grammar))))

# LEFT RECURSION AS A LOOP, as primitives: X = β₁ | … | X α₁ | … (bases bs, recursive
# alternates ts, all starting with X alike) becomes X = B L, B = β₁ | …, L = R L | ε,
# R = α₁ | …: group the bases, abstract the leading X of the others, loop.
def leftLoop(+grammar: +List<Core.Production>, +x: Nat, +bs: +List<Nat>, +ts: +List<Nat>, +b: Nat, +r: Nat, +l: Nat, +dead: Nat) -> +List<Prim>:
  +size = {List.length(&2, Core.Production, grammar) : Nat}
  +size1 = {Nat.add(size, 1n+List.length(&2, Nat, bs)) : Nat}
  [Group{x, bs, b, dead}, Abstract{x, ts, 1n, r, dead}, Loop{x, size, size1, l, dead}]
