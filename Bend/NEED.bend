import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./TABLES2.bend as T2
import ./PREDICT.bend as Pr
import ./VIEW.bend as View

# NEED-AWARE SEEDING (LazyCNP.md, section 5). A call is started with the productions its
# caller's need admits: a caller that must read something gets only the productions whose FIRST
# holds the next token; any other caller also those that start through FOLLOW. A cluster's
# productions are the union of what its callers asked for, the root's those of a caller that
# accepts anything. tinyGLL and ApusApus seed this way (`seededEmptyAlternatives`).
#
# The check below asks the seeds of every return edge, by the edge's need, instead of the seeds
# of every cluster; `PROOF_NEED.bend` shows that a state passing it holds every step of every
# parse tree, and that the predictor made from the tables admits every node of one by its need.

# ======== THE PREDICTOR ========

# Blind: any predictor of GLL.bend, whatever the need. ByNeed: the predict sets, for a caller
# that must read something the FIRST sets of the right sides, and for every slot the tokens that
# can continue after it (FIRST of the rest, and FOLLOW when the rest can read nothing): a caller
# is resumed only before one of those (ApusApus's `continuationViable`).
type NPred is Data:
  Blind{pred: Gll.Pred}
  ByNeed{sets: +List<+List<Maybe<&2, Nat>>>, starts: +List<+List<Maybe<&2, Nat>>>, conts: +List<+List<+List<Maybe<&2, Nat>>>>}
  ByNeed2{sets2: +List<+List<T2.TokPair>>, starts2: +List<+List<T2.TokPair>>, conts2: +List<+List<+List<T2.TokPair>>>}

def admitsNeed(need: Core.Need, +sets: +List<+List<Maybe<&2, Nat>>>, +starts: +List<+List<Maybe<&2, Nat>>>, +index: Nat, +tok: Maybe<&2, Nat>) -> Bool:
  match need:
    case Core.Something{}:
      Gll.tokIn(tok, Gll.setAt(starts, index))
    case Core.Anything{}:
      Gll.tokIn(tok, Gll.setAt(sets, index))
    case Core.Nothing{}:
      Gll.tokIn(tok, Gll.setAt(sets, index))

def admitsNeed2(need: Core.Need, +sets: +List<+List<T2.TokPair>>, +starts: +List<+List<T2.TokPair>>, +index: Nat, +la: T2.TokPair) -> Bool:
  match need:
    case Core.Something{}:
      T2.pairIn(la, T2.setAt2(starts, index))
    case Core.Anything{}:
      T2.pairIn(la, T2.setAt2(sets, index))
    case Core.Nothing{}:
      T2.pairIn(la, T2.setAt2(sets, index))

# Does the predictor start production `index` for a caller with this need, before the
# lookahead la (the next token, and the one after it)?
def admitsBy(npred: NPred, +need: Core.Need, +index: Nat, +la: T2.TokPair) -> Bool:
  match npred:
    case Blind{+pred}:
      Gll.admits(pred, index, T2.nowOf(la))
    case ByNeed{+sets, +starts, conts}:
      admitsNeed(need, sets, starts, index, T2.nowOf(la))
    case ByNeed2{+sets2, +starts2, conts2}:
      admitsNeed2(need, sets2, starts2, index, la)

def contsAt(xs: +List<+List<+List<Maybe<&2, Nat>>>>, n: Nat) -> +List<+List<Maybe<&2, Nat>>>:
  match xs n:
    case Nil{} _:
      []
    case Con{+x, rest} 0n:
      x
    case Con{x, +rest} 1n+(+m):
      contsAt(rest, m)

# May a caller waiting at dot e of production q be resumed before tok?
def conts2At(xs: +List<+List<+List<T2.TokPair>>>, n: Nat) -> +List<+List<T2.TokPair>>:
  match xs n:
    case Nil{} _:
      []
    case Con{+x, rest} 0n:
      x
    case Con{x, +rest} 1n+(+m):
      conts2At(rest, m)

# May a caller waiting at dot e of production q be resumed before the lookahead la?
def contAdmits(npred: NPred, +q: Nat, +e: Nat, +la: T2.TokPair) -> Bool:
  match npred:
    case Blind{pred}:
      True{}
    case ByNeed{sets, starts, +conts}:
      Gll.tokIn(T2.nowOf(la), Gll.setAt(contsAt(conts, q), e))
    case ByNeed2{sets2, starts2, +conts2}:
      T2.pairIn(la, T2.setAt2(conts2At(conts2, q), e))

# The descriptors that start nonterminal x's productions at i for a caller with this need.
def productionsBy(grammar: +List<Core.Production>, +npred: NPred, +need: Core.Need, +tok: T2.TokPair, +x: Nat, +index: Nat, +i: Nat) -> +List<Gll.Desc>:
  match grammar:
    case Nil{}:
      []
    case Con{Core.Production{lhs, rhs}, rest}:
      Gll.keepDesc(Bool.and(admitsBy(npred, need, index, tok), Nat.is_eq(lhs, x)), Gll.Desc{index, 0n, i, i}, productionsBy(rest, npred, need, tok, x, 1n+index, i))

# The FIRST set of every production's right side, in grammar order.
def startsOf(prods: +List<Core.Production>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>) -> +List<+List<Maybe<&2, Nat>>>:
  match prods:
    case Nil{}:
      []
    case Con{Core.Production{lhs, +rhs}, rest}:
      T.someAll(T.firstOfItems(rhs, firsts, nulls)) <> startsOf(rest, firsts, nulls)

# What can continue after each dot of a right side: the predict set of the rest.
def suffixSets(+x: Nat, items: +List<Core.Sym>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>) -> +List<+List<Maybe<&2, Nat>>>:
  match items:
    case Nil{}:
      [T.predictOf(x, [], firsts, follows, nulls)]
    case Con{+s, +rest}:
      T.predictOf(x, s <> rest, firsts, follows, nulls) <> suffixSets(x, rest, firsts, follows, nulls)

# What can continue after each dot of a right side, two tokens: the admitted pairs of the rest.
def suffix2Sets(+x: Nat, items: +List<Core.Sym>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +follow2: +List<T2.PairFact>, +nulls: +List<Nat>) -> +List<+List<T2.TokPair>>:
  match items:
    case Nil{}:
      [T2.predict2Of(x, [], pairs, ones, firsts, follows, follow2, nulls)]
    case Con{+s, +rest}:
      T2.predict2Of(x, s <> rest, pairs, ones, firsts, follows, follow2, nulls) <> suffix2Sets(x, rest, pairs, ones, firsts, follows, follow2, nulls)

def conts2Of(prods: +List<Core.Production>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +follow2: +List<T2.PairFact>, +nulls: +List<Nat>) -> +List<+List<+List<T2.TokPair>>>:
  match prods:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      suffix2Sets(lhs, rhs, pairs, ones, firsts, follows, follow2, nulls) <> conts2Of(rest, pairs, ones, firsts, follows, follow2, nulls)

def contsOf(prods: +List<Core.Production>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>) -> +List<+List<+List<Maybe<&2, Nat>>>>:
  match prods:
    case Nil{}:
      []
    case Con{Core.Production{+lhs, +rhs}, rest}:
      suffixSets(lhs, rhs, firsts, follows, nulls) <> contsOf(rest, firsts, follows, nulls)

# The LL(2) predictor: the pairs of TABLES2.bend instead of the predict sets.
def byNeed2Of(+grammar: +List<Core.Production>, +pairs: +List<T2.PairFact>, +ones: +List<T.FirstFact>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +follow2: +List<T2.PairFact>, +nulls: +List<Nat>) -> NPred:
  ByNeed2{T2.predict2Sets(grammar, pairs, ones, firsts, follows, follow2, nulls), T2.start2Sets(grammar, pairs, ones, firsts, follows, nulls), conts2Of(grammar, pairs, ones, firsts, follows, follow2, nulls)}

def byNeedOf(+grammar: +List<Core.Production>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>) -> NPred:
  ByNeed{Pr.predictSets(grammar, firsts, follows, nulls), startsOf(grammar, firsts, nulls), contsOf(grammar, firsts, follows, nulls)}

# ======== THE CHECK ========

# The seeds a return edge asks of its cluster: by the need of the occurrence it called.
def edgeSeeds(+grammar: +List<Core.Production>, +npred: NPred, +input: +List<Nat>, key: Gll.CKey, edge: Gll.Edge, +s: Gll.GState) -> Bool:
  match key edge:
    case Gll.CKey{+x, +i} Gll.Edge{+q, +d, +k}:
      Check.allSeen(productionsBy(grammar, npred, Gll.needAt(grammar, q, d), T2.laAt(input, i), x, 0n, i), s)

def allSeeded(rs: +List<Gll.Ret>, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Gll.Ret{+key, +edge}, rest}:
      Bool.and(edgeSeeds(grammar, npred, input, key, edge, s), allSeeded(rest, npred, grammar, input, s))

# A return edge at a pop of its cluster: resumed when the need holds and the token at the pop
# can continue the caller.
def edgeOkN(edge: Gll.Edge, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +kc: Nat, +j: Nat, +s: Gll.GState) -> Bool:
  match edge:
    case Gll.Edge{+index, +dot, +k}:
      Check.resumeOk(Bool.and(Gll.needHolds(Gll.needAt(grammar, index, dot), kc, j), contAdmits(npred, index, 1n+dot, T2.laAt(input, j))), index, dot, k, kc, j, s)

def hitOkN(hit: Bool, +edge: Gll.Edge, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +kc: Nat, +j: Nat, +s: Gll.GState) -> Bool:
  match hit:
    case True{}:
      edgeOkN(edge, npred, grammar, input, kc, j, s)
    case False{}:
      True{}

def edgePopsN(pops: +List<Gll.Pop>, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, key: Gll.CKey, +edge: Gll.Edge, +s: Gll.GState) -> Bool:
  match pops key:
    case Nil{} _:
      True{}
    case Con{Gll.Pop{+k2, +j}, rest} Gll.CKey{+x, +kc}:
      Bool.and(hitOkN(Gll.keyEq(Gll.CKey{x, kc}, k2), edge, npred, grammar, input, kc, j, s), edgePopsN(rest, npred, grammar, input, Gll.CKey{x, kc}, edge, s))

def allReturnsN(rs: +List<Gll.Ret>, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +pops: +List<Gll.Pop>, +s: Gll.GState) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Gll.Ret{+key, +edge}, rest}:
      Bool.and(edgePopsN(pops, npred, grammar, input, key, edge, s), allReturnsN(rest, npred, grammar, input, pops, s))

# Closed, with every return edge's seeds by its need, and its resumes where they can continue.
def closedByNeed(+npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> Bool:
  Bool.and(Check.allDescs(Check.seenOf(s), grammar, input, s),
    Bool.and(allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), allSeeded(Check.returnsOf(s), npred, grammar, input, s)))

# The root: its cluster, and its seeds for a caller that accepts anything.
def rootSeeded(+npred: NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState) -> Bool:
  Bool.and(Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)), Check.allSeen(productionsBy(grammar, npred, Core.Anything{}, T2.laAt(input, 0n), start, 0n, 0n), s))

# Hand out the steps of a state that passes the check.
def checkedBy(+npred: NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState) -> Maybe<&2, +List<Core.Bsr>>:
  Check.checkPick(Bool.and(closedByNeed(npred, grammar, input, s), rootSeeded(npred, grammar, start, input, s)), s)

# Every node of the forest (the children of production p from dot d on) is admitted by the
# predictor for the need of its item, and the token after it can continue p.
def admitsAllN(f: +List<Core.Tree>, items: +List<Core.Sym>, +p: Nat, +d: Nat, +grammar: +List<Core.Production>, +npred: NPred, +input: +List<Nat>, +k: Nat) -> Bool:
  match f items:
    case Nil{} _:
      True{}
    case Con{Core.Leaf{a}, +ts} Con{Core.Terminal{t}, +rest}:
      admitsAllN(ts, rest, p, 1n+d, grammar, npred, input, 1n+k)
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{x, +need}, +rest}:
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      Bool.and(Bool.and(admitsBy(npred, need, q, T2.laAt(input, k)), contAdmits(npred, p, 1n+d, T2.laAt(input, far))),
        Bool.and(admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, npred, input, k), admitsAllN(ts, rest, p, 1n+d, grammar, npred, input, far)))
    case Con{Core.Leaf{a}, ts} Nil{}:
      True{}
    case Con{Core.Leaf{a}, ts} Con{Core.Nonterminal{x, need}, rest}:
      True{}
    case Con{Core.Node{q, ch}, ts} Nil{}:
      True{}
    case Con{Core.Node{q, ch}, ts} Con{Core.Terminal{t}, rest}:
      True{}

# The root's node is admitted for a caller that accepts anything, and its children as above.
def admitsRoot(tree: Core.Tree, +grammar: +List<Core.Production>, +npred: NPred, +input: +List<Nat>) -> Bool:
  match tree:
    case Core.Leaf{a}:
      True{}
    case Core.Node{+q, +ch}:
      Bool.and(admitsBy(npred, Core.Anything{}, q, T2.laAt(input, 0n)), admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, npred, input, 0n))

# ======== THE VIEW BY NEED ========
#
# A set of steps, as a state: their descriptors, the root's seeds, and the seeds every return
# edge asks for, grown round by round (seeds call clusters whose edges ask for more seeds) until
# a round adds nothing. Each descriptor is kept once: a left-recursive seed asks for itself again.

def seedsByReturns(rs: +List<Gll.Ret>, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>) -> +List<Gll.Desc>:
  match rs:
    case Nil{}:
      []
    case Con{Gll.Ret{Gll.CKey{+x, +i}, Gll.Edge{+q, +d, +k}}, rest}:
      List.append(&2, Gll.Desc, productionsBy(grammar, npred, Gll.needAt(grammar, q, d), T2.laAt(input, i), x, 0n, i), seedsByReturns(rest, npred, grammar, input))

def addIf(seen: Bool, +x: Gll.Desc, xs: +List<Gll.Desc>) -> +List<Gll.Desc>:
  match seen:
    case True{}:
      xs
    case False{}:
      x <> xs

# The descriptors of `xs` not in `known`, each once.
def newDescs(xs: +List<Gll.Desc>, +known: +List<Gll.Desc>) -> +List<Gll.Desc>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      +later = {newDescs(rest, known) : +List<Gll.Desc>}
      addIf(Bool.or(Gll.descIn(x, known), Gll.descIn(x, later)), x, later)

def isNilD(xs: +List<Gll.Desc>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      False{}

def pickDescs(done: Bool, +a: +List<Gll.Desc>, b: +List<Gll.Desc>) -> +List<Gll.Desc>:
  match done:
    case True{}:
      a
    case False{}:
      b

def growSeeds(fuel: Nat, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +ds: +List<Gll.Desc>) -> +List<Gll.Desc>:
  match fuel:
    case 0n:
      ds
    case 1n+f:
      +more = {newDescs(seedsByReturns(View.returnsOf(ds, grammar), npred, grammar, input), ds) : +List<Gll.Desc>}
      pickDescs(isNilD(more), ds, growSeeds(f, npred, grammar, input, List.append(&2, Gll.Desc, more, ds)))

def viewBy(fuel: Nat, +npred: NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Gll.GState:
  +base = {newDescs(List.append(&2, Gll.Desc, View.stepDescs(steps), productionsBy(grammar, npred, Core.Anything{}, T2.laAt(input, 0n), start, 0n, 0n)), []) : +List<Gll.Desc>}
  +ds = {growSeeds(fuel, npred, grammar, input, base) : +List<Gll.Desc>}
  Gll.GState{ds, [], Gll.CKey{start, 0n} <> View.callsOf(ds, grammar, []), View.returnsOf(ds, grammar), View.popsOf(ds, grammar), steps}

# HAND OUT A SET OF STEPS when its view by need passes the check: however it was computed, it
# then holds every step of every parse tree (PROOF_NEED.bend, `need_every_parse_step`).
def checkBy(fuel: Nat, +npred: NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  checkedBy(npred, grammar, start, input, viewBy(fuel, npred, grammar, start, input, steps))

# With the tables grown with `fuel` rounds, handed out only when they are closed.
def tablesPick(ok: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +npred: NPred, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  match ok:
    case True{}:
      checkBy(fuel, npred, grammar, start, input, steps)
    case False{}:
      None{}

def checkByTables(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  tablesPick(Pr.tablesClosed(grammar, start, nulls, firsts, follows), f, grammar, start, input, byNeedOf(grammar, firsts, follows, nulls), steps)

# The same with two tokens of lookahead (TABLES2.bend), as ApusApus predicts: handed out only
# when the LL(1) and the LL(2) tables are closed (`need2_every_parse_step`).
def checkByTables2(fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> Maybe<&2, +List<Core.Bsr>>:
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  +ones = T2.growOnes(f, grammar, nulls, [])
  +pairs = T2.growPairs(f, grammar, ones, firsts, nulls, [])
  +follow2 = T2.growFollow2(f, grammar, pairs, ones, firsts, follows, nulls, [T2.PairFact{start, T2.TokPair{None{}, None{}}}])
  tablesPick(Bool.and(Pr.tablesClosed(grammar, start, nulls, firsts, follows), T2.tables2Closed(grammar, start, pairs, ones, firsts, follows, follow2, nulls)),
    f, grammar, start, input, byNeed2Of(grammar, pairs, ones, firsts, follows, follow2, nulls), steps)

# ======== GLL, SEEDING BY NEED ========
#
# GLL.bend's engine with one rule changed: a call seeds the productions its caller's need
# admits, also when the cluster is already there (seeds already seen are ignored), so a
# cluster's seeds are the union of what its callers asked for. A reference engine for the
# examples (NEED_EX.bend), not part of the formalization: no law is about it, and it has no
# answer law. What the laws rest on is the check by need (`need_every_parse_step`), which
# checks steps however they were computed (STEPCHECK.bend: Swift Apus's).

def callPickBy(known: Bool, +grammar: +List<Core.Production>, +key: Gll.CKey, +edge: Gll.Edge, +seeds: +List<Gll.Desc>, s: Gll.GState) -> Gll.GState:
  match known s:
    case False{} Gll.GState{seen, todo, cs, rs, ps, ys}:
      Gll.withDescs(seeds, Gll.GState{seen, todo, key <> cs, Gll.Ret{key, edge} <> rs, ps, ys})
    case True{} Gll.GState{seen, todo, cs, rs, +ps, ys}:
      Gll.withDescs(seeds, Gll.resumePops(ps, grammar, key, edge, Gll.GState{seen, todo, cs, Gll.Ret{key, edge} <> rs, ps, ys}))

def callBy(+npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, s: Gll.GState) -> Gll.GState:
  match s:
    case Gll.GState{seen, todo, +cs, rs, ps, ys}:
      +key = {Gll.CKey{x, i} : Gll.CKey}
      callPickBy(Gll.keyIn(key, cs), grammar, key, Gll.Edge{q, d, k}, productionsBy(grammar, npred, Gll.needAt(grammar, q, d), T2.laAt(input, i), x, 0n, i), Gll.GState{seen, todo, cs, rs, ps, ys})

def stepItemBy(item: Maybe<&2, Core.Sym>, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +index: Nat, +dot: Nat, +k: Nat, +i: Nat, s: Gll.GState) -> Gll.GState:
  match item:
    case Some{Core.Terminal{+t}}:
      Gll.matchToken(Core.tokIs(Core.tokAt(input, i), t), index, dot, k, i, s)
    case Some{Core.Nonterminal{+x, need}}:
      callBy(npred, grammar, input, x, i, index, dot, k, s)
    case None{}:
      Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, index), k}, i, Gll.emptyIf(dot, index, k, i, s))

def stepBy(d: Gll.Desc, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, s: Gll.GState) -> Gll.GState:
  match d:
    case Gll.Desc{+index, +dot, +k, +i}:
      stepItemBy(Gll.nthSym(Core.rhsOf(grammar, index), dot), npred, grammar, input, index, dot, k, i, s)

def runBy(fuel: Nat, +npred: NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, s: Gll.GState) -> Gll.GRun:
  match fuel s:
    case 0n _:
      Gll.OutOfFuel{s}
    case 1n+f Gll.GState{seen, Nil{}, cs, rs, ps, ys}:
      Gll.GDone{Gll.GState{seen, [], cs, rs, ps, ys}}
    case 1n+f Gll.GState{seen, Con{d, rest}, cs, rs, ps, ys}:
      runBy(f, npred, grammar, input, stepBy(d, npred, grammar, input, Gll.GState{seen, rest, cs, rs, ps, ys}))

def parseBy(fuel: Nat, +npred: NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Gll.GRun:
  runBy(fuel, npred, grammar, input, Gll.withDescs(productionsBy(grammar, npred, Core.Anything{}, T2.laAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}))
