import Base
import ./SYNTAX.bend as Spec
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./TABLES2.bend as T2
import ./PREDICT.bend as Pr
import ./EBNF.bend as E
import ./NEED.bend as N

# CHECKING SWIFT APUS'S STEPS, NOT RECOMPUTING THEM (LazyCNP.md, section 5). Swift Apus's
# steps, mapped to the core grammar (towards Swift, EBNF.bend), are checked by the check by need
# (NEED.bend): when they pass, no step of a parse tree is missing (`need_every_parse_step`),
# however Swift computed them. When they do not, the report names the steps the GLL rules ask for
# and Swift lacks, in Swift's own slots: where Swift dropped work, not only that it did.
#
# Swift records no step of the productions the translation adds for shapes (H, K, E: `Hidden`),
# and of a loop's round only its link step. Those steps are completed first, untrusted: whatever
# the rules ask that Swift cannot record is added, round by round, and nothing else is. So when
# the check passes, every step of a parse tree that Swift can record is one Swift recorded.

# ======== SWIFT'S STEPS, IN THE CORE ========

def fromSeq(hit: Bool, +dot: Nat, +q: Nat, +i: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match hit:
    case True{}:
      [Core.Bsr{q, dot, i, k, j}]
    case False{}:
      []

def lastOf(path: +List<Nat>) -> Nat:
  match path:
    case Nil{}:
      0n
    case Con{+d, Nil{}}:
      d
    case Con{d, +rest}:
      lastOf(rest)

def slotIs(origin: E.Origin, +index: Nat, +path: +List<Nat>, +q: Nat, +i: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match origin:
    case E.Sequence{+index2, +path2}:
      fromSeq(Bool.and(Nat.is_eq(index, index2), Spec.pathEq(List.append(&2, Nat, path2, [lastOf(path)]), path)), lastOf(path), q, i, k, j)
    case E.Rounds{+index2, +link, +d}:
      fromSeq(Bool.and(Nat.is_eq(index, index2), Spec.pathEq(link, path)), d, q, i, k, j)
    case E.Hidden{}:
      []

# The core steps a Swift step stands for: one per production whose origin names its slot.
def fromSwiftAt(origins: +List<E.Origin>, +q: Nat, +index: Nat, +path: +List<Nat>, +i: Nat, +k: Nat, +j: Nat) -> +List<Core.Bsr>:
  match origins:
    case Nil{}:
      []
    case Con{+o, rest}:
      List.append(&2, Core.Bsr, slotIs(o, index, path, q, i, k, j), fromSwiftAt(rest, 1n+q, index, path, i, k, j))

def fromSwift(+origins: +List<E.Origin>, ys: +List<Spec.Bsr>) -> +List<Core.Bsr>:
  match ys:
    case Nil{}:
      []
    case Con{Spec.Bsr{Spec.Slot{+index, +path}, +i, +k, +j}, rest}:
      List.append(&2, Core.Bsr, fromSwiftAt(origins, 0n, index, path, i, k, j), fromSwift(origins, rest))

# ======== WHAT THE RULES ASK AND THE STEPS LACK ========

def lackStep(has: Bool, +b: Core.Bsr) -> +List<Core.Bsr>:
  match has:
    case True{}:
      []
    case False{}:
      [b]

def lackIf(ask: Bool, +b: Core.Bsr, +s: Gll.GState) -> +List<Core.Bsr>:
  match ask:
    case True{}:
      lackStep(Check.stepIn(b, s), b)
    case False{}:
      []

def emptyAsk(dot: Nat, +index: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> +List<Core.Bsr>:
  match dot:
    case 0n:
      lackStep(Check.stepIn(Core.Bsr{index, 0n, k, i, i}, s), Core.Bsr{index, 0n, k, i, i})
    case 1n+d:
      []

def itemAsks(item: Maybe<&2, Core.Sym>, +input: +List<Nat>, +index: Nat, +dot: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> +List<Core.Bsr>:
  match item:
    case Some{Core.Terminal{+t}}:
      lackIf(Core.tokIs(Core.tokAt(input, i), t), Core.Bsr{index, 1n+dot, k, i, 1n+i}, s)
    case Some{Core.Nonterminal{x, need}}:
      []
    case None{}:
      emptyAsk(dot, index, k, i, s)

def descAsks(ds: +List<Gll.Desc>, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> +List<Core.Bsr>:
  match ds:
    case Nil{}:
      []
    case Con{Gll.Desc{+q, +d, +k, +i}, rest}:
      List.append(&2, Core.Bsr, itemAsks(Gll.nthSym(Core.rhsOf(grammar, q), d), input, q, d, k, i, s), descAsks(rest, grammar, input, s))

# The resumed steps every return edge asks at every pop of its cluster.
def popAsks(pops: +List<Gll.Pop>, +npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +key: Gll.CKey, +edge: Gll.Edge, +s: Gll.GState) -> +List<Core.Bsr>:
  match pops key edge:
    case Nil{} _ _:
      []
    case Con{Gll.Pop{+k2, +j}, rest} Gll.CKey{+x, +kc} Gll.Edge{+q, +d, +k}:
      List.append(&2, Core.Bsr, lackIf(Bool.and(Gll.keyEq(Gll.CKey{x, kc}, k2), Bool.and(Gll.needHolds(Gll.needAt(grammar, q, d), kc, j), N.contAdmits(npred, q, 1n+d, T2.laAt(input, j)))), Core.Bsr{q, 1n+d, k, kc, j}, s),
        popAsks(rest, npred, grammar, input, Gll.CKey{x, kc}, Gll.Edge{q, d, k}, s))

def retAsks(rs: +List<Gll.Ret>, +npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +pops: +List<Gll.Pop>, +s: Gll.GState) -> +List<Core.Bsr>:
  match rs:
    case Nil{}:
      []
    case Con{Gll.Ret{+key, +edge}, rest}:
      List.append(&2, Core.Bsr, popAsks(pops, npred, grammar, input, key, edge, s), retAsks(rest, npred, grammar, input, pops, s))

# Every step the GLL rules ask of the state and it lacks.
def lacking(+npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> +List<Core.Bsr>:
  List.append(&2, Core.Bsr, descAsks(Check.seenOf(s), grammar, input, s), retAsks(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s))

# ======== COMPLETING THE HIDDEN STEPS ========

def isHidden(o: E.Origin) -> Bool:
  match o:
    case E.Hidden{}:
      True{}
    case _:
      False{}

def keepIf(b: Bool, +x: Core.Bsr, xs: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match b:
    case True{}:
      x <> xs
    case False{}:
      xs

def isNone(m: Maybe<&2, Spec.Bsr>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{y}:
      False{}

# The steps Swift does not record: of the shapes and E, and a round's steps but its link.
def hiddenOnly(bs: +List<Core.Bsr>, +origins: +List<E.Origin>) -> +List<Core.Bsr>:
  match bs:
    case Nil{}:
      []
    case Con{+b, rest}:
      keepIf(isNone(E.toSwift(origins, b)), b, hiddenOnly(rest, origins))

def isNil(xs: +List<Core.Bsr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      False{}

def keepNew(seen: Bool, +x: Core.Bsr, xs: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match seen:
    case True{}:
      xs
    case False{}:
      x <> xs

# Each step once.
def distinctB(xs: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      keepNew(Core.member(x, rest), x, distinctB(rest))

def chooseSteps(done: Bool, +a: +List<Core.Bsr>, b: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match done:
    case True{}:
      a
    case False{}:
      b

# Add what the rules ask of hidden productions until they ask nothing more (or the fuel ends).
def complete(fuel: Nat, +vfuel: Nat, +npred: N.NPred, +grammar: +List<Core.Production>, +origins: +List<E.Origin>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>) -> +List<Core.Bsr>:
  match fuel:
    case 0n:
      steps
    case 1n+f:
      +more = {distinctB(hiddenOnly(lacking(npred, grammar, input, N.viewBy(vfuel, npred, grammar, start, input, steps)), origins)) : +List<Core.Bsr>}
      chooseSteps(isNil(more), steps, complete(f, vfuel, npred, grammar, origins, start, input, List.append(&2, Core.Bsr, more, steps)))

# ======== THE REPORT ========

# Closed{n}: Swift's n steps pass the check; nothing of a parse tree is missing.
# Open{missing, hidden}: the steps the rules ask for that Swift lacks, in Swift's slots, and
# those of hidden productions the completion could not add. Unchecked: the tables did not close,
# or the export refused the grammar.
type StepReport is Data:
  Closed{count: Nat}
  Open{missing: +List<Spec.Bsr>, hidden: +List<Core.Bsr>}
  Unchecked{}

def openOf(+origins: +List<E.Origin>, +lack: +List<Core.Bsr>) -> StepReport:
  Open{E.stepsToSwift(origins, distinctB(lack)), hiddenOnly(distinctB(lack), origins)}

def verdict(m: Maybe<&2, +List<Core.Bsr>>, +count: Nat, +origins: +List<E.Origin>, +lack: +List<Core.Bsr>) -> StepReport:
  match m:
    case Some{s}:
      Closed{count}
    case None{}:
      openOf(origins, lack)

def checkTr(ok: Bool, +tr: E.Translation, +start: Nat, +input: +List<Nat>, +swift: +List<Spec.Bsr>) -> StepReport:
  match ok:
    case False{}:
      Unchecked{}
    case True{}:
      +g = {E.coreOf(tr) : +List<Core.Production>}
      +origins = {E.originsIn(tr) : +List<E.Origin>}
      +F = {1n+Nat.mul(1n+List.length(&2, Nat, input), 1n+List.length(&2, Core.Production, g)) : Nat}
      +nulls = {Sets.growNulls(F, g, []) : +List<Nat>}
      +firsts = {T.growFirsts(F, g, nulls, []) : +List<T.FirstFact>}
      +follows = {T.growFollows(F, g, firsts, nulls, [T.FollowFact{start, None{}}]) : +List<T.FollowFact>}
      +ones = {T2.growOnes(F, g, nulls, []) : +List<T.FirstFact>}
      +pairs = {T2.growPairs(F, g, ones, firsts, nulls, []) : +List<T2.PairFact>}
      +follow2 = {T2.growFollow2(F, g, pairs, ones, firsts, follows, nulls, [T2.PairFact{start, T2.TokPair{None{}, None{}}}]) : +List<T2.PairFact>}
      +np = {N.byNeed2Of(g, pairs, ones, firsts, follows, follow2, nulls) : N.NPred}
      +steps = {complete(F, F, np, g, origins, start, input, fromSwift(origins, swift)) : +List<Core.Bsr>}
      +view = {N.viewBy(F, np, g, start, input, steps) : Gll.GState}
      verdict(N.checkByTables2(F, g, start, input, steps), List.length(&2, Spec.Bsr, swift), origins, lacking(np, g, input, view))

def okOf(t: E.Translation) -> Bool:
  match t:
    case E.Translation{g, o, +ok}:
      ok

# CHECK SWIFT APUS'S STEPS for a grammar as written and an input.
def stepsReport(+grammar: +List<Spec.Production>, +start: Nat, +input: +List<Nat>, +swift: +List<Spec.Bsr>) -> StepReport:
  +tr = {E.towardsSwift(grammar) : E.Translation}
  checkTr(okOf(tr), tr, start, input, swift)
