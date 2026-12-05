import Base
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./LAZY.bend as Lz
import ./RUN.bend as Run

# THE LAZY PARSER'S RUN, LOGGED (LazyCNP.md, section 8, item 4, stage 1). Not part of the gates
# and not trusted: a copy of LAZY.bend's engine that also records, as ghost data the engine never
# reads, every item it looks at with the open calls above it (V) and every stamp with the open
# calls of the run that earned it (S). The checks below are what the completeness walk (stage 2)
# assumes of a finished run; stage 3 proves that lazy CNP always establishes them.
#   P1 every visited item's rule was done: a token's step and next item, an end's empty step and
#      pop (no open call) or its caller's step and next item (open call), a call made by GLL
#      (cluster and return edge), in place (the one production's first item, under the call) or
#      as stamped (the caller's step and next item)
#   P2 every descriptor was visited with no open call
#   P3 every return edge has resumed at every pop of its cluster (CHECK.bend, allReturns)
#   P4 every cluster has its seeds, or was made at a split from a run in place that never ended
#   P5 inside a stamped run, every item is at the stamp's position
#   P6 a call made by GLL had every open call of its path registered
#   P7 inside a stamped run, every call went in place or as stamped, none by GLL
#   P8 a stamp's run was a call in place of the one production, whose first item was visited
# On the 338 grammars exported by the Swift suite all eight hold (139 with stamps, 45 with
# clusters made at a split); an engine that registers only the innermost open call fails P6 on
# 10 of them, one whose stamp hit skips the caller's step fails P1 on 4.

# An open call in the log: the engine's open call with a ghost id, fresh for every call made in
# place, so that a call's stack names one run in place (the engine never reads it).
type OpenI is Data:
  OpenI{x: Nat, start: Nat, edge: Gll.Edge, id: Nat}

def erase(os: +List<OpenI>) -> +List<Lz.Open>:
  match os:
    case Nil{}:
      []
    case Con{OpenI{+x, +start, +e, id}, rest}:
      Lz.Open{x, start, e} <> erase(rest)

type Ev is Data:
  V{q: Nat, d: Nat, k: Nat, i: Nat, opens: +List<OpenI>}
  S{x: Nat, at: Nat, opens: +List<OpenI>}

type LazyL is Data:
  L{frontier: Nat, stamps: +List<Lz.Stamp>, state: Gll.GState, log: +List<Ev>, nid: Nat}
  CutL{state: Gll.GState, log: +List<Ev>}

def stampEv(b: Bool, +x: Nat, +at: Nat, +os: +List<OpenI>, lg: +List<Ev>) -> +List<Ev>:
  match b:
    case True{}:
      S{x, at, os} <> lg
    case False{}:
      lg

def inlineL(fuel: Nat, next: Lz.Next, opens: +List<OpenI>, +pf: Nat, +fr: Nat, +ss: +List<Lz.Stamp>, +lg: +List<Ev>, +nid: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> LazyL:
  match fuel next opens:
    case 0n _ _:
      CutL{s, lg}
    case 1n+f Lz.Item{Some{Core.Terminal{+t}}} +os:
      inlineL(f, Lz.Token{Core.tokIs(Core.tokAt(input, i), t)}, os, pf, fr, ss, V{q, d, k, i, os} <> lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+f Lz.Item{Some{Core.Nonterminal{+x, need}}} +os:
      inlineL(f, Lz.Call{x, Lz.only(pf, pred, grammar, input, x, i, erase(os), s), Lz.stamped(x, i, ss)}, os, pf, fr, ss, V{q, d, k, i, os} <> lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+f Lz.Item{None{}} Nil{}:
      L{fr, ss, Gll.leave(grammar, Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Gll.emptyIf(d, q, k, i, s)), V{q, d, k, i, []} <> lg, nid}
    case 1n+f Lz.Item{None{}} Con{OpenI{+x, +start, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      +ok = {Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i) : Bool}
      +os = {OpenI{x, start, Gll.Edge{cq, cd, ck}, oid} <> rest : +List<OpenI>}
      inlineL(f, Lz.Return{ok, start}, rest, pf, fr, Lz.stampIf(Bool.and(ok, Nat.is_eq(start, i)), x, start, ss),
        stampEv(Bool.and(ok, Nat.is_eq(start, i)), x, start, os, V{q, d, k, i, os} <> lg), nid, pred, grammar, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s))
    case 1n+f Lz.Token{True{}} _:
      inlineL(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pf, fr, ss, lg, nid, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s))
    case 1n+f Lz.Token{False{}} _:
      L{fr, ss, s, lg, nid}
    case 1n+f Lz.Call{+x, Some{+p}, True{}} _:
      inlineL(f, Lz.Return{Gll.needHolds(Gll.needAt(grammar, q, d), i, i), i}, opens, pf, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+f Lz.Call{+x, Some{+p}, False{}} _:
      inlineL(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, p), 0n)}, OpenI{x, i, Gll.Edge{q, d, k}, nid} <> opens, pf, Nat.max(fr, 1n+i), ss, lg, 1n+nid, pred, grammar, input, p, 0n, i, i, s)
    case 1n+f Lz.Call{+x, None{}, hit} _:
      L{fr, ss, Gll.call(pred, grammar, input, x, i, Gll.Edge{q, d, k}, Lz.openUp(erase(opens), s)), lg, nid}
    case 1n+f Lz.Return{True{}, +kc} _:
      inlineL(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, opens, pf, fr, ss, lg, nid, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s))
    case 1n+f Lz.Return{False{}, kc} _:
      L{fr, ss, s, lg, nid}

type RunL is Data:
  Fin{state: Gll.GState, log: +List<Ev>}
  Bust{state: Gll.GState}

def runL(fuel: Nat, +depth: Nat, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, r: LazyL) -> RunL:
  match fuel r:
    case 0n L{fr, ss, s, lg, nid}:
      Bust{s}
    case _ CutL{s, lg}:
      Bust{s}
    case 1n+f L{fr, ss, Gll.GState{seen, Nil{}, cs, rs, ps, ys}, +lg, nid}:
      Fin{Gll.GState{seen, [], cs, rs, ps, ys}, lg}
    case 1n+f L{+fr, ss, Gll.GState{seen, Con{Gll.Desc{+q, +d, +k, +i}, rest}, cs, rs, ps, ys}, +lg, +nid}:
      runL(f, depth, pred, grammar, input, inlineL(depth, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], fr, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, Gll.GState{seen, rest, cs, rs, ps, ys}))

# ======== THE CHECKS ========

def implies(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def opensEq(a: +List<OpenI>, b: +List<OpenI>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{OpenI{x1, s1, e1, i1}, r1} Con{OpenI{x2, s2, e2, i2}, r2}:
      Bool.and(Nat.is_eq(x1, x2), Bool.and(Nat.is_eq(s1, s2), Bool.and(Check.edgeEq(e1, e2), Bool.and(Nat.is_eq(i1, i2), opensEq(r1, r2)))))
    case _ _:
      False{}

def vIn(+q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, lg: +List<Ev>) -> Bool:
  match lg:
    case Nil{}:
      False{}
    case Con{V{q2, d2, k2, i2, os2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), opensEq(os, os2))))), vIn(q, d, k, i, os, rest))
    case Con{S{x, at, os2}, rest}:
      vIn(q, d, k, i, os, rest)

def sIn(+x: Nat, +at: Nat, lg: +List<Ev>) -> Bool:
  match lg:
    case Nil{}:
      False{}
    case Con{S{x2, at2, os2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(at, at2)), sIn(x, at, rest))
    case Con{V{q2, d2, k2, i2, os2}, rest}:
      sIn(x, at, rest)

# A stack whose top is a call of x at i from (q, d, k), with any id, over os.
def topIs(os2: +List<OpenI>, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<OpenI>) -> Bool:
  match os2:
    case Con{OpenI{x2, s2, e2, id2}, r2}:
      Bool.and(Nat.is_eq(x, x2), Bool.and(Nat.is_eq(i, s2), Bool.and(Check.edgeEq(Gll.Edge{q, d, k}, e2), opensEq(os, r2))))
    case Nil{}:
      False{}

# The call's production's first item, visited under the call (any id) on top of os.
def topIn(+p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<OpenI>, lg: +List<Ev>) -> Bool:
  match lg:
    case Nil{}:
      False{}
    case Con{V{q2, d2, k2, i2, os2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), topIs(os2, x, i, q, d, k, os))))), topIn(p, x, i, q, d, k, os, rest))
    case Con{S{a, b, c}, rest}:
      topIn(p, x, i, q, d, k, os, rest)

def fastRule(m: Maybe<&2, Nat>, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<OpenI>, +lg: +List<Ev>) -> Bool:
  match m:
    case Some{+p}:
      topIn(p, x, i, q, d, k, os, lg)
    case None{}:
      False{}

def endRule(os: +List<OpenI>, +grammar: +List<Core.Production>, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match os:
    case Nil{}:
      Gll.popIn(Gll.CKey{Gll.lhsOf(grammar, q), k}, i, Check.popsOf(s))
    case Con{OpenI{x, +start, Gll.Edge{+cq, +cd, +ck}, oid}, +rest}:
      implies(Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, start, i}, s), vIn(cq, 1n+cd, ck, i, rest, lg)))

def fastOk(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, +lg: +List<Ev>) -> Bool:
  fastRule(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i)), x, i, q, d, k, os, lg)

def stpOk(+grammar: +List<Core.Production>, +x: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  Bool.and(sIn(x, i, lg), implies(Gll.needHolds(Gll.needAt(grammar, q, d), i, i), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), vIn(q, 1n+d, k, i, os, lg))))

def realOk(+x: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> Bool:
  Bool.and(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, i}, Gll.Edge{q, d, k}, Check.returnsOf(s)))

def itemRule(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match item:
    case Some{Core.Terminal{+t}}:
      implies(Core.tokIs(Core.tokAt(input, i), t), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), vIn(q, 1n+d, k, 1n+i, os, lg)))
    case Some{Core.Nonterminal{+x, need}}:
      Bool.or(realOk(x, q, d, k, i, s), Bool.or(fastOk(pred, grammar, input, x, q, d, k, i, os, lg), stpOk(grammar, x, q, d, k, i, os, s, lg)))
    case None{}:
      Bool.and(Check.emptyOk(d, q, k, i, s), endRule(os, grammar, q, k, i, s, lg))

# P1: every visit's rule was done.
def itemsOk(evs: +List<Ev>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{V{+q, +d, +k, +i, +os}, rest}:
      Bool.and(itemRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg), itemsOk(rest, pred, grammar, input, s, lg))
    case Con{S{x, at, os}, rest}:
      itemsOk(rest, pred, grammar, input, s, lg)

# P6: a call that went by GLL had every open call of its path registered.
def opensReg(os: +List<OpenI>, +s: Gll.GState) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{OpenI{+x, +start, +e, oid}, rest}:
      Bool.and(Check.retIn(Gll.CKey{x, start}, e, Check.returnsOf(s)), opensReg(rest, s))

def splitRule(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match item:
    case Some{Core.Nonterminal{+x, need}}:
      implies(Bool.and(Bool.not(fastOk(pred, grammar, input, x, q, d, k, i, os, lg)), Bool.not(stpOk(grammar, x, q, d, k, i, os, s, lg))), opensReg(os, s))
    case _:
      True{}

def splitsOk(evs: +List<Ev>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{V{+q, +d, +k, +i, +os}, rest}:
      Bool.and(splitRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg), splitsOk(rest, pred, grammar, input, s, lg))
    case Con{S{x, at, os}, rest}:
      splitsOk(rest, pred, grammar, input, s, lg)

# P2: every descriptor was visited with no open call.
def descsOk(ds: +List<Gll.Desc>, +lg: +List<Ev>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Gll.Desc{+q, +d, +k, +i}, rest}:
      Bool.and(vIn(q, d, k, i, [], lg), descsOk(rest, lg))

# P4: a cluster has its seeds, or it was made at a split from a fast run that never ended there.
def isNoneSym(m: Maybe<&2, Core.Sym>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{y}:
      False{}

# A visit of production p's end (nothing after the dot), in a node that started at i, under os.
def endsUnder(+p: Nat, +grammar: +List<Core.Production>, +i: Nat, +os: +List<OpenI>, lg: +List<Ev>) -> Bool:
  match lg:
    case Nil{}:
      False{}
    case Con{V{q2, d2, k2, i2, os2}, rest}:
      Bool.or(Bool.and(Nat.is_eq(p, q2), Bool.and(isNoneSym(Gll.nthSym(Core.rhsOf(grammar, p), d2)), Bool.and(Nat.is_eq(i, k2), opensEq(os, os2)))), endsUnder(p, grammar, i, os, rest))
    case Con{S{x, at, os2}, rest}:
      endsUnder(p, grammar, i, os, rest)

def splitStart(+os: +List<OpenI>, +x: Nat, +i: Nat, +p: Nat, +grammar: +List<Core.Production>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match os:
    case Con{OpenI{+x2, +i2, +e, oid}, rest}:
      Bool.and(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, i2)), Bool.and(Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(s)),
        Bool.not(endsUnder(p, grammar, i, os, lg))))
    case _:
      False{}

def splitFrom(evs: +List<Ev>, +x: Nat, +i: Nat, +p: Nat, +grammar: +List<Core.Production>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      False{}
    case Con{V{+q2, +d2, +k2, +i2, +os2}, rest}:
      Bool.or(Bool.and(Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))), Bool.and(vIn(p, 0n, i, i, os2, lg), splitStart(os2, x, i, p, grammar, s, lg))),
        splitFrom(rest, x, i, p, grammar, s, lg))
    case Con{S{a, b, c}, rest}:
      splitFrom(rest, x, i, p, grammar, s, lg)

def splitOk(m: Maybe<&2, Nat>, +x: Nat, +i: Nat, +grammar: +List<Core.Production>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match m:
    case Some{+p}:
      splitFrom(lg, x, i, p, grammar, s, lg)
    case None{}:
      False{}

def clustersOk(cs: +List<Gll.CKey>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Gll.CKey{+x, +i}, rest}:
      +seeds = {Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      Bool.and(Bool.or(Check.allSeen(seeds, s), splitOk(Lz.onlyOne(seeds), x, i, grammar, s, lg)), clustersOk(rest, pred, grammar, input, s, lg))

# P5: inside a stamped run, every visit is at the stamp's position.
def isTail(+a: +List<OpenI>, b: +List<OpenI>) -> Bool:
  match b:
    case Nil{}:
      opensEq(a, [])
    case Con{+o, +rest}:
      Bool.or(opensEq(a, o <> rest), isTail(a, rest))

def allAt(evs: +List<Ev>, +at: Nat, +os: +List<OpenI>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{V{q2, d2, k2, +i2, +os2}, rest}:
      Bool.and(implies(isTail(os, os2), Nat.is_eq(i2, at)), allAt(rest, at, os))
    case Con{S{a, b, c}, rest}:
      allAt(rest, at, os)

def stampsOk(evs: +List<Ev>, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{S{x, +at, +os}, rest}:
      Bool.and(allAt(lg, at, os), stampsOk(rest, lg))
    case Con{V{a, b, c, e, f}, rest}:
      stampsOk(rest, lg)

# P7: inside a stamped run, every call went in place or as stamped (none by GLL).
def pinRule(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<OpenI>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match item:
    case Some{Core.Nonterminal{+x, need}}:
      Bool.or(fastOk(pred, grammar, input, x, q, d, k, i, os, lg), stpOk(grammar, x, q, d, k, i, os, s, lg))
    case _:
      True{}

def pinAll(evs: +List<Ev>, +pin: +List<OpenI>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{V{+q, +d, +k, +i, +os}, rest}:
      Bool.and(implies(isTail(pin, os), pinRule(Gll.nthSym(Core.rhsOf(grammar, q), d), pred, grammar, input, q, d, k, i, os, s, lg)), pinAll(rest, pin, pred, grammar, input, s, lg))
    case Con{S{a, b, c}, rest}:
      pinAll(rest, pin, pred, grammar, input, s, lg)

# P8: a stamp's run was a call in place of the one production, whose first item was visited.
def stampStart(m: Maybe<&2, Nat>, +x: Nat, +at: Nat, os: +List<OpenI>, +lg: +List<Ev>) -> Bool:
  match m os:
    case Some{+p} Con{OpenI{+x2, +at2, +e, +oid}, +rest}:
      Bool.and(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(at, at2)), vIn(p, 0n, at, at, OpenI{x2, at2, e, oid} <> rest, lg))
    case _ _:
      False{}

def stamps78(evs: +List<Ev>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{S{+x, +at, +os}, rest}:
      Bool.and(Bool.and(pinAll(lg, os, pred, grammar, input, s, lg), stampStart(Lz.onlyOne(Gll.productionsOf(grammar, pred, Core.tokAt(input, at), x, 0n, at)), x, at, os, lg)),
        stamps78(rest, pred, grammar, input, s, lg))
    case Con{V{a, b, c, e, f}, rest}:
      stamps78(rest, pred, grammar, input, s, lg)

# All eight checks, as one.
def checks(+pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Bool:
  Bool.and(itemsOk(lg, pred, grammar, input, s, lg), Bool.and(descsOk(Check.seenOf(s), lg), Bool.and(Check.allReturns(Check.returnsOf(s), grammar, Check.popsOf(s), s),
    Bool.and(clustersOk(Check.clustersOf(s), pred, grammar, input, s, lg), Bool.and(stampsOk(lg, lg), Bool.and(splitsOk(lg, pred, grammar, input, s, lg), stamps78(lg, pred, grammar, input, s, lg)))))))

def report(r: RunL, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>) -> +List<Bool>:
  match r:
    case Bust{s}:
      []
    case Fin{+s, +lg}:
      [itemsOk(lg, pred, grammar, input, s, lg), descsOk(Check.seenOf(s), lg), Check.allReturns(Check.returnsOf(s), grammar, Check.popsOf(s), s),
       clustersOk(Check.clustersOf(s), pred, grammar, input, s, lg), stampsOk(lg, lg), splitsOk(lg, pred, grammar, input, s, lg), stamps78(lg, pred, grammar, input, s, lg)]

def predictor(+g: +List<Core.Production>, +start: Nat, +f: Nat) -> Gll.Pred:
  +nulls = Sets.growNulls(f, g, [])
  +firsts = T.growFirsts(f, g, nulls, [])
  Gll.Allowed{Pr.predictSets(g, firsts, T.growFollows(f, g, firsts, nulls, [T.FollowFact{start, None{}}]), nulls)}

def stage1(+fuel: Nat, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> +List<Bool>:
  +pred = {predictor(g, start, fuel) : Gll.Pred}
  report(runL(fuel, fuel, pred, g, input, L{0n, [], Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}), [], 0n}), pred, g, input)

def countS(evs: +List<Ev>) -> Nat:
  match evs:
    case Nil{}:
      0n
    case Con{S{a, b, c}, rest}:
      1n+countS(rest)
    case Con{V{a, b, c, e, f}, rest}:
      countS(rest)

def onlySplit(cs: +List<Gll.CKey>, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +lg: +List<Ev>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{Gll.CKey{+x, +i}, rest}:
      +seeds = {Gll.productionsOf(grammar, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      Nat.add(Run.notPick(Check.allSeen(seeds, s)), onlySplit(rest, pred, grammar, input, s, lg))

def statsOf(r: RunL, +pred: Gll.Pred, +grammar: +List<Core.Production>, +input: +List<Nat>) -> +List<Nat>:
  match r:
    case Bust{s}:
      []
    case Fin{+s, +lg}:
      [countS(lg), onlySplit(Check.clustersOf(s), pred, grammar, input, s, lg)]

def stats(+fuel: Nat, +g: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> +List<Nat>:
  +pred = {predictor(g, start, fuel) : Gll.Pred}
  statsOf(runL(fuel, fuel, pred, g, input, L{0n, [], Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []}), [], 0n}), pred, g, input)
