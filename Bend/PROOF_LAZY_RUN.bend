import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./LAZY.bend as Lz
import ./LAZY_LOG.bend as Lg
import ./RUN.bend as Run
import ./PROOF_RUN.bend as R
import ./PROOF_GLL.bend as G
import ./PROOF_LAZY_WALK.bend as PW

# THE LOGGED RUN IS THE LAZY RUN, AND ITS LOG PASSES THE CHECKS (LazyCNP.md, section 8, item 4,
# stage 3). First the simulation: with its ghost ids erased and its log dropped, LAZY_LOG.bend's
# run is LAZY.bend's, step for step.

# ======== THE SIMULATION ========

def projL(r: Lg.LazyL) -> Lz.Lazy:
  match r:
    case Lg.L{+fr, +ss, +s, lg, nid}:
      Lz.Lazy{fr, ss, s}
    case Lg.CutL{+s, lg}:
      Lz.Cut{s}

def projR(r: Lg.RunL) -> Gll.GRun:
  match r:
    case Lg.Fin{+s, lg}:
      Gll.GDone{s}
    case Lg.Bust{+s}:
      Gll.OutOfFuel{s}

law inline_sim:
  for fuel: Nat
  for next: Lz.Next
  for opens: +List<Lg.OpenI>
  for +pf: Nat
  for +fr: Nat
  for +ss: +List<Lz.Stamp>
  for +lg: +List<Lg.Ev>
  for +nid: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  {projL(Lg.inlineL(fuel, next, opens, pf, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s)) == Lz.inline(fuel, next, Lg.erase(opens), pf, fr, ss, pred, grammar, input, q, d, k, i, s) : Lz.Lazy}

def inline_sim(fuel, next, opens, pf, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s):
  match fuel next opens:
    case 0n +nx +os:
      {==}
    case 1n+(+f) Lz.Item{Some{Core.Terminal{+t}}} +os:
      inline_sim(f, Lz.Token{Core.tokIs(Core.tokAt(input, i), t)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+(+f) Lz.Item{Some{Core.Nonterminal{+x, +need}}} +os:
      inline_sim(f, Lz.Call{x, Lz.only(pf, pred, grammar, input, x, i, Lg.erase(os), s), Lz.stamped(x, i, ss)}, os, pf, fr, ss, Lg.V{q, d, k, i, os} <> lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+(+f) Lz.Item{None{}} Nil{}:
      {==}
    case 1n+(+f) Lz.Item{None{}} Con{Lg.OpenI{+x, +start, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      +ok = {Gll.needHolds(Gll.needAt(grammar, cq, cd), start, i) : Bool}
      +os = {Lg.OpenI{x, start, Gll.Edge{cq, cd, ck}, oid} <> rest : +List<Lg.OpenI>}
      inline_sim(f, Lz.Return{ok, start}, rest, pf, fr, Lz.stampIf(Bool.and(ok, Nat.is_eq(start, i)), x, start, ss),
        Lg.stampEv(Bool.and(ok, Nat.is_eq(start, i)), x, start, os, Lg.V{q, d, k, i, os} <> lg), nid, pred, grammar, input, cq, cd, ck, i, Gll.emptyIf(d, q, k, i, s))
    case 1n+(+f) Lz.Token{True{}} +os:
      inline_sim(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, os, pf, fr, ss, lg, nid, pred, grammar, input, q, 1n+d, k, 1n+i, Gll.withStep(Core.Bsr{q, 1n+d, k, i, 1n+i}, s))
    case 1n+(+f) Lz.Token{False{}} +os:
      {==}
    case 1n+(+f) Lz.Call{+x, Some{+p}, True{}} +os:
      inline_sim(f, Lz.Return{Gll.needHolds(Gll.needAt(grammar, q, d), i, i), i}, os, pf, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s)
    case 1n+(+f) Lz.Call{+x, Some{+p}, False{}} +os:
      inline_sim(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, p), 0n)}, Lg.OpenI{x, i, Gll.Edge{q, d, k}, nid} <> os, pf, Nat.max(fr, 1n+i), ss, lg, 1n+nid, pred, grammar, input, p, 0n, i, i, s)
    case 1n+(+f) Lz.Call{+x, None{}, +hit} +os:
      {==}
    case 1n+(+f) Lz.Return{True{}, +kc} +os:
      inline_sim(f, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), 1n+d)}, os, pf, fr, ss, lg, nid, pred, grammar, input, q, 1n+d, k, i, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, i}, s))
    case 1n+(+f) Lz.Return{False{}, +kc} +os:
      {==}

law run_sim:
  for fuel: Nat
  for +depth: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for r: Lg.LazyL
  {projR(Lg.runL(fuel, depth, pred, grammar, input, r)) == Lz.run(fuel, depth, pred, grammar, input, projL(r)) : Gll.GRun}

def run_sim(fuel, depth, pred, grammar, input, r):
  match fuel r:
    case 0n Lg.L{+fr, +ss, +s, +lg, +nid}:
      {==}
    case +f0 Lg.CutL{+s, +lg}:
      {==}
    case 1n+(+f) Lg.L{+fr, +ss, Gll.GState{+seen, Nil{}, +cs, +rs, +ps, +ys}, +lg, +nid}:
      {==}
    case 1n+(+f) Lg.L{+fr, +ss, Gll.GState{+seen, Con{Gll.Desc{+q, +d, +k, +i}, +rest}, +cs, +rs, +ps, +ys}, +lg, +nid}:
      +s0 = {Gll.GState{seen, rest, cs, rs, ps, ys} : Gll.GState}
      +r1 = {Lg.inlineL(depth, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], fr, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s0) : Lg.LazyL}
      %inline_sim(depth, Lz.Item{Gll.nthSym(Core.rhsOf(grammar, q), d)}, [], fr, fr, ss, lg, nid, pred, grammar, input, q, d, k, i, s0) : {projR(Lg.runL(f, depth, pred, grammar, input, r1)) == Lz.run(f, depth, pred, grammar, input, _) : Gll.GRun}
      run_sim(f, depth, pred, grammar, input, r1)

# ======== THE LOG AND THE STATE ONLY GROW ========
#
# A visit's rule asks for steps, edges, pops and clusters (the state) and for visits and stamps
# (the log); both only grow, so once a rule holds it holds to the end. Below: one event more in
# the log, or a grown state, keeps every rule.

# ---- One event more ----

def vIn_cons(e: Lg.Ev, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>,
  +h: {Lg.vIn(q, d, k, i, os, lg) == True{} : Bool}) -> {Lg.vIn(q, d, k, i, os, e <> lg) == True{} : Bool}:
  match e:
    case Lg.V{+q2, +d2, +k2, +i2, +os2}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(q, q2), Bool.and(Nat.is_eq(d, d2), Bool.and(Nat.is_eq(k, k2), Bool.and(Nat.is_eq(i, i2), Lg.opensEq(os, os2))))), Lg.vIn(q, d, k, i, os, lg), h)
    case Lg.S{+x, +at, +os2}:
      h

def sIn_cons(e: Lg.Ev, +x: Nat, +at: Nat, +lg: +List<Lg.Ev>,
  +h: {Lg.sIn(x, at, lg) == True{} : Bool}) -> {Lg.sIn(x, at, e <> lg) == True{} : Bool}:
  match e:
    case Lg.S{+x2, +at2, +os2}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(at, at2)), Lg.sIn(x, at, lg), h)
    case Lg.V{+q2, +d2, +k2, +i2, +os2}:
      h

def topIn_cons(e: Lg.Ev, +p: Nat, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>,
  +h: {Lg.topIn(p, x, i, q, d, k, os, lg) == True{} : Bool}) -> {Lg.topIn(p, x, i, q, d, k, os, e <> lg) == True{} : Bool}:
  match e:
    case Lg.V{+q2, +d2, +k2, +i2, +os2}:
      Lemma.or_true_right_intro(Bool.and(Nat.is_eq(p, q2), Bool.and(Nat.is_eq(0n, d2), Bool.and(Nat.is_eq(i, k2), Bool.and(Nat.is_eq(i, i2), Lg.topIs(os2, x, i, q, d, k, os))))), Lg.topIn(p, x, i, q, d, k, os, lg), h)
    case Lg.S{+x2, +at2, +os2}:
      h

# ---- Boolean monotonicity ----

def and_mono(+a: Bool, +b: Bool, +a2: Bool, +b2: Bool, +h: {Bool.and(a, b) == True{} : Bool},
  fa: {a == True{} : Bool} -> {a2 == True{} : Bool}, fb: {b == True{} : Bool} -> {b2 == True{} : Bool}) -> {Bool.and(a2, b2) == True{} : Bool}:
  Lemma.and_true_intro(a2, b2, fa(Lemma.and_true_left(a, b, h)), fb(Lemma.and_true_right_side(a, b, h)))

def or_mono2(+a: Bool, +b: Bool, +a2: Bool, +b2: Bool, cases: Either<{a == True{} : Bool}, {b == True{} : Bool}>,
  fa: {a == True{} : Bool} -> {a2 == True{} : Bool}, fb: {b == True{} : Bool} -> {b2 == True{} : Bool}) -> {Bool.or(a2, b2) == True{} : Bool}:
  match cases:
    case Inl{+x}:
      Lemma.or_true_left_intro(a2, b2, fa(x))
    case Inr{+y}:
      Lemma.or_true_right_intro(a2, b2, fb(y))

def or_mono(+a: Bool, +b: Bool, +a2: Bool, +b2: Bool, +h: {Bool.or(a, b) == True{} : Bool},
  fa: {a == True{} : Bool} -> {a2 == True{} : Bool}, fb: {b == True{} : Bool} -> {b2 == True{} : Bool}) -> {Bool.or(a2, b2) == True{} : Bool}:
  or_mono2(a, b, a2, b2, Lemma.or_true_cases(a, b, h), fa, fb)

def implies_mono(a: Bool, +b: Bool, +b2: Bool, +h: {Lg.implies(a, b) == True{} : Bool}, fb: {b == True{} : Bool} -> {b2 == True{} : Bool}) -> {Lg.implies(a, b2) == True{} : Bool}:
  match a:
    case True{}:
      fb(h)
    case False{}:
      {==}

# ---- A visit's rule, with one event more ----

def fast_pre(m: Maybe<&2, Nat>, +e: Lg.Ev, +x: Nat, +i: Nat, +q: Nat, +d: Nat, +k: Nat, +os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>,
  +h: {Lg.fastRule(m, x, i, q, d, k, os, lg) == True{} : Bool}) -> {Lg.fastRule(m, x, i, q, d, k, os, e <> lg) == True{} : Bool}:
  match m:
    case Some{+p}:
      topIn_cons(e, p, x, i, q, d, k, os, lg, h)
    case None{}:
      h

def end_pre(os: +List<Lg.OpenI>, +e: Lg.Ev, +g: +List<Core.Production>, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +h: {Lg.endRule(os, g, q, k, i, s, lg) == True{} : Bool}) -> {Lg.endRule(os, g, q, k, i, s, e <> lg) == True{} : Bool}:
  match os:
    case Nil{}:
      h
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      implies_mono(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, lg)),
        Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, e <> lg)), h,
        b => and_mono(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, lg), Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, e <> lg), b,
          a => a, v => vIn_cons(e, cq, 1n+cd, ck, i, rest, lg, v)))

def stp_pre(+e: Lg.Ev, +g: +List<Core.Production>, +x: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +h: {Lg.stpOk(g, x, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.stpOk(g, x, q, d, k, i, os, s, e <> lg) == True{} : Bool}:
  +sv = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg)) : Bool}
  +sv2 = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, e <> lg)) : Bool}
  and_mono(Lg.sIn(x, i, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv), Lg.sIn(x, i, e <> lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv2), h,
    a => sIn_cons(e, x, i, lg, a),
    b => implies_mono(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv, sv2, b,
      c => and_mono(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg), Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, e <> lg), c,
        a2 => a2, v => vIn_cons(e, q, 1n+d, k, i, os, lg, v))))

law rule_pre:
  for item: Maybe<&2, Core.Sym>
  for +e: Lg.Ev
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h: {Lg.itemRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}
  {Lg.itemRule(item, pred, g, input, q, d, k, i, os, s, e <> lg) == True{} : Bool}

def rule_pre(item, e, pred, g, input, q, d, k, i, os, s, lg, h):
  match item:
    case Some{Core.Terminal{+t}}:
      +sv = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, lg)) : Bool}
      implies_mono(Core.tokIs(Core.tokAt(input, i), t), sv, Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, e <> lg)), h,
        b => and_mono(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, lg), Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, e <> lg), b,
          a => a, v => vIn_cons(e, q, 1n+d, k, 1n+i, os, lg, v)))
    case Some{Core.Nonterminal{+x, +need}}:
      +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg) : Bool}
      +so = {Lg.stpOk(g, x, q, d, k, i, os, s, lg) : Bool}
      or_mono(Lg.realOk(x, q, d, k, i, s), Bool.or(fo, so), Lg.realOk(x, q, d, k, i, s), Bool.or(Lg.fastOk(pred, g, input, x, q, d, k, i, os, e <> lg), Lg.stpOk(g, x, q, d, k, i, os, s, e <> lg)), h,
        a => a,
        b => or_mono(fo, so, Lg.fastOk(pred, g, input, x, q, d, k, i, os, e <> lg), Lg.stpOk(g, x, q, d, k, i, os, s, e <> lg), b,
          f => fast_pre(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)), e, x, i, q, d, k, os, lg, f),
          st => stp_pre(e, g, x, q, d, k, i, os, s, lg, st)))
    case None{}:
      and_mono(Check.emptyOk(d, q, k, i, s), Lg.endRule(os, g, q, k, i, s, lg), Check.emptyOk(d, q, k, i, s), Lg.endRule(os, g, q, k, i, s, e <> lg), h,
        a => a, b => end_pre(os, e, g, q, k, i, s, lg, b))

# ---- A visit's rule, in a grown state ----

def empty_grow(dot: Nat, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +t: Gll.GState, +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Check.emptyOk(dot, q, k, i, s) == True{} : Bool}) -> {Check.emptyOk(dot, q, k, i, t) == True{} : Bool}:
  match dot:
    case 0n:
      R.step_grow(s, t, Core.Bsr{q, 0n, k, i, i}, gr, h)
    case 1n+(+m):
      {==}

def endr_grow(os: +List<Lg.OpenI>, +g: +List<Core.Production>, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>, +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.endRule(os, g, q, k, i, s, lg) == True{} : Bool}) -> {Lg.endRule(os, g, q, k, i, t, lg) == True{} : Bool}:
  match os:
    case Nil{}:
      R.pop_grow(s, t, Gll.CKey{Gll.lhsOf(g, q), k}, i, gr, h)
    case Con{Lg.OpenI{+x, +st, Gll.Edge{+cq, +cd, +ck}, +oid}, +rest}:
      implies_mono(Gll.needHolds(Gll.needAt(g, cq, cd), st, i), Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, lg)),
        Bool.and(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, t), Lg.vIn(cq, 1n+cd, ck, i, rest, lg)), h,
        b => and_mono(Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, s), Lg.vIn(cq, 1n+cd, ck, i, rest, lg), Check.stepIn(Core.Bsr{cq, 1n+cd, ck, st, i}, t), Lg.vIn(cq, 1n+cd, ck, i, rest, lg), b,
          a => R.step_grow(s, t, Core.Bsr{cq, 1n+cd, ck, st, i}, gr, a), v => v))

law rule_grow:
  for item: Maybe<&2, Core.Sym>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +os: +List<Lg.OpenI>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.itemRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}
  {Lg.itemRule(item, pred, g, input, q, d, k, i, os, t, lg) == True{} : Bool}

def rule_grow(item, pred, g, input, q, d, k, i, os, s, t, lg, gr, h):
  match item:
    case Some{Core.Terminal{+tk}}:
      implies_mono(Core.tokIs(Core.tokAt(input, i), tk), Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, lg)),
        Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, t), Lg.vIn(q, 1n+d, k, 1n+i, os, lg)), h,
        b => and_mono(Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, s), Lg.vIn(q, 1n+d, k, 1n+i, os, lg), Check.stepIn(Core.Bsr{q, 1n+d, k, i, 1n+i}, t), Lg.vIn(q, 1n+d, k, 1n+i, os, lg), b,
          a => R.step_grow(s, t, Core.Bsr{q, 1n+d, k, i, 1n+i}, gr, a), v => v))
    case Some{Core.Nonterminal{+x, +need}}:
      +fo = {Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg) : Bool}
      +sv = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg)) : Bool}
      +sv2 = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, t), Lg.vIn(q, 1n+d, k, i, os, lg)) : Bool}
      +ro = {Bool.and(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, i}, Gll.Edge{q, d, k}, Check.returnsOf(s))) : Bool}
      or_mono(ro, Bool.or(fo, Lg.stpOk(g, x, q, d, k, i, os, s, lg)), Lg.realOk(x, q, d, k, i, t), Bool.or(fo, Lg.stpOk(g, x, q, d, k, i, os, t, lg)), h,
        a => and_mono(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, i}, Gll.Edge{q, d, k}, Check.returnsOf(s)),
          Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(t)), Check.retIn(Gll.CKey{x, i}, Gll.Edge{q, d, k}, Check.returnsOf(t)), a,
          c => R.key_grow(s, t, Gll.CKey{x, i}, gr, c), r => R.ret_grow(s, t, Gll.CKey{x, i}, Gll.Edge{q, d, k}, gr, r)),
        b => or_mono(fo, Lg.stpOk(g, x, q, d, k, i, os, s, lg), fo, Lg.stpOk(g, x, q, d, k, i, os, t, lg), b,
          f => f,
          st => and_mono(Lg.sIn(x, i, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv), Lg.sIn(x, i, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv2), st,
            a2 => a2,
            im => implies_mono(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv, sv2, im,
              c2 => and_mono(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg), Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, t), Lg.vIn(q, 1n+d, k, i, os, lg), c2,
                a3 => R.step_grow(s, t, Core.Bsr{q, 1n+d, k, i, i}, gr, a3), v => v)))))
    case None{}:
      and_mono(Check.emptyOk(d, q, k, i, s), Lg.endRule(os, g, q, k, i, s, lg), Check.emptyOk(d, q, k, i, t), Lg.endRule(os, g, q, k, i, t, lg), h,
        a => empty_grow(d, q, k, i, s, t, gr, a), b => endr_grow(os, g, q, k, i, s, t, lg, gr, b))

# ---- Every visit's rule (P1) ----

law items_pre:
  for evs: +List<Lg.Ev>
  for +e: Lg.Ev
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h: {Lg.itemsOk(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.itemsOk(evs, pred, g, input, s, e <> lg) == True{} : Bool}

def items_pre(evs, e, pred, g, input, s, lg, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      Lemma.and_true_intro(Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, e <> lg), Lg.itemsOk(rest, pred, g, input, s, e <> lg),
        rule_pre(Gll.nthSym(Core.rhsOf(g, q), d), e, pred, g, input, q, d, k, i, os, s, lg, Lemma.and_true_left(r, Lg.itemsOk(rest, pred, g, input, s, lg), h)),
        items_pre(rest, e, pred, g, input, s, lg, Lemma.and_true_right_side(r, Lg.itemsOk(rest, pred, g, input, s, lg), h)))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      items_pre(rest, e, pred, g, input, s, lg, h)

law items_grow:
  for evs: +List<Lg.Ev>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.itemsOk(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.itemsOk(evs, pred, g, input, t, lg) == True{} : Bool}

def items_grow(evs, pred, g, input, s, t, lg, gr, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      Lemma.and_true_intro(Lg.itemRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, t, lg), Lg.itemsOk(rest, pred, g, input, t, lg),
        rule_grow(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, t, lg, gr, Lemma.and_true_left(r, Lg.itemsOk(rest, pred, g, input, s, lg), h)),
        items_grow(rest, pred, g, input, s, t, lg, gr, Lemma.and_true_right_side(r, Lg.itemsOk(rest, pred, g, input, s, lg), h)))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      items_grow(rest, pred, g, input, s, t, lg, gr, h)

# ======== THE STAMPED RUNS STAY CLOSED ========
#
# P5, P7 and P8 speak of the visits inside a stamped run (under its stack). A new visit whose
# stack does not have a stamped run's stack as a tail leaves them as they were.

# No stamped run's stack is a tail of T.
def stampsClosed(evs: +List<Lg.Ev>, +t: +List<Lg.OpenI>) -> Bool:
  match evs:
    case Nil{}:
      True{}
    case Con{Lg.S{x, at, +os}, rest}:
      Bool.and(Bool.not(Lg.isTail(os, t)), stampsClosed(rest, t))
    case Con{Lg.V{q, d, k, i, os}, rest}:
      stampsClosed(rest, t)

def not_tail_implies(+a: Bool, +b: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {Lg.implies(a, b) == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Lg.implies(True{}, b) == True{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

# A new visit V{q, d, k, i, t} outside the stamped run os: everything under os is as it was.
law allat_pre:
  for evs: +List<Lg.Ev>
  for +at: Nat
  for +os: +List<Lg.OpenI>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +t: +List<Lg.OpenI>
  for +nt: {Bool.not(Lg.isTail(os, t)) == True{} : Bool}
  for +h: {Lg.allAt(evs, at, os) == True{} : Bool}
  {Lg.allAt(Lg.V{q, d, k, i, t} <> evs, at, os) == True{} : Bool}

def allat_pre(evs, at, os, q, d, k, i, t, nt, h):
  Lemma.and_true_intro(Lg.implies(Lg.isTail(os, t), Nat.is_eq(i, at)), Lg.allAt(evs, at, os), not_tail_implies(Lg.isTail(os, t), Nat.is_eq(i, at), nt), h)

law stamps_preV:
  for evs: +List<Lg.Ev>
  for +lg: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +t: +List<Lg.OpenI>
  for +cl: {stampsClosed(evs, t) == True{} : Bool}
  for +h: {Lg.stampsOk(evs, lg) == True{} : Bool}
  {Lg.stampsOk(evs, Lg.V{q, d, k, i, t} <> lg) == True{} : Bool}

def stamps_preV(evs, lg, q, d, k, i, t, cl, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      +nt = Lemma.and_true_left(Bool.not(Lg.isTail(os, t)), stampsClosed(rest, t), cl)
      Lemma.and_true_intro(Lg.allAt(Lg.V{q, d, k, i, t} <> lg, at, os), Lg.stampsOk(rest, Lg.V{q, d, k, i, t} <> lg),
        allat_pre(lg, at, os, q, d, k, i, t, nt, Lemma.and_true_left(Lg.allAt(lg, at, os), Lg.stampsOk(rest, lg), h)),
        stamps_preV(rest, lg, q, d, k, i, t, Lemma.and_true_right_side(Bool.not(Lg.isTail(os, t)), stampsClosed(rest, t), cl), Lemma.and_true_right_side(Lg.allAt(lg, at, os), Lg.stampsOk(rest, lg), h)))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os}, +rest}:
      stamps_preV(rest, lg, q, d, k, i, t, cl, h)

law stamps_preS:
  for evs: +List<Lg.Ev>
  for +lg: +List<Lg.Ev>
  for +x: Nat
  for +at: Nat
  for +os: +List<Lg.OpenI>
  for +h: {Lg.stampsOk(evs, lg) == True{} : Bool}
  {Lg.stampsOk(evs, Lg.S{x, at, os} <> lg) == True{} : Bool}

def stamps_preS(evs, lg, x, at, os, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.S{+x2, +at2, +os2}, +rest}:
      Lemma.and_true_intro(Lg.allAt(lg, at2, os2), Lg.stampsOk(rest, Lg.S{x, at, os} <> lg),
        Lemma.and_true_left(Lg.allAt(lg, at2, os2), Lg.stampsOk(rest, lg), h),
        stamps_preS(rest, lg, x, at, os, Lemma.and_true_right_side(Lg.allAt(lg, at2, os2), Lg.stampsOk(rest, lg), h)))
    case Con{Lg.V{+q, +d, +k, +i, +os2}, +rest}:
      stamps_preS(rest, lg, x, at, os, h)

# ---- P7: a call inside a stamped run went in place or as stamped ----

def pin_rule_pre(item: Maybe<&2, Core.Sym>, +e: Lg.Ev, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +h: {Lg.pinRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.pinRule(item, pred, g, input, q, d, k, i, os, s, e <> lg) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+x, +need}}:
      or_mono(Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, s, lg), Lg.fastOk(pred, g, input, x, q, d, k, i, os, e <> lg), Lg.stpOk(g, x, q, d, k, i, os, s, e <> lg), h,
        f => fast_pre(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)), e, x, i, q, d, k, os, lg, f),
        st => stp_pre(e, g, x, q, d, k, i, os, s, lg, st))
    case Some{Core.Terminal{+tk}}:
      {==}
    case None{}:
      {==}

def stp_grow(+g: +List<Core.Production>, +x: Nat, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>, +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.stpOk(g, x, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.stpOk(g, x, q, d, k, i, os, t, lg) == True{} : Bool}:
  +sv = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg)) : Bool}
  +sv2 = {Bool.and(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, t), Lg.vIn(q, 1n+d, k, i, os, lg)) : Bool}
  and_mono(Lg.sIn(x, i, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv), Lg.sIn(x, i, lg), Lg.implies(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv2), h,
    a => a,
    im => implies_mono(Gll.needHolds(Gll.needAt(g, q, d), i, i), sv, sv2, im,
      c => and_mono(Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, s), Lg.vIn(q, 1n+d, k, i, os, lg), Check.stepIn(Core.Bsr{q, 1n+d, k, i, i}, t), Lg.vIn(q, 1n+d, k, i, os, lg), c,
        a2 => R.step_grow(s, t, Core.Bsr{q, 1n+d, k, i, i}, gr, a2), v => v)))

def pin_rule_grow(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.pinRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.pinRule(item, pred, g, input, q, d, k, i, os, t, lg) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+x, +need}}:
      or_mono(Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, s, lg), Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, t, lg), h,
        f => f, st => stp_grow(g, x, q, d, k, i, os, s, t, lg, gr, st))
    case Some{Core.Terminal{+tk}}:
      {==}
    case None{}:
      {==}

# pinAll with one event more in the reference log.
law pinall_ref:
  for evs: +List<Lg.Ev>
  for +pin: +List<Lg.OpenI>
  for +e: Lg.Ev
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h: {Lg.pinAll(evs, pin, pred, g, input, s, lg) == True{} : Bool}
  {Lg.pinAll(evs, pin, pred, g, input, s, e <> lg) == True{} : Bool}

def pinall_ref(evs, pin, e, pred, g, input, s, lg, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      and_mono(Lg.implies(Lg.isTail(pin, os), r), Lg.pinAll(rest, pin, pred, g, input, s, lg),
        Lg.implies(Lg.isTail(pin, os), Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, e <> lg)), Lg.pinAll(rest, pin, pred, g, input, s, e <> lg), h,
        a => implies_mono(Lg.isTail(pin, os), r, Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, e <> lg), a,
          b => pin_rule_pre(Gll.nthSym(Core.rhsOf(g, q), d), e, pred, g, input, q, d, k, i, os, s, lg, b)),
        b2 => pinall_ref(rest, pin, e, pred, g, input, s, lg, b2))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      pinall_ref(rest, pin, e, pred, g, input, s, lg, h)

law pinall_grow:
  for evs: +List<Lg.Ev>
  for +pin: +List<Lg.OpenI>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.pinAll(evs, pin, pred, g, input, s, lg) == True{} : Bool}
  {Lg.pinAll(evs, pin, pred, g, input, t, lg) == True{} : Bool}

def pinall_grow(evs, pin, pred, g, input, s, t, lg, gr, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      and_mono(Lg.implies(Lg.isTail(pin, os), r), Lg.pinAll(rest, pin, pred, g, input, s, lg),
        Lg.implies(Lg.isTail(pin, os), Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, t, lg)), Lg.pinAll(rest, pin, pred, g, input, t, lg), h,
        a => implies_mono(Lg.isTail(pin, os), r, Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, t, lg), a,
          b => pin_rule_grow(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, t, lg, gr, b)),
        b2 => pinall_grow(rest, pin, pred, g, input, s, t, lg, gr, b2))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      pinall_grow(rest, pin, pred, g, input, s, t, lg, gr, h)

def start_pre(m: Maybe<&2, Nat>, +e: Lg.Ev, +x: Nat, +at: Nat, os: +List<Lg.OpenI>, +lg: +List<Lg.Ev>,
  +h: {Lg.stampStart(m, x, at, os, lg) == True{} : Bool}) -> {Lg.stampStart(m, x, at, os, e <> lg) == True{} : Bool}:
  match m os:
    case Some{+p} Con{Lg.OpenI{+x2, +at2, +e2, +oid}, +rest}:
      and_mono(Bool.and(Nat.is_eq(x, x2), Nat.is_eq(at, at2)), Lg.vIn(p, 0n, at, at, Lg.OpenI{x2, at2, e2, oid} <> rest, lg),
        Bool.and(Nat.is_eq(x, x2), Nat.is_eq(at, at2)), Lg.vIn(p, 0n, at, at, Lg.OpenI{x2, at2, e2, oid} <> rest, e <> lg), h,
        a => a, v => vIn_cons(e, p, 0n, at, at, Lg.OpenI{x2, at2, e2, oid} <> rest, lg, v))
    case None{} +o0:
      h
    case Some{+p} Nil{}:
      h

law s78_preV:
  for evs: +List<Lg.Ev>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i: Nat
  for +t: +List<Lg.OpenI>
  for +cl: {stampsClosed(evs, t) == True{} : Bool}
  for +h: {Lg.stamps78(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.stamps78(evs, pred, g, input, s, Lg.V{q, d, k, i, t} <> lg) == True{} : Bool}

def s78_preV(evs, pred, g, input, s, lg, q, d, k, i, t, cl, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      +e = {Lg.V{q, d, k, i, t} : Lg.Ev}
      +m = {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, at), x, 0n, at)) : Maybe<&2, Nat>}
      +pa = {Lg.pinAll(lg, os, pred, g, input, s, lg) : Bool}
      +st = {Lg.stampStart(m, x, at, os, lg) : Bool}
      +hd = Lemma.and_true_left(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)
      +nt = Lemma.and_true_left(Bool.not(Lg.isTail(os, t)), stampsClosed(rest, t), cl)
      +r = {Lg.pinRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, t, s, e <> lg) : Bool}
      Lemma.and_true_intro(Bool.and(Lg.pinAll(e <> lg, os, pred, g, input, s, e <> lg), Lg.stampStart(m, x, at, os, e <> lg)), Lg.stamps78(rest, pred, g, input, s, e <> lg),
        Lemma.and_true_intro(Lg.pinAll(e <> lg, os, pred, g, input, s, e <> lg), Lg.stampStart(m, x, at, os, e <> lg),
          Lemma.and_true_intro(Lg.implies(Lg.isTail(os, t), r), Lg.pinAll(lg, os, pred, g, input, s, e <> lg), not_tail_implies(Lg.isTail(os, t), r, nt),
            pinall_ref(lg, os, e, pred, g, input, s, lg, Lemma.and_true_left(pa, st, hd))),
          start_pre(m, e, x, at, os, lg, Lemma.and_true_right_side(pa, st, hd))),
        s78_preV(rest, pred, g, input, s, lg, q, d, k, i, t, Lemma.and_true_right_side(Bool.not(Lg.isTail(os, t)), stampsClosed(rest, t), cl),
          Lemma.and_true_right_side(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os}, +rest}:
      s78_preV(rest, pred, g, input, s, lg, q, d, k, i, t, cl, h)

law s78_preS:
  for evs: +List<Lg.Ev>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +x0: Nat
  for +at0: Nat
  for +os0: +List<Lg.OpenI>
  for +h: {Lg.stamps78(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.stamps78(evs, pred, g, input, s, Lg.S{x0, at0, os0} <> lg) == True{} : Bool}

def s78_preS(evs, pred, g, input, s, lg, x0, at0, os0, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      +e = {Lg.S{x0, at0, os0} : Lg.Ev}
      +m = {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, at), x, 0n, at)) : Maybe<&2, Nat>}
      +pa = {Lg.pinAll(lg, os, pred, g, input, s, lg) : Bool}
      +st = {Lg.stampStart(m, x, at, os, lg) : Bool}
      +hd = Lemma.and_true_left(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)
      Lemma.and_true_intro(Bool.and(Lg.pinAll(lg, os, pred, g, input, s, e <> lg), Lg.stampStart(m, x, at, os, e <> lg)), Lg.stamps78(rest, pred, g, input, s, e <> lg),
        Lemma.and_true_intro(Lg.pinAll(lg, os, pred, g, input, s, e <> lg), Lg.stampStart(m, x, at, os, e <> lg),
          pinall_ref(lg, os, e, pred, g, input, s, lg, Lemma.and_true_left(pa, st, hd)), start_pre(m, e, x, at, os, lg, Lemma.and_true_right_side(pa, st, hd))),
        s78_preS(rest, pred, g, input, s, lg, x0, at0, os0, Lemma.and_true_right_side(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os}, +rest}:
      s78_preS(rest, pred, g, input, s, lg, x0, at0, os0, h)

law s78_grow:
  for evs: +List<Lg.Ev>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.stamps78(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.stamps78(evs, pred, g, input, t, lg) == True{} : Bool}

def s78_grow(evs, pred, g, input, s, t, lg, gr, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.S{+x, +at, +os}, +rest}:
      +m = {Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, at), x, 0n, at)) : Maybe<&2, Nat>}
      +pa = {Lg.pinAll(lg, os, pred, g, input, s, lg) : Bool}
      +st = {Lg.stampStart(m, x, at, os, lg) : Bool}
      +hd = Lemma.and_true_left(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)
      Lemma.and_true_intro(Bool.and(Lg.pinAll(lg, os, pred, g, input, t, lg), st), Lg.stamps78(rest, pred, g, input, t, lg),
        Lemma.and_true_intro(Lg.pinAll(lg, os, pred, g, input, t, lg), st, pinall_grow(lg, os, pred, g, input, s, t, lg, gr, Lemma.and_true_left(pa, st, hd)), Lemma.and_true_right_side(pa, st, hd)),
        s78_grow(rest, pred, g, input, s, t, lg, gr, Lemma.and_true_right_side(Bool.and(pa, st), Lg.stamps78(rest, pred, g, input, s, lg), h)))
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os}, +rest}:
      s78_grow(rest, pred, g, input, s, t, lg, gr, h)

# ---- P6: a premise that only weakens ----

def anti2(f: Bool, s0: Bool, +r: Bool, +h: {Lg.implies(Bool.and(Bool.not(f), Bool.not(s0)), r) == True{} : Bool},
  ff: {f == True{} : Bool} -> {False{} == True{} : Bool}, fs: {s0 == True{} : Bool} -> {False{} == True{} : Bool}) -> {r == True{} : Bool}:
  match f s0:
    case True{} +s1:
      Empty.absurd({r == True{} : Bool}, Lemma.false_is_not_true(ff({==})))
    case False{} True{}:
      Empty.absurd({r == True{} : Bool}, Lemma.false_is_not_true(fs({==})))
    case False{} False{}:
      h

def anti(f2: Bool, s2: Bool, f: Bool, s0: Bool, +r: Bool, +r2: Bool, +h: {Lg.implies(Bool.and(Bool.not(f), Bool.not(s0)), r) == True{} : Bool},
  ff: {f == True{} : Bool} -> {f2 == True{} : Bool}, fs: {s0 == True{} : Bool} -> {s2 == True{} : Bool}, fr: {r == True{} : Bool} -> {r2 == True{} : Bool})
  -> {Lg.implies(Bool.and(Bool.not(f2), Bool.not(s2)), r2) == True{} : Bool}:
  match f2 s2:
    case True{} +s3:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      fr(anti2(f, s0, r, h, ff, fs))

law regs_grow:
  for os: +List<Lg.OpenI>
  for +s: Gll.GState
  for +t: Gll.GState
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.opensReg(os, s) == True{} : Bool}
  {Lg.opensReg(os, t) == True{} : Bool}

def regs_grow(os, s, t, gr, h):
  match os:
    case Nil{}:
      {==}
    case Con{Lg.OpenI{+x, +st, +e, +oid}, +rest}:
      and_mono(Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(s)), Lg.opensReg(rest, s), Check.retIn(Gll.CKey{x, st}, e, Check.returnsOf(t)), Lg.opensReg(rest, t), h,
        a => R.ret_grow(s, t, Gll.CKey{x, st}, e, gr, a), b => regs_grow(rest, s, t, gr, b))

def split_rule_pre(item: Maybe<&2, Core.Sym>, +e: Lg.Ev, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +h: {Lg.splitRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.splitRule(item, pred, g, input, q, d, k, i, os, s, e <> lg) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+x, +need}}:
      anti(Lg.fastOk(pred, g, input, x, q, d, k, i, os, e <> lg), Lg.stpOk(g, x, q, d, k, i, os, s, e <> lg), Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, s, lg),
        Lg.opensReg(os, s), Lg.opensReg(os, s), h,
        f => fast_pre(Lz.onlyOne(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i)), e, x, i, q, d, k, os, lg, f),
        st => stp_pre(e, g, x, q, d, k, i, os, s, lg, st), r => r)
    case Some{Core.Terminal{+tk}}:
      {==}
    case None{}:
      {==}

def split_rule_grow(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +d: Nat, +k: Nat, +i: Nat, +os: +List<Lg.OpenI>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.splitRule(item, pred, g, input, q, d, k, i, os, s, lg) == True{} : Bool}) -> {Lg.splitRule(item, pred, g, input, q, d, k, i, os, t, lg) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+x, +need}}:
      anti(Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, t, lg), Lg.fastOk(pred, g, input, x, q, d, k, i, os, lg), Lg.stpOk(g, x, q, d, k, i, os, s, lg),
        Lg.opensReg(os, s), Lg.opensReg(os, t), h,
        f => f, st => stp_grow(g, x, q, d, k, i, os, s, t, lg, gr, st), r => regs_grow(os, s, t, gr, r))
    case Some{Core.Terminal{+tk}}:
      {==}
    case None{}:
      {==}

law splits_pre:
  for evs: +List<Lg.Ev>
  for +e: Lg.Ev
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +h: {Lg.splitsOk(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.splitsOk(evs, pred, g, input, s, e <> lg) == True{} : Bool}

def splits_pre(evs, e, pred, g, input, s, lg, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      Lemma.and_true_intro(Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, e <> lg), Lg.splitsOk(rest, pred, g, input, s, e <> lg),
        split_rule_pre(Gll.nthSym(Core.rhsOf(g, q), d), e, pred, g, input, q, d, k, i, os, s, lg, Lemma.and_true_left(r, Lg.splitsOk(rest, pred, g, input, s, lg), h)),
        splits_pre(rest, e, pred, g, input, s, lg, Lemma.and_true_right_side(r, Lg.splitsOk(rest, pred, g, input, s, lg), h)))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      splits_pre(rest, e, pred, g, input, s, lg, h)

law splits_grow:
  for evs: +List<Lg.Ev>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.splitsOk(evs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.splitsOk(evs, pred, g, input, t, lg) == True{} : Bool}

def splits_grow(evs, pred, g, input, s, t, lg, gr, h):
  match evs:
    case Nil{}:
      {==}
    case Con{Lg.V{+q, +d, +k, +i, +os}, +rest}:
      +r = {Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, lg) : Bool}
      Lemma.and_true_intro(Lg.splitRule(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, t, lg), Lg.splitsOk(rest, pred, g, input, t, lg),
        split_rule_grow(Gll.nthSym(Core.rhsOf(g, q), d), pred, g, input, q, d, k, i, os, s, t, lg, gr, Lemma.and_true_left(r, Lg.splitsOk(rest, pred, g, input, s, lg), h)),
        splits_grow(rest, pred, g, input, s, t, lg, gr, Lemma.and_true_right_side(r, Lg.splitsOk(rest, pred, g, input, s, lg), h)))
    case Con{Lg.S{+x, +at, +os}, +rest}:
      splits_grow(rest, pred, g, input, s, t, lg, gr, h)

# ======== THE CLUSTERS MADE AT A SPLIT STAY CUT (P4) ========
#
# A cluster made at a split has a return edge, so its key is a cluster; the top of every stack
# of the current run is a call made in place, whose key is no cluster yet. So a new visit's
# stack is never a split run's stack, and no split run ends later.

# Every return edge's key is a cluster.
def retKeysIn(rs: +List<Gll.Ret>, +cs: +List<Gll.CKey>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Gll.Ret{+key, e}, rest}:
      Bool.and(Gll.keyIn(key, cs), retKeysIn(rest, cs))

# The top of the stack is a call with no cluster.
def headFree(t: +List<Lg.OpenI>, +cs: +List<Gll.CKey>) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{Lg.OpenI{+x, +i, e, oid}, rest}:
      Bool.not(Gll.keyIn(Gll.CKey{x, i}, cs))

def ret_key_pick(+key: Gll.CKey, +e: Gll.Edge, +k2: Gll.CKey, +e2: Gll.Edge, +rest: +List<Gll.Ret>, +cs: +List<Gll.CKey>,
  cases: Either<{Bool.and(Gll.keyEq(key, k2), Check.edgeEq(e, e2)) == True{} : Bool}, {Check.retIn(key, e, rest) == True{} : Bool}>,
  +here: {Gll.keyIn(k2, cs) == True{} : Bool},
  later: {Check.retIn(key, e, rest) == True{} : Bool} -> {Gll.keyIn(key, cs) == True{} : Bool}) -> {Gll.keyIn(key, cs) == True{} : Bool}:
  match cases:
    case Inl{+h}:
      %Equal.sym(Gll.CKey, key, k2, G.key_eq_sound(key, k2, Lemma.and_true_left(Gll.keyEq(key, k2), Check.edgeEq(e, e2), h))) : {Gll.keyIn(_, cs) == True{} : Bool}
      here
    case Inr{+m}:
      later(m)

# A return edge's key is a cluster.
law ret_key_in:
  for rs: +List<Gll.Ret>
  for +key: Gll.CKey
  for +e: Gll.Edge
  for +cs: +List<Gll.CKey>
  for +hk: {retKeysIn(rs, cs) == True{} : Bool}
  for +h: {Check.retIn(key, e, rs) == True{} : Bool}
  {Gll.keyIn(key, cs) == True{} : Bool}

def ret_key_in(rs, key, e, cs, hk, h):
  match rs:
    case Nil{}:
      Empty.absurd({Gll.keyIn(key, cs) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Gll.Ret{+k2, +e2}, +rest}:
      ret_key_pick(key, e, k2, e2, rest, cs, Lemma.or_true_cases(Bool.and(Gll.keyEq(key, k2), Check.edgeEq(e, e2)), Check.retIn(key, e, rest), h),
        Lemma.and_true_left(Gll.keyIn(k2, cs), retKeysIn(rest, cs), hk),
        m => ret_key_in(rest, key, e, cs, Lemma.and_true_right_side(Gll.keyIn(k2, cs), retKeysIn(rest, cs), hk), m))

def topX(os: +List<Lg.OpenI>) -> Nat:
  match os:
    case Con{Lg.OpenI{+x, i, e, oid}, rest}:
      x
    case Nil{}:
      0n

def topI(os: +List<Lg.OpenI>) -> Nat:
  match os:
    case Con{Lg.OpenI{x, +i, e, oid}, rest}:
      i
    case Nil{}:
      0n

def same_top2(b: Bool, +x2: Nat, +i2: Nat, +e2: Gll.Edge, +id2: Nat, +r2: +List<Lg.OpenI>, +x3: Nat, +i3: Nat, +e3: Gll.Edge, +id3: Nat, +r3: +List<Lg.OpenI>, +cs: +List<Gll.CKey>,
  +eb: {Lg.opensEq(Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3) == b : Bool},
  +kin: {Gll.keyIn(Gll.CKey{x2, i2}, cs) == True{} : Bool},
  +hf: {Bool.not(Gll.keyIn(Gll.CKey{x3, i3}, cs)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = PW.opens_eq_sound(Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3, eb)
      +ex = Equal.cong(+List<Lg.OpenI>, Nat, v => topX(v), Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3, eq)
      +ei = Equal.cong(+List<Lg.OpenI>, Nat, v => topI(v), Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3, eq)
      +k2 = {(%ex : {Gll.keyIn(Gll.CKey{_, i2}, cs) == True{} : Bool} kin) : {Gll.keyIn(Gll.CKey{x3, i2}, cs) == True{} : Bool}}
      +k3 = {(%ei : {Gll.keyIn(Gll.CKey{x3, _}, cs) == True{} : Bool} k2) : {Gll.keyIn(Gll.CKey{x3, i3}, cs) == True{} : Bool}}
      Empty.absurd({True{} == False{} : Bool}, PW.not_both(Gll.keyIn(Gll.CKey{x3, i3}, cs), k3, hf))

def same_top(+x2: Nat, +i2: Nat, +e2: Gll.Edge, +id2: Nat, +r2: +List<Lg.OpenI>, +x3: Nat, +i3: Nat, +e3: Gll.Edge, +id3: Nat, +r3: +List<Lg.OpenI>, +cs: +List<Gll.CKey>,
  +kin: {Gll.keyIn(Gll.CKey{x2, i2}, cs) == True{} : Bool},
  +hf: {Bool.not(Gll.keyIn(Gll.CKey{x3, i3}, cs)) == True{} : Bool})
  -> {Lg.opensEq(Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3) == False{} : Bool}:
  same_top2(Lg.opensEq(Lg.OpenI{x2, i2, e2, id2} <> r2, Lg.OpenI{x3, i3, e3, id3} <> r3), x2, i2, e2, id2, r2, x3, i3, e3, id3, r3, cs, {==}, kin, hf)

# A split run's stack is not the new visit's stack.
def split_not_t(os2: +List<Lg.OpenI>, t: +List<Lg.OpenI>, +x: Nat, +i: Nat, +p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>,
  +hk: {retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  +hf: {headFree(t, Check.clustersOf(s)) == True{} : Bool},
  +hs: {Lg.splitStart(os2, x, i, p, g, s, lg) == True{} : Bool}) -> {Lg.opensEq(os2, t) == False{} : Bool}:
  match os2 t:
    case Nil{} +t0:
      Empty.absurd({Lg.opensEq([], t0) == False{} : Bool}, Lemma.false_is_not_true(hs))
    case Con{+o, +r} Nil{}:
      {==}
    case Con{Lg.OpenI{+x2, +i2, +e2, +id2}, +r2} Con{Lg.OpenI{+x3, +i3, +e3, +id3}, +r3}:
      +hd = {Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, i2)) : Bool}
      +rt = Lemma.and_true_left(Check.retIn(Gll.CKey{x, i}, e2, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, i, Lg.OpenI{x2, i2, e2, id2} <> r2, lg)),
        Lemma.and_true_right_side(hd, Bool.and(Check.retIn(Gll.CKey{x, i}, e2, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, i, Lg.OpenI{x2, i2, e2, id2} <> r2, lg))), hs))
      +kin = ret_key_in(Check.returnsOf(s), Gll.CKey{x, i}, e2, Check.clustersOf(s), hk, rt)
      +ex = Lemma.nat_eq_sound(x, x2, Lemma.and_true_left(Nat.is_eq(x, x2), Nat.is_eq(i, i2), Lemma.and_true_left(hd, Bool.and(Check.retIn(Gll.CKey{x, i}, e2, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, i, Lg.OpenI{x2, i2, e2, id2} <> r2, lg))), hs)))
      +ei = Lemma.nat_eq_sound(i, i2, Lemma.and_true_right_side(Nat.is_eq(x, x2), Nat.is_eq(i, i2), Lemma.and_true_left(hd, Bool.and(Check.retIn(Gll.CKey{x, i}, e2, Check.returnsOf(s)), Bool.not(Lg.endsUnder(p, g, i, Lg.OpenI{x2, i2, e2, id2} <> r2, lg))), hs)))
      +kin2 = {(%ex : {Gll.keyIn(Gll.CKey{_, i}, Check.clustersOf(s)) == True{} : Bool} kin) : {Gll.keyIn(Gll.CKey{x2, i}, Check.clustersOf(s)) == True{} : Bool}}
      +kin3 = {(%ei : {Gll.keyIn(Gll.CKey{x2, _}, Check.clustersOf(s)) == True{} : Bool} kin2) : {Gll.keyIn(Gll.CKey{x2, i2}, Check.clustersOf(s)) == True{} : Bool}}
      same_top(x2, i2, e2, id2, r2, x3, i3, e3, id3, r3, Check.clustersOf(s), kin3, hf)


def and_false_r(a: Bool, +x: Bool, +hx: {x == False{} : Bool}) -> {Bool.and(a, x) == False{} : Bool}:
  match a:
    case True{}:
      hx
    case False{}:
      {==}

def not_or(a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +hb: {Bool.not(b) == True{} : Bool}) -> {Bool.not(Bool.or(a, b)) == True{} : Bool}:
  match a:
    case False{}:
      hb
    case True{}:
      Empty.absurd({Bool.not(Bool.or(True{}, b)) == True{} : Bool}, Lemma.true_is_not_false(ha))

def start_preV(os2: +List<Lg.OpenI>, +x: Nat, +i: Nat, +p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +d: Nat, +k: Nat, +i3: Nat, +t: +List<Lg.OpenI>,
  +ne: {Lg.opensEq(os2, t) == False{} : Bool},
  +h: {Lg.splitStart(os2, x, i, p, g, s, lg) == True{} : Bool}) -> {Lg.splitStart(os2, x, i, p, g, s, Lg.V{q, d, k, i3, t} <> lg) == True{} : Bool}:
  match os2:
    case Nil{}:
      h
    case Con{Lg.OpenI{+x2, +i2, +e, +oid}, +r}:
      +o = {Lg.OpenI{x2, i2, e, oid} <> r : +List<Lg.OpenI>}
      +hd = {Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, i2)) : Bool}
      +rt = {Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(s)) : Bool}
      +nn = {Lg.isNoneSym(Gll.nthSym(Core.rhsOf(g, p), d)) : Bool}
      +hA = and_false_r(Nat.is_eq(p, q), Bool.and(nn, Bool.and(Nat.is_eq(i, k), Lg.opensEq(o, t))), and_false_r(nn, Bool.and(Nat.is_eq(i, k), Lg.opensEq(o, t)), and_false_r(Nat.is_eq(i, k), Lg.opensEq(o, t), ne)))
      +h1 = Lemma.and_true_right_side(hd, Bool.and(rt, Bool.not(Lg.endsUnder(p, g, i, o, lg))), h)
      Lemma.and_true_intro(hd, Bool.and(rt, Bool.not(Lg.endsUnder(p, g, i, o, Lg.V{q, d, k, i3, t} <> lg))), Lemma.and_true_left(hd, Bool.and(rt, Bool.not(Lg.endsUnder(p, g, i, o, lg))), h),
        Lemma.and_true_intro(rt, Bool.not(Lg.endsUnder(p, g, i, o, Lg.V{q, d, k, i3, t} <> lg)), Lemma.and_true_left(rt, Bool.not(Lg.endsUnder(p, g, i, o, lg)), h1),
          not_or(Bool.and(Nat.is_eq(p, q), Bool.and(nn, Bool.and(Nat.is_eq(i, k), Lg.opensEq(o, t)))), Lg.endsUnder(p, g, i, o, lg), hA,
            Lemma.and_true_right_side(rt, Bool.not(Lg.endsUnder(p, g, i, o, lg)), h1))))

# splitFrom with a new visit in the reference log.
law sf_refV:
  for evs: +List<Lg.Ev>
  for +x: Nat
  for +i: Nat
  for +p: Nat
  for +g: +List<Core.Production>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i3: Nat
  for +t: +List<Lg.OpenI>
  for +hk: {retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}
  for +hf: {headFree(t, Check.clustersOf(s)) == True{} : Bool}
  for +h: {Lg.splitFrom(evs, x, i, p, g, s, lg) == True{} : Bool}
  {Lg.splitFrom(evs, x, i, p, g, s, Lg.V{q, d, k, i3, t} <> lg) == True{} : Bool}

def sf_refV(evs, x, i, p, g, s, lg, q, d, k, i3, t, hk, hf, h):
  match evs:
    case Nil{}:
      h
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +e = {Lg.V{q, d, k, i3, t} : Lg.Ev}
      +idx = {Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))) : Bool}
      or_mono(Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg))), Lg.splitFrom(rest, x, i, p, g, s, lg),
        Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg))), Lg.splitFrom(rest, x, i, p, g, s, e <> lg), h,
        a => and_mono(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg)), idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg)), a,
          z => z,
          b => and_mono(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg), Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg), b,
            v => vIn_cons(e, p, 0n, i, i, os2, lg, v),
            +st => start_preV(os2, x, i, p, g, s, lg, q, d, k, i3, t, split_not_t(os2, t, x, i, p, g, s, lg, hk, hf, st), st))),
        r => sf_refV(rest, x, i, p, g, s, lg, q, d, k, i3, t, hk, hf, r))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      sf_refV(rest, x, i, p, g, s, lg, q, d, k, i3, t, hk, hf, h)

def start_preS(os2: +List<Lg.OpenI>, +x: Nat, +i: Nat, +p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +x0: Nat, +at0: Nat, +o0: +List<Lg.OpenI>,
  +h: {Lg.splitStart(os2, x, i, p, g, s, lg) == True{} : Bool}) -> {Lg.splitStart(os2, x, i, p, g, s, Lg.S{x0, at0, o0} <> lg) == True{} : Bool}:
  match os2:
    case Nil{}:
      h
    case Con{Lg.OpenI{+x2, +i2, +e, +oid}, +r}:
      h

law sf_refS:
  for evs: +List<Lg.Ev>
  for +x: Nat
  for +i: Nat
  for +p: Nat
  for +g: +List<Core.Production>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +x0: Nat
  for +at0: Nat
  for +o0: +List<Lg.OpenI>
  for +h: {Lg.splitFrom(evs, x, i, p, g, s, lg) == True{} : Bool}
  {Lg.splitFrom(evs, x, i, p, g, s, Lg.S{x0, at0, o0} <> lg) == True{} : Bool}

def sf_refS(evs, x, i, p, g, s, lg, x0, at0, o0, h):
  match evs:
    case Nil{}:
      h
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +e = {Lg.S{x0, at0, o0} : Lg.Ev}
      +idx = {Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))) : Bool}
      or_mono(Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg))), Lg.splitFrom(rest, x, i, p, g, s, lg),
        Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg))), Lg.splitFrom(rest, x, i, p, g, s, e <> lg), h,
        a => and_mono(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg)), idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg)), a,
          z => z,
          b => and_mono(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg), Lg.vIn(p, 0n, i, i, os2, e <> lg), Lg.splitStart(os2, x, i, p, g, s, e <> lg), b,
            v => v, st => start_preS(os2, x, i, p, g, s, lg, x0, at0, o0, st))),
        r => sf_refS(rest, x, i, p, g, s, lg, x0, at0, o0, r))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      sf_refS(rest, x, i, p, g, s, lg, x0, at0, o0, h)

def start_grow(os2: +List<Lg.OpenI>, +x: Nat, +i: Nat, +p: Nat, +g: +List<Core.Production>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>, +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.splitStart(os2, x, i, p, g, s, lg) == True{} : Bool}) -> {Lg.splitStart(os2, x, i, p, g, t, lg) == True{} : Bool}:
  match os2:
    case Nil{}:
      h
    case Con{Lg.OpenI{+x2, +i2, +e, +oid}, +r}:
      +o = {Lg.OpenI{x2, i2, e, oid} <> r : +List<Lg.OpenI>}
      +hd = {Bool.and(Nat.is_eq(x, x2), Nat.is_eq(i, i2)) : Bool}
      +nu = {Bool.not(Lg.endsUnder(p, g, i, o, lg)) : Bool}
      and_mono(hd, Bool.and(Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(s)), nu), hd, Bool.and(Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(t)), nu), h,
        a => a, b => and_mono(Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(s)), nu, Check.retIn(Gll.CKey{x, i}, e, Check.returnsOf(t)), nu, b,
          r1 => R.ret_grow(s, t, Gll.CKey{x, i}, e, gr, r1), n => n))

law sf_grow:
  for evs: +List<Lg.Ev>
  for +x: Nat
  for +i: Nat
  for +p: Nat
  for +g: +List<Core.Production>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.splitFrom(evs, x, i, p, g, s, lg) == True{} : Bool}
  {Lg.splitFrom(evs, x, i, p, g, t, lg) == True{} : Bool}

def sf_grow(evs, x, i, p, g, s, t, lg, gr, h):
  match evs:
    case Nil{}:
      h
    case Con{Lg.V{+q2, +d2, +k2, +i2, +os2}, +rest}:
      +idx = {Bool.and(Nat.is_eq(q2, p), Bool.and(Nat.is_eq(d2, 0n), Bool.and(Nat.is_eq(k2, i), Nat.is_eq(i2, i)))) : Bool}
      or_mono(Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg))), Lg.splitFrom(rest, x, i, p, g, s, lg),
        Bool.and(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, t, lg))), Lg.splitFrom(rest, x, i, p, g, t, lg), h,
        a => and_mono(idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg)), idx, Bool.and(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, t, lg)), a,
          z => z,
          b => and_mono(Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, s, lg), Lg.vIn(p, 0n, i, i, os2, lg), Lg.splitStart(os2, x, i, p, g, t, lg), b,
            v => v, st => start_grow(os2, x, i, p, g, s, t, lg, gr, st))),
        r => sf_grow(rest, x, i, p, g, s, t, lg, gr, r))
    case Con{Lg.S{+a, +b, +c}, +rest}:
      sf_grow(rest, x, i, p, g, s, t, lg, gr, h)

law seen_all_grow:
  for ds: +List<Gll.Desc>
  for +s: Gll.GState
  for +t: Gll.GState
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Check.allSeen(ds, s) == True{} : Bool}
  {Check.allSeen(ds, t) == True{} : Bool}

def seen_all_grow(ds, s, t, gr, h):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      and_mono(Check.seenIn(d, s), Check.allSeen(rest, s), Check.seenIn(d, t), Check.allSeen(rest, t), h,
        a => R.seen_grow(s, t, d, gr, a), b => seen_all_grow(rest, s, t, gr, b))

# ---- P4 for a fixed list of clusters ----

def sok_preV(m: Maybe<&2, Nat>, +x: Nat, +i: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +q: Nat, +d: Nat, +k: Nat, +i3: Nat, +t: +List<Lg.OpenI>,
  +hk: {retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool},
  +hf: {headFree(t, Check.clustersOf(s)) == True{} : Bool},
  +h: {Lg.splitOk(m, x, i, g, s, lg) == True{} : Bool}) -> {Lg.splitOk(m, x, i, g, s, Lg.V{q, d, k, i3, t} <> lg) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+p}:
      +e = {Lg.V{q, d, k, i3, t} : Lg.Ev}
      Lemma.or_true_right_intro(Bool.and(Bool.and(Nat.is_eq(q, p), Bool.and(Nat.is_eq(d, 0n), Bool.and(Nat.is_eq(k, i), Nat.is_eq(i3, i)))), Bool.and(Lg.vIn(p, 0n, i, i, t, e <> lg), Lg.splitStart(t, x, i, p, g, s, e <> lg))),
        Lg.splitFrom(lg, x, i, p, g, s, e <> lg), sf_refV(lg, x, i, p, g, s, lg, q, d, k, i3, t, hk, hf, h))

def sok_preS(m: Maybe<&2, Nat>, +x: Nat, +i: Nat, +g: +List<Core.Production>, +s: Gll.GState, +lg: +List<Lg.Ev>, +x0: Nat, +at0: Nat, +o0: +List<Lg.OpenI>,
  +h: {Lg.splitOk(m, x, i, g, s, lg) == True{} : Bool}) -> {Lg.splitOk(m, x, i, g, s, Lg.S{x0, at0, o0} <> lg) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+p}:
      sf_refS(lg, x, i, p, g, s, lg, x0, at0, o0, h)

def sok_grow(m: Maybe<&2, Nat>, +x: Nat, +i: Nat, +g: +List<Core.Production>, +s: Gll.GState, +t: Gll.GState, +lg: +List<Lg.Ev>, +gr: {Run.grows(s, t) == True{} : Bool},
  +h: {Lg.splitOk(m, x, i, g, s, lg) == True{} : Bool}) -> {Lg.splitOk(m, x, i, g, t, lg) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+p}:
      sf_grow(lg, x, i, p, g, s, t, lg, gr, h)

law clusters_preV:
  for cs: +List<Gll.CKey>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +q: Nat
  for +d: Nat
  for +k: Nat
  for +i3: Nat
  for +t: +List<Lg.OpenI>
  for +hk: {retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}
  for +hf: {headFree(t, Check.clustersOf(s)) == True{} : Bool}
  for +h: {Lg.clustersOk(cs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.clustersOk(cs, pred, g, input, s, Lg.V{q, d, k, i3, t} <> lg) == True{} : Bool}

def clusters_preV(cs, pred, g, input, s, lg, q, d, k, i3, t, hk, hf, h):
  match cs:
    case Nil{}:
      {==}
    case Con{Gll.CKey{+x, +i}, +rest}:
      +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      +e = {Lg.V{q, d, k, i3, t} : Lg.Ev}
      and_mono(Bool.or(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg)), Lg.clustersOk(rest, pred, g, input, s, lg),
        Bool.or(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, e <> lg)), Lg.clustersOk(rest, pred, g, input, s, e <> lg), h,
        a => or_mono(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg), Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, e <> lg), a,
          z => z, b => sok_preV(Lz.onlyOne(seeds), x, i, g, s, lg, q, d, k, i3, t, hk, hf, b)),
        r => clusters_preV(rest, pred, g, input, s, lg, q, d, k, i3, t, hk, hf, r))

law clusters_preS:
  for cs: +List<Gll.CKey>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +x0: Nat
  for +at0: Nat
  for +o0: +List<Lg.OpenI>
  for +h: {Lg.clustersOk(cs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.clustersOk(cs, pred, g, input, s, Lg.S{x0, at0, o0} <> lg) == True{} : Bool}

def clusters_preS(cs, pred, g, input, s, lg, x0, at0, o0, h):
  match cs:
    case Nil{}:
      {==}
    case Con{Gll.CKey{+x, +i}, +rest}:
      +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      +e = {Lg.S{x0, at0, o0} : Lg.Ev}
      and_mono(Bool.or(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg)), Lg.clustersOk(rest, pred, g, input, s, lg),
        Bool.or(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, e <> lg)), Lg.clustersOk(rest, pred, g, input, s, e <> lg), h,
        a => or_mono(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg), Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, e <> lg), a,
          z => z, b => sok_preS(Lz.onlyOne(seeds), x, i, g, s, lg, x0, at0, o0, b)),
        r => clusters_preS(rest, pred, g, input, s, lg, x0, at0, o0, r))

law clusters_grow:
  for cs: +List<Gll.CKey>
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +lg: +List<Lg.Ev>
  for +gr: {Run.grows(s, t) == True{} : Bool}
  for +h: {Lg.clustersOk(cs, pred, g, input, s, lg) == True{} : Bool}
  {Lg.clustersOk(cs, pred, g, input, t, lg) == True{} : Bool}

def clusters_grow(cs, pred, g, input, s, t, lg, gr, h):
  match cs:
    case Nil{}:
      {==}
    case Con{Gll.CKey{+x, +i}, +rest}:
      +seeds = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      and_mono(Bool.or(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg)), Lg.clustersOk(rest, pred, g, input, s, lg),
        Bool.or(Check.allSeen(seeds, t), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, t, lg)), Lg.clustersOk(rest, pred, g, input, t, lg), h,
        a => or_mono(Check.allSeen(seeds, s), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, s, lg), Check.allSeen(seeds, t), Lg.splitOk(Lz.onlyOne(seeds), x, i, g, t, lg), a,
          z => seen_all_grow(seeds, s, t, gr, z), b => sok_grow(Lz.onlyOne(seeds), x, i, g, s, t, lg, gr, b)),
        r => clusters_grow(rest, pred, g, input, s, t, lg, gr, r))
