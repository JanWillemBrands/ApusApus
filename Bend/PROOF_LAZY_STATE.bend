import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./LAZY_LOG.bend as Lg
import ./RUN.bend as Run
import ./PROOF_COUNT.bend as C
import ./PROOF_RUN.bend as R
import ./PROOF_LAZY_RUN.bend as LR

# WHAT THE LAZY RUN'S STATE KEEPS (LazyCNP.md, section 8, item 4, stage 3). PROOF_RUN.bend's
# invariant without its two closure parts (every cluster seeded, every queued descriptor done),
# which lazy CNP keeps in its log instead; plus: every return edge's key is a cluster. Each
# operation of the engine keeps it, and says what it adds.

def SInv(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> Type:
  {Check.allReturns(Check.returnsOf(s), g, Check.popsOf(s), s) == True{} : Bool} &
  {Run.popsKeyed(Check.popsOf(s), Check.clustersOf(s)) == True{} : Bool} &
  {Run.descsKeyed(Check.seenOf(s), g, Check.clustersOf(s)) == True{} : Bool} &
  {Run.retsKeyed(Check.returnsOf(s), g, Check.clustersOf(s)) == True{} : Bool} &
  {Run.subDescs(Run.todoOf(s), Check.seenOf(s)) == True{} : Bool} &
  {Run.descsBounded(Check.seenOf(s), g, input) == True{} : Bool} &
  {Run.retsBounded(Check.returnsOf(s), g, input) == True{} : Bool} &
  {Run.popsBounded(Check.popsOf(s), input) == True{} : Bool} &
  {LR.retKeysIn(Check.returnsOf(s), Check.clustersOf(s)) == True{} : Bool}

# The invariant after, the operation's own fact, growth, and what the pending descriptors need.
def StOut(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState, +post: Bool) -> Type:
  SInv(g, input, t) & {post == True{} : Bool} & {Run.grows(s, t) == True{} : Bool} &
  {Run.subDescs(Run.todoOf(s), Run.todoOf(t)) == True{} : Bool} & {Run.newQueued(Check.seenOf(t), Check.seenOf(s), Run.todoOf(t)) == True{} : Bool}

def rki_to(+a: +List<Gll.Ret>, +b: +List<Gll.Ret>, +c: +List<Gll.CKey>, +d: +List<Gll.CKey>,
  +e1: {a == b : +List<Gll.Ret>}, +e2: {c == d : +List<Gll.CKey>},
  +h: {LR.retKeysIn(b, d) == True{} : Bool}) -> {LR.retKeysIn(a, c) == True{} : Bool}:
  %Equal.sym(+List<Gll.Ret>, a, b, e1) : {LR.retKeysIn(_, c) == True{} : Bool}
  %Equal.sym(+List<Gll.CKey>, c, d, e2) : {LR.retKeysIn(b, _) == True{} : Bool}
  h

law rki_grow:
  for rs: +List<Gll.Ret>
  for +cs: +List<Gll.CKey>
  for +cs2: +List<Gll.CKey>
  for +sk: {Run.subKeys(cs, cs2) == True{} : Bool}
  for +h: {LR.retKeysIn(rs, cs) == True{} : Bool}
  {LR.retKeysIn(rs, cs2) == True{} : Bool}

def rki_grow(rs, cs, cs2, sk, h):
  match rs:
    case Nil{}:
      {==}
    case Con{Gll.Ret{+key, +e}, +rest}:
      Lemma.and_true_intro(Gll.keyIn(key, cs2), LR.retKeysIn(rest, cs2),
        R.key_sub(cs, key, cs2, Lemma.and_true_left(Gll.keyIn(key, cs), LR.retKeysIn(rest, cs), h), sk),
        rki_grow(rest, cs, cs2, sk, Lemma.and_true_right_side(Gll.keyIn(key, cs), LR.retKeysIn(rest, cs), h)))

# ---- An adding operation (PROOF_RUN.bend's Adds) keeps it ----

def sinv_from(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState,
  +gr: {Run.grows(s, t) == True{} : Bool},
  +nk: {Run.newKeyed(Check.seenOf(t), Check.seenOf(s), g, Check.clustersOf(s)) == True{} : Bool},
  +nt: {Run.newQueued(Run.todoOf(t), Run.todoOf(s), Check.seenOf(t)) == True{} : Bool},
  +nb: {Run.newBounded(Check.seenOf(t), Check.seenOf(s), g, input) == True{} : Bool},
  +ec: {Check.clustersOf(t) == Check.clustersOf(s) : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Check.returnsOf(s) : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == Check.popsOf(s) : +List<Gll.Pop>},
  p: SInv(g, input, s)) -> SInv(g, input, t):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      (R.returns_to(g, input, t, Check.returnsOf(t), Check.returnsOf(s), Check.popsOf(t), Check.popsOf(s), er, ep, R.returns_grow(Check.returnsOf(s), g, input, Check.popsOf(s), s, t, gr, h3)),
       (R.pops_keyed_to(Check.popsOf(t), Check.popsOf(s), Check.clustersOf(t), Check.clustersOf(s), ep, ec, h4),
        (R.descs_keyed_to(Check.seenOf(t), g, input, Check.clustersOf(t), Check.clustersOf(s), ec, R.keyed_new(Check.seenOf(t), Check.seenOf(s), g, input, Check.clustersOf(s), nk, h5)),
         (R.rets_keyed_to(g, input, Check.returnsOf(t), Check.returnsOf(s), Check.clustersOf(t), Check.clustersOf(s), er, ec, h6),
          (R.todo_seen(Run.todoOf(t), Run.todoOf(s), Check.seenOf(s), Check.seenOf(t), nt, h7, R.grows_seen(s, t, gr)),
           (R.bounded_new(Check.seenOf(t), Check.seenOf(s), g, input, nb, h8),
            (R.rets_bounded_to(g, input, Check.returnsOf(t), Check.returnsOf(s), er, h9),
             (R.pops_bounded_to(input, Check.popsOf(t), Check.popsOf(s), ep, h10),
              rki_to(Check.returnsOf(t), Check.returnsOf(s), Check.clustersOf(t), Check.clustersOf(s), er, ec, h12)))))))))

def sinv_adds2(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState, +post: Bool,
  p4: R.AddsB4(g, input, s, t),
  +ec: {Check.clustersOf(t) == Check.clustersOf(s) : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Check.returnsOf(s) : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == Check.popsOf(s) : +List<Gll.Pop>},
  +hp: {post == True{} : Bool},
  p: SInv(g, input, s)) -> StOut(g, input, s, t, post):
  match p4:
    case (+gr, (+st, (+nq, (+nk, (+nt, (+nb, (+ns, ms))))))):
      (sinv_from(g, input, s, t, gr, nk, nt, nb, ec, er, ep, p), (hp, (gr, (st, nq))))

law sinv_adds:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +t: Gll.GState
  for +post: Bool
  for a: R.Adds(g, input, s, t)
  for +hp: {post == True{} : Bool}
  for p: SInv(g, input, s)
  StOut(g, input, s, t, post)

def sinv_adds(g, input, s, t, post, a, hp, p):
  match a:
    case (+b, (+ec, (+er, ep))):
      sinv_adds2(g, input, s, t, post, R.addsb_split(g, input, s, t, b), ec, er, ep, hp, p)

def st_refl(+g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +post: Bool, +hp: {post == True{} : Bool}, p: SInv(g, input, s)) -> StOut(g, input, s, s, post):
  (p, (hp, (R.grows_refl(s), (C.desc_refl(Run.todoOf(s)), R.nq_sub(Check.seenOf(s), Check.seenOf(s), Run.todoOf(s), C.desc_refl(Check.seenOf(s)))))))

# ---- A step ----

def st_step2(+g: +List<Core.Production>, +input: +List<Nat>, +y: Core.Bsr,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +gr: {Run.grows(Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.GState{seen, todo, cs, rs, ps, y <> ys}) == True{} : Bool},
  +hin: {Check.stepIn(y, Gll.GState{seen, todo, cs, rs, ps, y <> ys}) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.GState{seen, todo, cs, rs, ps, y <> ys}, Check.stepIn(y, Gll.GState{seen, todo, cs, rs, ps, y <> ys})):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +t = {Gll.GState{seen, todo, cs, rs, ps, y <> ys} : Gll.GState}
      ((R.returns_grow(rs, g, input, ps, s, t, gr, h3), (h4, (h5, (h6, (h7, (h8, (h9, (h10, h12)))))))),
        (hin, (gr, (C.desc_refl(todo), R.nq_sub(seen, seen, todo, C.desc_refl(seen))))))

def step_pick(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>, +y: Core.Bsr,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +ek: {Core.member(y, ys) == known : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.stepPick(known, y, Gll.GState{seen, todo, cs, rs, ps, ys}), Check.stepIn(y, Gll.stepPick(known, y, Gll.GState{seen, todo, cs, rs, ps, ys}))):
  match known:
    case True{}:
      st_refl(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Core.member(y, ys), ek, p)
    case False{}:
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +t = {Gll.GState{seen, todo, cs, rs, ps, y <> ys} : Gll.GState}
      +gr = Lemma.and_true_intro(Run.subDescs(seen, seen), Bool.and(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, y <> ys)))), C.desc_refl(seen),
        Lemma.and_true_intro(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, y <> ys))), R.key_refl(cs),
          Lemma.and_true_intro(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, y <> ys)), R.ret_refl(rs),
            Lemma.and_true_intro(Run.subPops(ps, ps), Core.allIn(ys, y <> ys), R.pop_refl(ps), C.step_weaken(ys, y, ys, C.step_refl(ys))))))
      +hin = Lemma.or_true_left_intro(Core.bsrEq(y, y), Core.member(y, ys), C.bsr_eq_refl(y))
      st_step2(g, input, y, seen, todo, cs, rs, ps, ys, gr, hin, p)

law step_ok:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +y: Core.Bsr
  for s: Gll.GState
  for p: SInv(g, input, s)
  StOut(g, input, s, Gll.withStep(y, s), Check.stepIn(y, Gll.withStep(y, s)))

def step_ok(g, input, y, s, p):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      step_pick(Core.member(y, ys), g, input, y, seen, todo, cs, rs, ps, ys, {==}, p)

law empty_ok:
  for dot: Nat
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +q: Nat
  for +k: Nat
  for +i: Nat
  for +s: Gll.GState
  for p: SInv(g, input, s)
  StOut(g, input, s, Gll.emptyIf(dot, q, k, i, s), Check.emptyOk(dot, q, k, i, Gll.emptyIf(dot, q, k, i, s)))

def empty_ok(dot, g, input, q, k, i, s, p):
  match dot:
    case 0n:
      step_ok(g, input, Core.Bsr{q, 0n, k, i, i}, s, p)
    case 1n+(+e):
      st_refl(g, input, s, True{}, {==}, p)

# ---- Leaving a cluster ----

def leave_new2(+g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +x: Nat, +kc: Nat, +j: Nat, +t: Gll.GState,
  +kk: {Gll.keyIn(Gll.CKey{x, kc}, cs) == True{} : Bool},
  +bj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool},
  +hit: {Run.retsHit(rs, g, Gll.CKey{x, kc}, j, t) == True{} : Bool},
  +g0: {Run.grows(Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys}, t) == True{} : Bool},
  +st: {Run.subDescs(todo, Run.todoOf(t)) == True{} : Bool},
  +nq: {Run.newQueued(Check.seenOf(t), seen, Run.todoOf(t)) == True{} : Bool},
  +nk: {Run.newKeyed(Check.seenOf(t), seen, g, cs) == True{} : Bool},
  +nt: {Run.newQueued(Run.todoOf(t), todo, Check.seenOf(t)) == True{} : Bool},
  +nb: {Run.newBounded(Check.seenOf(t), seen, g, input) == True{} : Bool},
  +ec: {Check.clustersOf(t) == cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == Gll.Pop{Gll.CKey{x, kc}, j} <> ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(t))):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +key = {Gll.CKey{x, kc} : Gll.CKey}
      +ps2 = {Gll.Pop{key, j} <> ps : +List<Gll.Pop>}
      +s0 = {Gll.GState{seen, todo, cs, rs, ps2, ys} : Gll.GState}
      +gs0 = Lemma.and_true_intro(Run.subDescs(seen, seen), Bool.and(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps2), Core.allIn(ys, ys)))), C.desc_refl(seen),
        Lemma.and_true_intro(Run.subKeys(cs, cs), Bool.and(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps2), Core.allIn(ys, ys))), R.key_refl(cs),
          Lemma.and_true_intro(Run.subRets(rs, rs), Bool.and(Run.subPops(ps, ps2), Core.allIn(ys, ys)), R.ret_refl(rs),
            Lemma.and_true_intro(Run.subPops(ps, ps2), Core.allIn(ys, ys), R.pop_weaken(ps, key, j, ps, R.pop_refl(ps)), C.step_refl(ys)))))
      +gr = R.grows_trans(s, s0, t, gs0, g0)
      +inPop = Lemma.or_true_left_intro(Bool.and(Gll.keyEq(key, key), Nat.is_eq(j, j)), Gll.popIn(key, j, ps), Lemma.and_true_intro(Gll.keyEq(key, key), Nat.is_eq(j, j), R.key_eq_refl(key), Lemma.nat_eq_refl(j)))
      ((R.returns_to(g, input, t, Check.returnsOf(t), rs, Check.popsOf(t), ps2, er, ep, R.rets_after_pop(rs, g, input, ps, x, kc, j, t, hit, R.returns_grow(rs, g, input, ps, s, t, gr, h3))),
        (R.pops_keyed_to(Check.popsOf(t), ps2, Check.clustersOf(t), cs, ep, ec, Lemma.and_true_intro(Gll.keyIn(key, cs), Run.popsKeyed(ps, cs), kk, h4)),
         (R.descs_keyed_to(Check.seenOf(t), g, input, Check.clustersOf(t), cs, ec, R.keyed_new(Check.seenOf(t), seen, g, input, cs, nk, h5)),
          (R.rets_keyed_to(g, input, Check.returnsOf(t), rs, Check.clustersOf(t), cs, er, ec, h6),
           (R.todo_seen(Run.todoOf(t), todo, seen, Check.seenOf(t), nt, h7, R.grows_seen(s, t, gr)),
            (R.bounded_new(Check.seenOf(t), seen, g, input, nb, h8),
             (R.rets_bounded_to(g, input, Check.returnsOf(t), rs, er, h9),
              (R.pops_bounded_to(input, Check.popsOf(t), ps2, ep, Lemma.and_true_intro(Nat.is_le(j, List.length(&2, Nat, input)), Run.popsBounded(ps, input), bj, h10)),
               rki_to(Check.returnsOf(t), rs, Check.clustersOf(t), cs, er, ec, h12))))))))),
       (R.pop_moved(key, j, Check.popsOf(t), ps2, ep, inPop), (gr, (st, nq))))

def leave_new1(+g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +x: Nat, +kc: Nat, +j: Nat, +t: Gll.GState,
  +kk: {Gll.keyIn(Gll.CKey{x, kc}, cs) == True{} : Bool},
  +bj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool},
  +hit: {Run.retsHit(rs, g, Gll.CKey{x, kc}, j, t) == True{} : Bool},
  p4: R.AddsB4(g, input, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys}, t),
  +ec: {Check.clustersOf(t) == cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == Gll.Pop{Gll.CKey{x, kc}, j} <> ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(t))):
  match p4:
    case (+g0, (+st, (+nq, (+nk, (+nt, (+nb, (+ns, ms))))))):
      leave_new2(g, input, seen, todo, cs, rs, ps, ys, x, kc, j, t, kk, bj, hit, g0, st, nq, nk, nt, nb, ec, er, ep, p)

def leave_rk(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +input: +List<Nat>,
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> {Run.retsKeyed(rs, g, cs) == True{} : Bool}:
  match p:
    case (h3, (h4, (h5, (+h6, rest)))):
      h6

def leave_rb(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +input: +List<Nat>,
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> {Run.retsBounded(rs, g, input) == True{} : Bool}:
  match p:
    case (h3, (h4, (h5, (h6, (h7, (h8, (+h9, rest))))))):
      h9

def leave_mid(+g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +x: Nat, +kc: Nat, +j: Nat,
  +kk: {Gll.keyIn(Gll.CKey{x, kc}, cs) == True{} : Bool},
  +bj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool},
  a: R.Adds(g, input, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys}, Gll.resumeAll(rs, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys})) &
    {Run.retsHit(rs, g, Gll.CKey{x, kc}, j, Gll.resumeAll(rs, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys})) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.resumeAll(rs, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys}),
       Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(Gll.resumeAll(rs, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys})))):
  match a:
    case ((+b, (+ec, (+er, ep))), +hit):
      +s0 = {Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys} : Gll.GState}
      +t = Gll.resumeAll(rs, g, Gll.CKey{x, kc}, j, s0)
      leave_new1(g, input, seen, todo, cs, rs, ps, ys, x, kc, j, t, kk, bj, hit, R.addsb_split(g, input, s0, t, b), ec, er, ep, p)

def leave_pick(known: Bool, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>, +x: Nat, +kc: Nat, +j: Nat,
  +ek: {Gll.popIn(Gll.CKey{x, kc}, j, ps) == known : Bool},
  +kk: {Gll.keyIn(Gll.CKey{x, kc}, cs) == True{} : Bool},
  +bj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool},
  +bk: {Nat.is_le(kc, List.length(&2, Nat, input)) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.leavePick(known, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, ps, ys}),
       Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(Gll.leavePick(known, g, Gll.CKey{x, kc}, j, Gll.GState{seen, todo, cs, rs, ps, ys})))):
  match known:
    case True{}:
      st_refl(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.popIn(Gll.CKey{x, kc}, j, ps), ek, p)
    case False{}:
      match p:
        case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
          +s0 = {Gll.GState{seen, todo, cs, rs, Gll.Pop{Gll.CKey{x, kc}, j} <> ps, ys} : Gll.GState}
          leave_mid(g, input, seen, todo, cs, rs, ps, ys, x, kc, j, kk, bj, R.resume_all(rs, g, input, Gll.CKey{x, kc}, j, s0, h6, h9, bj, bk), {(h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, h12)))))))) : SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})})

law leave_ok:
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for key: Gll.CKey
  for +j: Nat
  for s: Gll.GState
  for +kk: {Gll.keyIn(key, Check.clustersOf(s)) == True{} : Bool}
  for +bj: {Nat.is_le(j, List.length(&2, Nat, input)) == True{} : Bool}
  for +bk: {Run.keyBound(key, input) == True{} : Bool}
  for p: SInv(g, input, s)
  StOut(g, input, s, Gll.leave(g, key, j, s), Gll.popIn(key, j, Check.popsOf(Gll.leave(g, key, j, s))))

def leave_ok(g, input, key, j, s, kk, bj, bk, p):
  match key s:
    case Gll.CKey{+x, +kc} Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      leave_pick(Gll.popIn(Gll.CKey{x, kc}, j, ps), g, input, seen, todo, cs, rs, ps, ys, x, kc, j, {==}, kk, bj, bk, p)

# ---- Calling by GLL ----

def cok_to(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +t: Gll.GState, +lg: +List<Lg.Ev>, +a: +List<Gll.CKey>, +b: +List<Gll.CKey>, +e: {a == b : +List<Gll.CKey>},
  +h: {Lg.clustersOk(b, pred, g, input, t, lg) == True{} : Bool}) -> {Lg.clustersOk(a, pred, g, input, t, lg) == True{} : Bool}:
  %Equal.sym(+List<Gll.CKey>, a, b, e) : {Lg.clustersOk(_, pred, g, input, t, lg) == True{} : Bool}
  h

def CallSt(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +t: Gll.GState, +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +lg: +List<Lg.Ev>) -> Type:
  StOut(g, input, s, t, Bool.and(Gll.keyIn(Gll.CKey{x, i}, Check.clustersOf(t)), Check.retIn(Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Check.returnsOf(t)))) &
  {Lg.clustersOk(Check.clustersOf(t), pred, g, input, t, lg) == True{} : Bool}

def call_known3(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +kk: {Gll.keyIn(Gll.CKey{x, i}, cs) == True{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  +hp: {Check.edgePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, t) == True{} : Bool},
  +g0: {Run.grows(Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, t) == True{} : Bool},
  +st: {Run.subDescs(todo, Run.todoOf(t)) == True{} : Bool},
  +nq: {Run.newQueued(Check.seenOf(t), seen, Run.todoOf(t)) == True{} : Bool},
  +nk: {Run.newKeyed(Check.seenOf(t), seen, g, cs) == True{} : Bool},
  +nt: {Run.newQueued(Run.todoOf(t), todo, Check.seenOf(t)) == True{} : Bool},
  +nb: {Run.newBounded(Check.seenOf(t), seen, g, input) == True{} : Bool},
  +ec: {Check.clustersOf(t) == cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, x, i, q, dot, k, lg):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +key = {Gll.CKey{x, i} : Gll.CKey}
      +edge = {Gll.Edge{q, dot, k} : Gll.Edge}
      +rs2 = {Gll.Ret{key, edge} <> rs : +List<Gll.Ret>}
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +s0 = {Gll.GState{seen, todo, cs, rs2, ps, ys} : Gll.GState}
      +gr = R.grows_trans(s, s0, t, R.grows_parts(seen, todo, cs, cs, rs, rs2, ps, ys, R.key_refl(cs), R.ret_weaken(rs, key, edge, rs, R.ret_refl(rs))), g0)
      inv = {(R.returns_to(g, input, t, Check.returnsOf(t), rs2, Check.popsOf(t), ps, er, ep,
          Lemma.and_true_intro(Check.edgePops(ps, g, key, edge, t), Check.allReturns(rs, g, ps, t), hp, R.returns_grow(rs, g, input, ps, s, t, gr, h3))),
        (R.pops_keyed_to(Check.popsOf(t), ps, Check.clustersOf(t), cs, ep, ec, h4),
         (R.descs_keyed_to(Check.seenOf(t), g, input, Check.clustersOf(t), cs, ec, R.keyed_new(Check.seenOf(t), seen, g, input, cs, nk, h5)),
          (R.rets_keyed_to(g, input, Check.returnsOf(t), rs2, Check.clustersOf(t), cs, er, ec, Lemma.and_true_intro(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs), Run.retsKeyed(rs, g, cs), ke, h6)),
           (R.todo_seen(Run.todoOf(t), todo, seen, Check.seenOf(t), nt, h7, R.grows_seen(s, t, gr)),
            (R.bounded_new(Check.seenOf(t), seen, g, input, nb, h8),
             (R.rets_bounded_to(g, input, Check.returnsOf(t), rs2, er, Lemma.and_true_intro(Run.edgeBound(edge, g, input), Run.retsBounded(rs, g, input), be, h9)),
              (R.pops_bounded_to(input, Check.popsOf(t), ps, ep, h10),
               rki_to(Check.returnsOf(t), rs2, Check.clustersOf(t), cs, er, ec, Lemma.and_true_intro(Gll.keyIn(key, cs), LR.retKeysIn(rs, cs), kk, h12)))))))))) : SInv(g, input, t)}
      ((inv, (R.call_post(t, key, edge, cs, rs2, ec, er, kk, R.ret_here(key, edge, rs)), (gr, (st, nq)))),
        cok_to(pred, g, input, t, lg, Check.clustersOf(t), cs, ec, LR.clusters_grow(cs, pred, g, input, s, t, lg, gr, hc)))

def call_new3(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +nkk: {Gll.keyIn(Gll.CKey{x, i}, cs) == False{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  +hs: {Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), t) == True{} : Bool},
  +g0: {Run.grows(Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, t) == True{} : Bool},
  +st: {Run.subDescs(todo, Run.todoOf(t)) == True{} : Bool},
  +nq: {Run.newQueued(Check.seenOf(t), seen, Run.todoOf(t)) == True{} : Bool},
  +nk: {Run.newKeyed(Check.seenOf(t), seen, g, Gll.CKey{x, i} <> cs) == True{} : Bool},
  +nt: {Run.newQueued(Run.todoOf(t), todo, Check.seenOf(t)) == True{} : Bool},
  +nb: {Run.newBounded(Check.seenOf(t), seen, g, input) == True{} : Bool},
  +ec: {Check.clustersOf(t) == Gll.CKey{x, i} <> cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, x, i, q, dot, k, lg):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +key = {Gll.CKey{x, i} : Gll.CKey}
      +edge = {Gll.Edge{q, dot, k} : Gll.Edge}
      +cs2 = {key <> cs : +List<Gll.CKey>}
      +rs2 = {Gll.Ret{key, edge} <> rs : +List<Gll.Ret>}
      +wk = R.key_weaken(cs, key, cs, R.key_refl(cs))
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +s0 = {Gll.GState{seen, todo, cs2, rs2, ps, ys} : Gll.GState}
      +gr = R.grows_trans(s, s0, t, R.grows_parts(seen, todo, cs, cs2, rs, rs2, ps, ys, wk, R.ret_weaken(rs, key, edge, rs, R.ret_refl(rs))), g0)
      +sd = {Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i) : +List<Gll.Desc>}
      inv = {(R.returns_to(g, input, t, Check.returnsOf(t), rs2, Check.popsOf(t), ps, er, ep,
          Lemma.and_true_intro(Check.edgePops(ps, g, key, edge, t), Check.allReturns(rs, g, ps, t), R.pops_miss(ps, g, input, x, i, edge, t, cs, h4, nkk), R.returns_grow(rs, g, input, ps, s, t, gr, h3))),
        (R.pops_keyed_to(Check.popsOf(t), ps, Check.clustersOf(t), cs2, ep, ec, R.pops_keyed_grow(ps, cs, cs2, wk, h4)),
         (R.descs_keyed_to(Check.seenOf(t), g, input, Check.clustersOf(t), cs2, ec, R.keyed_new(Check.seenOf(t), seen, g, input, cs2, nk, R.descs_keyed_grow(seen, g, input, cs, cs2, wk, h5))),
          (R.rets_keyed_to(g, input, Check.returnsOf(t), rs2, Check.clustersOf(t), cs2, er, ec,
            Lemma.and_true_intro(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs2), Run.retsKeyed(rs, g, cs2),
              Lemma.or_true_right_intro(Gll.keyEq(Gll.CKey{Gll.lhsOf(g, q), k}, key), Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs), ke),
              R.rets_keyed_grow(rs, g, input, cs, cs2, wk, h6))),
           (R.todo_seen(Run.todoOf(t), todo, seen, Check.seenOf(t), nt, h7, R.grows_seen(s, t, gr)),
            (R.bounded_new(Check.seenOf(t), seen, g, input, nb, h8),
             (R.rets_bounded_to(g, input, Check.returnsOf(t), rs2, er, Lemma.and_true_intro(Run.edgeBound(edge, g, input), Run.retsBounded(rs, g, input), be, h9)),
              (R.pops_bounded_to(input, Check.popsOf(t), ps, ep, h10),
               rki_to(Check.returnsOf(t), rs2, Check.clustersOf(t), cs2, er, ec,
                 Lemma.and_true_intro(Gll.keyIn(key, cs2), LR.retKeysIn(rs, cs2), R.key_here(key, cs), rki_grow(rs, cs, cs2, wk, h12))))))))))) : SInv(g, input, t)}
      +seedsOk = Lemma.or_true_left_intro(Check.allSeen(sd, t), Lg.splitOk(Lz.onlyOne(sd), x, i, g, t, lg), hs)
      ((inv, (R.call_post(t, key, edge, cs2, rs2, ec, er, R.key_here(key, cs), R.ret_here(key, edge, rs)), (gr, (st, nq)))),
        cok_to(pred, g, input, t, lg, Check.clustersOf(t), cs2, ec,
          Lemma.and_true_intro(Bool.or(Check.allSeen(sd, t), Lg.splitOk(Lz.onlyOne(sd), x, i, g, t, lg)), Lg.clustersOk(cs, pred, g, input, t, lg), seedsOk,
            LR.clusters_grow(cs, pred, g, input, s, t, lg, gr, hc))))

def call_known1(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +kk: {Gll.keyIn(Gll.CKey{x, i}, cs) == True{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  +hp: {Check.edgePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, t) == True{} : Bool},
  p4: R.AddsB4(g, input, Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, t),
  +ec: {Check.clustersOf(t) == cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, x, i, q, dot, k, lg):
  match p4:
    case (+g0, (+st, (+nq, (+nk, (+nt, (+nb, (+ns, ms))))))):
      call_known3(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, t, lg, kk, ke, be, hc, hp, g0, st, nq, nk, nt, nb, ec, er, ep, p)

def call_new1(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +t: Gll.GState, +lg: +List<Lg.Ev>,
  +nkk: {Gll.keyIn(Gll.CKey{x, i}, cs) == False{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  +hs: {Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), t) == True{} : Bool},
  p4: R.AddsB4(g, input, Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, t),
  +ec: {Check.clustersOf(t) == Gll.CKey{x, i} <> cs : +List<Gll.CKey>},
  +er: {Check.returnsOf(t) == Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>},
  +ep: {Check.popsOf(t) == ps : +List<Gll.Pop>},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})) -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, t, x, i, q, dot, k, lg):
  match p4:
    case (+g0, (+st, (+nq, (+nk, (+nt, (+nb, (+ns, ms))))))):
      call_new3(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, t, lg, nkk, ke, be, hc, hs, g0, st, nq, nk, nt, nb, ec, er, ep, p)

def call_known2(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +lg: +List<Lg.Ev>,
  +kk: {Gll.keyIn(Gll.CKey{x, i}, cs) == True{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  a: R.Adds(g, input, Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, Gll.resumePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys})) &
    {Check.edgePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Gll.resumePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys})) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.resumePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}), x, i, q, dot, k, lg):
  match a:
    case ((+b, (+ec, (+er, ep))), +hp):
      +s0 = {Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys} : Gll.GState}
      +t = Gll.resumePops(ps, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, s0)
      call_known1(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, t, lg, kk, ke, be, hc, hp, R.addsb_split(g, input, s0, t, b), ec, er, ep, p)

def call_new2(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +lg: +List<Lg.Ev>,
  +nkk: {Gll.keyIn(Gll.CKey{x, i}, cs) == False{} : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  a: R.Adds(g, input, Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}, Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys})) &
    {Check.allSeen(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys})) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys}), x, i, q, dot, k, lg):
  match a:
    case ((+b, (+ec, (+er, ep))), +hs):
      +s0 = {Gll.GState{seen, todo, Gll.CKey{x, i} <> cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys} : Gll.GState}
      +t = Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), s0)
      call_new1(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, t, lg, nkk, ke, be, hc, hs, R.addsb_split(g, input, s0, t, b), ec, er, ep, p)

def call_pick(known: Bool, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +x: Nat, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +lg: +List<Lg.Ev>,
  +ek: {Gll.keyIn(Gll.CKey{x, i}, cs) == known : Bool},
  +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs) == True{} : Bool},
  +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool},
  +bi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool},
  +hc: {Lg.clustersOk(cs, pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, lg) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> CallSt(pred, g, input, Gll.GState{seen, todo, cs, rs, ps, ys},
       Gll.callPick(known, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), Gll.GState{seen, todo, cs, rs, ps, ys}), x, i, q, dot, k, lg):
  match known:
    case True{}:
      match p:
        case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
          +s0 = {Gll.GState{seen, todo, cs, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys} : Gll.GState}
          call_known2(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, lg, ek, ke, be, hc,
            R.resume_pops(ps, g, input, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, s0, ke, be, h10, bi),
            {(h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, h12)))))))) : SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys})})
    case False{}:
      +cs2 = {Gll.CKey{x, i} <> cs : +List<Gll.CKey>}
      +s0 = {Gll.GState{seen, todo, cs2, Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, dot, k}} <> rs, ps, ys} : Gll.GState}
      call_new2(pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, lg, ek, ke, be, hc,
        R.with_descs(Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i), g, input, s0,
          R.seeds_keyed(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, cs2, {==}, R.key_here(Gll.CKey{x, i}, cs)),
          R.seeds_bounded(g, 0n, g, input, pred, Core.tokAt(input, i), x, i, {==}, bi)), p)

law call_ok:
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +x: Nat
  for +i: Nat
  for +q: Nat
  for +dot: Nat
  for +k: Nat
  for s: Gll.GState
  for +lg: +List<Lg.Ev>
  for +ke: {Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, Check.clustersOf(s)) == True{} : Bool}
  for +be: {Run.edgeBound(Gll.Edge{q, dot, k}, g, input) == True{} : Bool}
  for +bi: {Nat.is_le(i, List.length(&2, Nat, input)) == True{} : Bool}
  for +hc: {Lg.clustersOk(Check.clustersOf(s), pred, g, input, s, lg) == True{} : Bool}
  for p: SInv(g, input, s)
  CallSt(pred, g, input, s, Gll.call(pred, g, input, x, i, Gll.Edge{q, dot, k}, s), x, i, q, dot, k, lg)

def call_ok(pred, g, input, x, i, q, dot, k, s, lg, ke, be, bi, hc, p):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      call_pick(Gll.keyIn(Gll.CKey{x, i}, cs), pred, g, input, seen, todo, cs, rs, ps, ys, x, i, q, dot, k, lg, {==}, ke, be, bi, hc, p)

# ---- Registering the open path (a split) ----

def keysUp(os: +List<Lz.Open>, +cs: +List<Gll.CKey>) -> +List<Gll.CKey>:
  match os:
    case Nil{}:
      cs
    case Con{Lz.Open{+x, +st, e}, rest}:
      keysUp(rest, View.addKey(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs))

def retsUp(os: +List<Lz.Open>, +rs: +List<Gll.Ret>) -> +List<Gll.Ret>:
  match os:
    case Nil{}:
      rs
    case Con{Lz.Open{+x, +st, +e}, rest}:
      retsUp(rest, Gll.Ret{Gll.CKey{x, st}, e} <> rs)

# Every open call's key is no cluster yet.
def freeKeys(os: +List<Lz.Open>, +cs: +List<Gll.CKey>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lz.Open{+x, +st, e}, rest}:
      Bool.and(Bool.not(Gll.keyIn(Gll.CKey{x, st}, cs)), freeKeys(rest, cs))

# Every open call's caller is in cs.
def callersIn(os: +List<Lz.Open>, +g: +List<Core.Production>, +cs: +List<Gll.CKey>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lz.Open{x, st, +e}, rest}:
      Bool.and(Run.keyedEdge(e, g, cs), callersIn(rest, g, cs))

def opensB(os: +List<Lz.Open>, +g: +List<Core.Production>, +input: +List<Nat>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lz.Open{x, st, +e}, rest}:
      Bool.and(Run.edgeBound(e, g, input), opensB(rest, g, input))

def keysAll(os: +List<Lz.Open>, +cs: +List<Gll.CKey>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lz.Open{+x, +st, e}, rest}:
      Bool.and(Gll.keyIn(Gll.CKey{x, st}, cs), keysAll(rest, cs))

def regAll(os: +List<Lz.Open>, +rs: +List<Gll.Ret>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{Lz.Open{+x, +st, +e}, rest}:
      Bool.and(Check.retIn(Gll.CKey{x, st}, e, rs), regAll(rest, rs))

law openup_shape:
  for os: +List<Lz.Open>
  for +seen: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +cs: +List<Gll.CKey>
  for +rs: +List<Gll.Ret>
  for +ps: +List<Gll.Pop>
  for +ys: +List<Core.Bsr>
  {Lz.openUp(os, Gll.GState{seen, todo, cs, rs, ps, ys}) == Gll.GState{seen, todo, keysUp(os, cs), retsUp(os, rs), ps, ys} : Gll.GState}

def openup_shape(os, seen, todo, cs, rs, ps, ys):
  match os:
    case Nil{}:
      {==}
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      openup_shape(rest, seen, todo, View.addKey(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs), Gll.Ret{Gll.CKey{x, st}, e} <> rs, ps, ys)

def addkey_sub(b: Bool, +key: Gll.CKey, +cs: +List<Gll.CKey>) -> {Run.subKeys(cs, View.addKey(b, key, cs)) == True{} : Bool}:
  match b:
    case True{}:
      R.key_refl(cs)
    case False{}:
      R.key_weaken(cs, key, cs, R.key_refl(cs))

def addkey_in(b: Bool, +key: Gll.CKey, +cs: +List<Gll.CKey>, +eb: {Gll.keyIn(key, cs) == b : Bool}) -> {Gll.keyIn(key, View.addKey(b, key, cs)) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      R.key_here(key, cs)

law ku_sub:
  for os: +List<Lz.Open>
  for +cs: +List<Gll.CKey>
  {Run.subKeys(cs, keysUp(os, cs)) == True{} : Bool}

def ku_sub(os, cs):
  match os:
    case Nil{}:
      R.key_refl(cs)
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      +cs1 = {View.addKey(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs) : +List<Gll.CKey>}
      R.key_trans(cs, cs1, keysUp(rest, cs1), addkey_sub(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs), ku_sub(rest, cs1))

law ku_all:
  for os: +List<Lz.Open>
  for +cs: +List<Gll.CKey>
  {keysAll(os, keysUp(os, cs)) == True{} : Bool}

def ku_all(os, cs):
  match os:
    case Nil{}:
      {==}
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      +cs1 = {View.addKey(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs) : +List<Gll.CKey>}
      Lemma.and_true_intro(Gll.keyIn(Gll.CKey{x, st}, keysUp(rest, cs1)), keysAll(rest, keysUp(rest, cs1)),
        R.key_sub(cs1, Gll.CKey{x, st}, keysUp(rest, cs1), addkey_in(Gll.keyIn(Gll.CKey{x, st}, cs), Gll.CKey{x, st}, cs, {==}), ku_sub(rest, cs1)),
        ku_all(rest, cs1))

law ru_sub:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  {Run.subRets(rs, retsUp(os, rs)) == True{} : Bool}

def ru_sub(os, rs):
  match os:
    case Nil{}:
      R.ret_refl(rs)
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      +rs1 = {Gll.Ret{Gll.CKey{x, st}, e} <> rs : +List<Gll.Ret>}
      R.ret_trans(rs, rs1, retsUp(rest, rs1), R.ret_weaken(rs, Gll.CKey{x, st}, e, rs, R.ret_refl(rs)), ru_sub(rest, rs1))

law ru_reg:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  {regAll(os, retsUp(os, rs)) == True{} : Bool}

def ru_reg(os, rs):
  match os:
    case Nil{}:
      {==}
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      +rs1 = {Gll.Ret{Gll.CKey{x, st}, e} <> rs : +List<Gll.Ret>}
      Lemma.and_true_intro(Check.retIn(Gll.CKey{x, st}, e, retsUp(rest, rs1)), regAll(rest, retsUp(rest, rs1)),
        R.ret_sub(rs1, Gll.CKey{x, st}, e, retsUp(rest, rs1), R.ret_here(Gll.CKey{x, st}, e, rs), ru_sub(rest, rs1)),
        ru_reg(rest, rs1))

def not_true_false(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

law ru_returns:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +ps: +List<Gll.Pop>
  for +t: Gll.GState
  for +cs0: +List<Gll.CKey>
  for +pk: {Run.popsKeyed(ps, cs0) == True{} : Bool}
  for +fk: {freeKeys(os, cs0) == True{} : Bool}
  for +h: {Check.allReturns(rs, g, ps, t) == True{} : Bool}
  {Check.allReturns(retsUp(os, rs), g, ps, t) == True{} : Bool}

def ru_returns(os, rs, g, input, ps, t, cs0, pk, fk, h):
  match os:
    case Nil{}:
      h
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      +nk = not_true_false(Gll.keyIn(Gll.CKey{x, st}, cs0), Lemma.and_true_left(Bool.not(Gll.keyIn(Gll.CKey{x, st}, cs0)), freeKeys(rest, cs0), fk))
      ru_returns(rest, Gll.Ret{Gll.CKey{x, st}, e} <> rs, g, input, ps, t, cs0, pk, Lemma.and_true_right_side(Bool.not(Gll.keyIn(Gll.CKey{x, st}, cs0)), freeKeys(rest, cs0), fk),
        Lemma.and_true_intro(Check.edgePops(ps, g, Gll.CKey{x, st}, e, t), Check.allReturns(rs, g, ps, t), R.pops_miss(ps, g, input, x, st, e, t, cs0, pk, nk), h))

law ru_keyed:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for +cs: +List<Gll.CKey>
  for +hk: {callersIn(os, g, cs) == True{} : Bool}
  for +h: {Run.retsKeyed(rs, g, cs) == True{} : Bool}
  {Run.retsKeyed(retsUp(os, rs), g, cs) == True{} : Bool}

def ru_keyed(os, rs, g, cs, hk, h):
  match os:
    case Nil{}:
      h
    case Con{Lz.Open{+x, +st, Gll.Edge{+q, +d, +k}}, +rest}:
      ru_keyed(rest, Gll.Ret{Gll.CKey{x, st}, Gll.Edge{q, d, k}} <> rs, g, cs, Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs), callersIn(rest, g, cs), hk),
        Lemma.and_true_intro(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs), Run.retsKeyed(rs, g, cs), Lemma.and_true_left(Gll.keyIn(Gll.CKey{Gll.lhsOf(g, q), k}, cs), callersIn(rest, g, cs), hk), h))

law ru_bounded:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for +hb: {opensB(os, g, input) == True{} : Bool}
  for +h: {Run.retsBounded(rs, g, input) == True{} : Bool}
  {Run.retsBounded(retsUp(os, rs), g, input) == True{} : Bool}

def ru_bounded(os, rs, g, input, hb, h):
  match os:
    case Nil{}:
      h
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      ru_bounded(rest, Gll.Ret{Gll.CKey{x, st}, e} <> rs, g, input, Lemma.and_true_right_side(Run.edgeBound(e, g, input), opensB(rest, g, input), hb),
        Lemma.and_true_intro(Run.edgeBound(e, g, input), Run.retsBounded(rs, g, input), Lemma.and_true_left(Run.edgeBound(e, g, input), opensB(rest, g, input), hb), h))

law ru_rki:
  for os: +List<Lz.Open>
  for +rs: +List<Gll.Ret>
  for +cs: +List<Gll.CKey>
  for +ka: {keysAll(os, cs) == True{} : Bool}
  for +h: {LR.retKeysIn(rs, cs) == True{} : Bool}
  {LR.retKeysIn(retsUp(os, rs), cs) == True{} : Bool}

def ru_rki(os, rs, cs, ka, h):
  match os:
    case Nil{}:
      h
    case Con{Lz.Open{+x, +st, +e}, +rest}:
      ru_rki(rest, Gll.Ret{Gll.CKey{x, st}, e} <> rs, cs, Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{x, st}, cs), keysAll(rest, cs), ka),
        Lemma.and_true_intro(Gll.keyIn(Gll.CKey{x, st}, cs), LR.retKeysIn(rs, cs), Lemma.and_true_left(Gll.keyIn(Gll.CKey{x, st}, cs), keysAll(rest, cs), ka), h))

def openup_parts(+os: +List<Lz.Open>, +g: +List<Core.Production>, +input: +List<Nat>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +fk: {freeKeys(os, cs) == True{} : Bool},
  +ck: {callersIn(os, g, keysUp(os, cs)) == True{} : Bool},
  +ob: {opensB(os, g, input) == True{} : Bool},
  p: SInv(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}))
  -> StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.GState{seen, todo, keysUp(os, cs), retsUp(os, rs), ps, ys}, Bool.and(keysAll(os, keysUp(os, cs)), regAll(os, retsUp(os, rs)))):
  match p:
    case (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h12)))))))):
      +ku = {keysUp(os, cs) : +List<Gll.CKey>}
      +ru = {retsUp(os, rs) : +List<Gll.Ret>}
      +s = {Gll.GState{seen, todo, cs, rs, ps, ys} : Gll.GState}
      +t = {Gll.GState{seen, todo, ku, ru, ps, ys} : Gll.GState}
      +sk = ku_sub(os, cs)
      +gr = Lemma.and_true_intro(Run.subDescs(seen, seen), Bool.and(Run.subKeys(cs, ku), Bool.and(Run.subRets(rs, ru), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys)))), C.desc_refl(seen),
        Lemma.and_true_intro(Run.subKeys(cs, ku), Bool.and(Run.subRets(rs, ru), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys))), sk,
          Lemma.and_true_intro(Run.subRets(rs, ru), Bool.and(Run.subPops(ps, ps), Core.allIn(ys, ys)), ru_sub(os, rs),
            Lemma.and_true_intro(Run.subPops(ps, ps), Core.allIn(ys, ys), R.pop_refl(ps), C.step_refl(ys)))))
      ((ru_returns(os, rs, g, input, ps, t, cs, h4, fk, R.returns_grow(rs, g, input, ps, s, t, gr, h3)),
        (R.pops_keyed_grow(ps, cs, ku, sk, h4),
         (R.descs_keyed_grow(seen, g, input, cs, ku, sk, h5),
          (ru_keyed(os, rs, g, ku, ck, R.rets_keyed_grow(rs, g, input, cs, ku, sk, h6)),
           (h7, (h8, (ru_bounded(os, rs, g, input, ob, h9), (h10, ru_rki(os, rs, ku, ku_all(os, cs), rki_grow(rs, cs, ku, sk, h12)))))))))),
       (Lemma.and_true_intro(keysAll(os, ku), regAll(os, ru), ku_all(os, cs), ru_reg(os, rs)),
        (gr, (C.desc_refl(todo), R.nq_sub(seen, seen, todo, C.desc_refl(seen))))))

def OpenSt(+os: +List<Lz.Open>, +g: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState) -> Type:
  StOut(g, input, s, Lz.openUp(os, s), Bool.and(keysAll(os, Check.clustersOf(Lz.openUp(os, s))), regAll(os, Check.returnsOf(Lz.openUp(os, s)))))

law openup_ok:
  for +os: +List<Lz.Open>
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for s: Gll.GState
  for +fk: {freeKeys(os, Check.clustersOf(s)) == True{} : Bool}
  for +ck: {callersIn(os, g, keysUp(os, Check.clustersOf(s))) == True{} : Bool}
  for +ob: {opensB(os, g, input) == True{} : Bool}
  for p: SInv(g, input, s)
  OpenSt(os, g, input, s)

def openup_ok(os, g, input, s, fk, ck, ob, p):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      +e = openup_shape(os, seen, todo, cs, rs, ps, ys)
      %Equal.sym(Gll.GState, Lz.openUp(os, Gll.GState{seen, todo, cs, rs, ps, ys}), Gll.GState{seen, todo, keysUp(os, cs), retsUp(os, rs), ps, ys}, e) : StOut(g, input, Gll.GState{seen, todo, cs, rs, ps, ys}, _, Bool.and(keysAll(os, Check.clustersOf(_)), regAll(os, Check.returnsOf(_))))
      openup_parts(os, g, input, seen, todo, cs, rs, ps, ys, fk, ck, ob, p)
