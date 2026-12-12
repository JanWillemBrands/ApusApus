import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./RUN.bend as Run
import ./PROOF_COUNT.bend as C
import ./PROOF_GLL.bend as G

# THE ENGINE WRITES EVERY STEP ONCE: `gll_writes_once`. GLL.bend adds a step without looking
# for it, and no run of the engine, with any predictor and any fuel, writes a step twice.
#
# Every step has a source: the descriptor whose processing wrote it. Step (q, dot, i, k, j)
# comes from descriptor (q, dot - 1, i, k), or (q, 0, i, k) for an empty right side: a token
# step from the descriptor before the token, the empty step from the descriptor of the empty
# right side, and the step after a nonterminal from the descriptor that called it (its return
# edge (q, dot - 1, i) called at k). A descriptor is processed once: it enters the to-do list
# only when it is new, and leaves it for good. So
# - a token, empty or call step is written while its source is processed, and before that no
#   step has that source;
# - a step after a nonterminal is written once per pop and return edge: from a new pop to the
#   return edges there (`resumeAll`), or from a new return edge to the pops there
#   (`resumePops`). A pop is new (`leave` looks first), and a return edge is too: its source is
#   the descriptor being processed.
#
# The invariant, on the state (seen, todo, clusters, returns, pops, steps):
#   todo within seen, without repeats;
#   the source of every step and every return edge processed: seen, and not to do;
#   the pop of every step after a nonterminal among the pops;
#   every return edge's nonterminal is the one at its slot; no two return edges share a source;
#   no pop twice, and no step twice.

# ======== THE INVARIANT ========

def dotSrc(dot: Nat) -> Nat:
  match dot:
    case 0n:
      0n
    case 1n+d:
      d

def srcOf(y: Core.Bsr) -> Gll.Desc:
  match y:
    case Core.Bsr{q, dot, i, k, j}:
      Gll.Desc{q, dotSrc(dot), i, k}

def stepSrcs(ys: +List<Core.Bsr>) -> +List<Gll.Desc>:
  match ys:
    case Nil{}:
      []
    case Con{y, rest}:
      srcOf(y) <> stepSrcs(rest)

def retSrc(r: Gll.Ret) -> Gll.Desc:
  match r:
    case Gll.Ret{Gll.CKey{x, i}, Gll.Edge{q, d, k}}:
      Gll.Desc{q, d, k, i}

def retSrcs(rs: +List<Gll.Ret>) -> +List<Gll.Desc>:
  match rs:
    case Nil{}:
      []
    case Con{r, rest}:
      retSrc(r) <> retSrcs(rest)

# The pop a step after a nonterminal resumed at.
def popAt(item: Maybe<&2, Core.Sym>, +kc: Nat, +j: Nat) -> Maybe<&2, Gll.Pop>:
  match item:
    case Some{Core.Nonterminal{x, need}}:
      Some{Gll.Pop{Gll.CKey{x, kc}, j}}
    case Some{Core.Terminal{t}}:
      None{}
    case None{}:
      None{}

def popOf(+g: +List<Core.Production>, y: Core.Bsr) -> Maybe<&2, Gll.Pop>:
  match y:
    case Core.Bsr{+q, dot, i, +k, +j}:
      match dot:
        case 0n:
          None{}
        case 1n+d:
          popAt(Gll.nthSym(Core.rhsOf(g, q), d), k, j)

def popKnown(m: Maybe<&2, Gll.Pop>, +ps: +List<Gll.Pop>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Gll.Pop{+key, +j}}:
      Gll.popIn(key, j, ps)

def stepsPopped(+g: +List<Core.Production>, ys: +List<Core.Bsr>, +ps: +List<Gll.Pop>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+y, rest}:
      Bool.and(popKnown(popOf(g, y), ps), stepsPopped(g, rest, ps))

def doneIn(+x: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>) -> Bool:
  Bool.and(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, todo)))

def allDone(xs: +List<Gll.Desc>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(doneIn(x, seen, todo), allDone(rest, seen, todo))

def dnodup(xs: +List<Gll.Desc>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Bool.and(Bool.not(Gll.descIn(x, rest)), dnodup(rest))

def pnodup(ps: +List<Gll.Pop>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Gll.Pop{+key, +j}, +rest}:
      Bool.and(Bool.not(Gll.popIn(key, j, rest)), pnodup(rest))

def isNT(item: Maybe<&2, Core.Sym>, +x: Nat) -> Bool:
  match item:
    case Some{Core.Nonterminal{y, need}}:
      Nat.is_eq(x, y)
    case Some{Core.Terminal{t}}:
      False{}
    case None{}:
      False{}

def retsWf(+g: +List<Core.Production>, rs: +List<Gll.Ret>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Gll.Ret{Gll.CKey{+x, i}, Gll.Edge{+q, +d, k}}, rest}:
      Bool.and(isNT(Gll.nthSym(Core.rhsOf(g, q), d), x), retsWf(g, rest))

def inv(+g: +List<Core.Production>, s: Gll.GState) -> Bool:
  match s:
    case Gll.GState{+seen, +todo, cs, +rs, +ps, +ys}:
      Bool.and(Run.subDescs(todo, seen), Bool.and(dnodup(todo),
      Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps),
      Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs),
      Bool.and(pnodup(ps), Core.once(ys)))))))))

# ======== BOOL AND EQUALITY ========

def not_true(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.false_is_not_true(h))
    case False{}:
      {==}

def not_false(b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, Lemma.true_is_not_false(h))
    case False{}:
      {==}

def or_false_left(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Lemma.true_is_not_false(h))
    case False{}:
      {==}

def or_false_right(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, Lemma.true_is_not_false(h))
    case False{}:
      h

def or_false_intro(a: Bool, -b: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Bool.or(True{}, b) == False{} : Bool}, Lemma.true_is_not_false(ha))
    case False{}:
      hb

def desc_eq_symm(a: Gll.Desc, b: Gll.Desc) -> {Gll.descEq(a, b) == Gll.descEq(b, a) : Bool}:
  match a b:
    case Gll.Desc{+q1, +d1, +k1, +i1} Gll.Desc{+q2, +d2, +k2, +i2}:
      +eq = Lemma.nat_eq_symm(q1, q2)
      +ed = Lemma.nat_eq_symm(d1, d2)
      +ek = Lemma.nat_eq_symm(k1, k2)
      +ei = Lemma.nat_eq_symm(i1, i2)
      %eq : {Gll.descEq(Gll.Desc{q1, d1, k1, i1}, Gll.Desc{q2, d2, k2, i2}) == Bool.and(_, Bool.and(Nat.is_eq(d2, d1), Bool.and(Nat.is_eq(k2, k1), Nat.is_eq(i2, i1)))) : Bool}
      %ed : {Gll.descEq(Gll.Desc{q1, d1, k1, i1}, Gll.Desc{q2, d2, k2, i2}) == Bool.and(Nat.is_eq(q1, q2), Bool.and(_, Bool.and(Nat.is_eq(k2, k1), Nat.is_eq(i2, i1)))) : Bool}
      %ek : {Gll.descEq(Gll.Desc{q1, d1, k1, i1}, Gll.Desc{q2, d2, k2, i2}) == Bool.and(Nat.is_eq(q1, q2), Bool.and(Nat.is_eq(d1, d2), Bool.and(_, Nat.is_eq(i2, i1)))) : Bool}
      %ei : {Gll.descEq(Gll.Desc{q1, d1, k1, i1}, Gll.Desc{q2, d2, k2, i2}) == Bool.and(Nat.is_eq(q1, q2), Bool.and(Nat.is_eq(d1, d2), Bool.and(Nat.is_eq(k1, k2), _))) : Bool}
      {==}

def in_by(+x: Gll.Desc, +d: Gll.Desc, +xs: +List<Gll.Desc>, +eq: {x == d : Gll.Desc},
  +hx: {Gll.descIn(x, xs) == True{} : Bool}) -> {Gll.descIn(d, xs) == True{} : Bool}:
  %eq : {Gll.descIn(_, xs) == True{} : Bool}
  hx

def true_false(+a: Bool, +h1: {a == True{} : Bool}, +h2: {a == False{} : Bool}) -> Empty:
  Lemma.true_is_not_false(Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, h1), h2))

# x is in a list d is not in: x is not d.
def ne_pick(b: Bool, +x: Gll.Desc, +d: Gll.Desc, +xs: +List<Gll.Desc>, +e: {Gll.descEq(x, d) == b : Bool},
  +hx: {Gll.descIn(x, xs) == True{} : Bool}, +hd: {Gll.descIn(d, xs) == False{} : Bool}) -> {Gll.descEq(x, d) == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Gll.descEq(x, d) == False{} : Bool}, true_false(Gll.descIn(d, xs), in_by(x, d, xs, G.desc_eq_sound(x, d, e), hx), hd))
    case False{}:
      e

def ne_of_in(+x: Gll.Desc, +d: Gll.Desc, +xs: +List<Gll.Desc>,
  +hx: {Gll.descIn(x, xs) == True{} : Bool}, +hd: {Gll.descIn(d, xs) == False{} : Bool}) -> {Gll.descEq(x, d) == False{} : Bool}:
  ne_pick(Gll.descEq(x, d), x, d, xs, {==}, hx, hd)

# ======== THE INVARIANT'S PARTS ========

def Parts(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>) -> Type:
  {Run.subDescs(todo, seen) == True{} : Bool} &
  {dnodup(todo) == True{} : Bool} &
  {allDone(stepSrcs(ys), seen, todo) == True{} : Bool} &
  {stepsPopped(g, ys, ps) == True{} : Bool} &
  {allDone(retSrcs(rs), seen, todo) == True{} : Bool} &
  {dnodup(retSrcs(rs)) == True{} : Bool} &
  {retsWf(g, rs) == True{} : Bool} &
  {pnodup(ps) == True{} : Bool} &
  {Core.once(ys) == True{} : Bool}

def inv_split(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +h: {inv(g, Gll.GState{seen, todo, cs, rs, ps, ys}) == True{} : Bool}) -> Parts(g, seen, todo, rs, ps, ys):
  +h1 = Lemma.and_true_left(Run.subDescs(todo, seen), Bool.and(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))))), h)
  +r1 = Lemma.and_true_right_side(Run.subDescs(todo, seen), Bool.and(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))))), h)
  +h2 = Lemma.and_true_left(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))))), r1)
  +r2 = Lemma.and_true_right_side(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))))), r1)
  +h3 = Lemma.and_true_left(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))), r2)
  +r3 = Lemma.and_true_right_side(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))), r2)
  +h4 = Lemma.and_true_left(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))), r3)
  +r4 = Lemma.and_true_right_side(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))), r3)
  +h5 = Lemma.and_true_left(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))), r4)
  +r5 = Lemma.and_true_right_side(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))), r4)
  +h6 = Lemma.and_true_left(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))), r5)
  +r6 = Lemma.and_true_right_side(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))), r5)
  +h7 = Lemma.and_true_left(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)), r6)
  +r7 = Lemma.and_true_right_side(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)), r6)
  +h8 = Lemma.and_true_left(pnodup(ps), Core.once(ys), r7)
  +r8 = Lemma.and_true_right_side(pnodup(ps), Core.once(ys), r7)
  (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, r8))))))))

def inv_join(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, todo, rs, ps, ys)) -> {inv(g, Gll.GState{seen, todo, cs, rs, ps, ys}) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
      Lemma.and_true_intro(Run.subDescs(todo, seen), Bool.and(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))))), h1,
        Lemma.and_true_intro(dnodup(todo), Bool.and(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))))), h2,
        Lemma.and_true_intro(allDone(stepSrcs(ys), seen, todo), Bool.and(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))))), h3,
        Lemma.and_true_intro(stepsPopped(g, ys, ps), Bool.and(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))))), h4,
        Lemma.and_true_intro(allDone(retSrcs(rs), seen, todo), Bool.and(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)))), h5,
        Lemma.and_true_intro(dnodup(retSrcs(rs)), Bool.and(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys))), h6,
        Lemma.and_true_intro(retsWf(g, rs), Bool.and(pnodup(ps), Core.once(ys)), h7,
        Lemma.and_true_intro(pnodup(ps), Core.once(ys), h8,
        h9))))))))

# ======== PROCESSED DESCRIPTORS ========

# A new descriptor (not seen) leaves every processed one processed.
law done_keep:
  for +x: Gll.Desc
  for +d: Gll.Desc
  for +seen: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +h: {doneIn(x, seen, todo) == True{} : Bool}
  for +hn: {Gll.descIn(d, seen) == False{} : Bool}
  {doneIn(x, d <> seen, d <> todo) == True{} : Bool}

def done_keep(x, d, seen, todo, h, hn):
  +hs = Lemma.and_true_left(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, todo)), h)
  +ht = not_true(Gll.descIn(x, todo), Lemma.and_true_right_side(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, todo)), h))
  Lemma.and_true_intro(Gll.descIn(x, d <> seen), Bool.not(Gll.descIn(x, d <> todo)),
    Lemma.or_true_right_intro(Gll.descEq(x, d), Gll.descIn(x, seen), hs),
    not_false(Gll.descIn(x, d <> todo), or_false_intro(Gll.descEq(x, d), Gll.descIn(x, todo), ne_of_in(x, d, seen, hs, hn), ht)))

law all_done_keep:
  for xs: +List<Gll.Desc>
  for +d: Gll.Desc
  for +seen: +List<Gll.Desc>
  for +todo: +List<Gll.Desc>
  for +h: {allDone(xs, seen, todo) == True{} : Bool}
  for +hn: {Gll.descIn(d, seen) == False{} : Bool}
  {allDone(xs, d <> seen, d <> todo) == True{} : Bool}

def all_done_keep(xs, d, seen, todo, h, hn):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(doneIn(x, d <> seen, d <> todo), allDone(rest, d <> seen, d <> todo),
        done_keep(x, d, seen, todo, Lemma.and_true_left(doneIn(x, seen, todo), allDone(rest, seen, todo), h), hn),
        all_done_keep(rest, d, seen, todo, Lemma.and_true_right_side(doneIn(x, seen, todo), allDone(rest, seen, todo), h), hn))

# Taking the head d off the to-do list: what was processed still is, and is not d.
def done_parts(+x: Gll.Desc, +d: Gll.Desc, +seen: +List<Gll.Desc>, +rest: +List<Gll.Desc>,
  +h: {doneIn(x, seen, d <> rest) == True{} : Bool}) -> {Gll.descIn(x, d <> rest) == False{} : Bool}:
  not_true(Gll.descIn(x, d <> rest), Lemma.and_true_right_side(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, d <> rest)), h))

law done_tail:
  for +x: Gll.Desc
  for +d: Gll.Desc
  for +seen: +List<Gll.Desc>
  for +rest: +List<Gll.Desc>
  for +h: {doneIn(x, seen, d <> rest) == True{} : Bool}
  {doneIn(x, seen, rest) == True{} : Bool}

def done_tail(x, d, seen, rest, h):
  Lemma.and_true_intro(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, rest)),
    Lemma.and_true_left(Gll.descIn(x, seen), Bool.not(Gll.descIn(x, d <> rest)), h),
    not_false(Gll.descIn(x, rest), or_false_right(Gll.descEq(x, d), Gll.descIn(x, rest), done_parts(x, d, seen, rest, h))))

law all_done_tail:
  for xs: +List<Gll.Desc>
  for +d: Gll.Desc
  for +seen: +List<Gll.Desc>
  for +rest: +List<Gll.Desc>
  for +h: {allDone(xs, seen, d <> rest) == True{} : Bool}
  {allDone(xs, seen, rest) == True{} : Bool}

def all_done_tail(xs, d, seen, rest, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      Lemma.and_true_intro(doneIn(x, seen, rest), allDone(xr, seen, rest),
        done_tail(x, d, seen, rest, Lemma.and_true_left(doneIn(x, seen, d <> rest), allDone(xr, seen, d <> rest), h)),
        all_done_tail(xr, d, seen, rest, Lemma.and_true_right_side(doneIn(x, seen, d <> rest), allDone(xr, seen, d <> rest), h)))

# The descriptor at the head of the to-do list is no processed one.
law all_done_head:
  for xs: +List<Gll.Desc>
  for +d: Gll.Desc
  for +seen: +List<Gll.Desc>
  for +rest: +List<Gll.Desc>
  for +h: {allDone(xs, seen, d <> rest) == True{} : Bool}
  {Gll.descIn(d, xs) == False{} : Bool}

def all_done_head(xs, d, seen, rest, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      +ne = or_false_left(Gll.descEq(x, d), Gll.descIn(x, rest), done_parts(x, d, seen, rest, Lemma.and_true_left(doneIn(x, seen, d <> rest), allDone(xr, seen, d <> rest), h)))
      +sy = desc_eq_symm(x, d)
      %sy : {Bool.or(_, Gll.descIn(d, xr)) == False{} : Bool}
      or_false_intro(Gll.descEq(x, d), Gll.descIn(d, xr), ne,
        all_done_head(xr, d, seen, rest, Lemma.and_true_right_side(doneIn(x, seen, d <> rest), allDone(xr, seen, d <> rest), h)))

# A descriptor that is not seen is not to do.
law sub_not_in:
  for todo: +List<Gll.Desc>
  for +seen: +List<Gll.Desc>
  for +d: Gll.Desc
  for +h: {Run.subDescs(todo, seen) == True{} : Bool}
  for +hn: {Gll.descIn(d, seen) == False{} : Bool}
  {Gll.descIn(d, todo) == False{} : Bool}

def sub_not_in(todo, seen, d, h, hn):
  match todo:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +ne = ne_of_in(t, d, seen, Lemma.and_true_left(Gll.descIn(t, seen), Run.subDescs(rest, seen), h), hn)
      +sy = desc_eq_symm(t, d)
      %sy : {Bool.or(_, Gll.descIn(d, rest)) == False{} : Bool}
      or_false_intro(Gll.descEq(t, d), Gll.descIn(d, rest), ne,
        sub_not_in(rest, seen, d, Lemma.and_true_right_side(Gll.descIn(t, seen), Run.subDescs(rest, seen), h), hn))

# ======== A DESCRIPTOR ========

def desc_new(+g: +List<Core.Production>, +d: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +hn: {Gll.descIn(d, seen) == False{} : Bool},
  p: Parts(g, seen, todo, rs, ps, ys)) -> {inv(g, Gll.GState{d <> seen, d <> todo, cs, rs, ps, ys}) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
      +s1 = Lemma.and_true_intro(Gll.descIn(d, d <> seen), Run.subDescs(todo, d <> seen),
        Lemma.or_true_left_intro(Gll.descEq(d, d), Gll.descIn(d, seen), C.desc_eq_refl(d)), C.desc_weaken(todo, d, seen, h1))
      +s2 = Lemma.and_true_intro(Bool.not(Gll.descIn(d, todo)), dnodup(todo), not_false(Gll.descIn(d, todo), sub_not_in(todo, seen, d, h1, hn)), h2)
      inv_join(g, d <> seen, d <> todo, cs, rs, ps, ys, (s1, (s2, (all_done_keep(stepSrcs(ys), d, seen, todo, h3, hn), (h4,
        (all_done_keep(retSrcs(rs), d, seen, todo, h5, hn), (h6, (h7, (h8, h9)))))))))

# Adding a descriptor keeps the invariant, every list of processed descriptors processed, and
# the return edges, pops and steps.
def AfterDesc(+g: +List<Core.Production>, +xs: +List<Gll.Desc>, +s: Gll.GState, +t: Gll.GState) -> Type:
  {inv(g, t) == True{} : Bool} & {allDone(xs, Check.seenOf(t), Run.todoOf(t)) == True{} : Bool} &
  {Check.returnsOf(t) == Check.returnsOf(s) : +List<Gll.Ret>} & {Check.popsOf(t) == Check.popsOf(s) : +List<Gll.Pop>} &
  {Check.stepsOf(t) == Check.stepsOf(s) : +List<Core.Bsr>}

def desc_pick_once(b: Bool, +g: +List<Core.Production>, +xs: +List<Gll.Desc>, +d: Gll.Desc, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +e: {Gll.descIn(d, seen) == b : Bool},
  +h: {inv(g, Gll.GState{seen, todo, cs, rs, ps, ys}) == True{} : Bool},
  +hx: {allDone(xs, seen, todo) == True{} : Bool})
  -> AfterDesc(g, xs, Gll.GState{seen, todo, cs, rs, ps, ys}, Gll.descPick(b, d, Gll.GState{seen, todo, cs, rs, ps, ys})):
  match b:
    case True{}:
      (h, (hx, ({==}, ({==}, {==}))))
    case False{}:
      (desc_new(g, d, seen, todo, cs, rs, ps, ys, e, inv_split(g, seen, todo, cs, rs, ps, ys, h)), (all_done_keep(xs, d, seen, todo, hx, e), ({==}, ({==}, {==}))))

law with_desc_once:
  for +g: +List<Core.Production>
  for +xs: +List<Gll.Desc>
  for +d: Gll.Desc
  for s: Gll.GState
  for +h: {inv(g, s) == True{} : Bool}
  for +hx: {allDone(xs, Check.seenOf(s), Run.todoOf(s)) == True{} : Bool}
  AfterDesc(g, xs, s, Gll.withDesc(d, s))

def with_desc_once(g, xs, d, s, h, hx):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      desc_pick_once(Gll.descIn(d, seen), g, xs, d, seen, todo, cs, rs, ps, ys, {==}, h, hx)

def after_trans(+g: +List<Core.Production>, +xs: +List<Gll.Desc>, +s: Gll.GState, +s1: Gll.GState, +t: Gll.GState,
  a1: AfterDesc(g, xs, s, s1), a2: AfterDesc(g, xs, s1, t)) -> AfterDesc(g, xs, s, t):
  match a1:
    case (h1, (x1, (+r1, (+p1, y1)))):
      match a2:
        case (h2, (x2, (+r2, (+p2, y2)))):
          (h2, (x2, (Equal.trans(+List<Gll.Ret>, Check.returnsOf(t), Check.returnsOf(s1), Check.returnsOf(s), r2, r1),
            (Equal.trans(+List<Gll.Pop>, Check.popsOf(t), Check.popsOf(s1), Check.popsOf(s), p2, p1),
             Equal.trans(+List<Core.Bsr>, Check.stepsOf(t), Check.stepsOf(s1), Check.stepsOf(s), y2, y1)))))

def after_facts(+g: +List<Core.Production>, +xs: +List<Gll.Desc>, +s: Gll.GState, +t: Gll.GState,
  a: AfterDesc(g, xs, s, t)) -> {Bool.and(inv(g, t), allDone(xs, Check.seenOf(t), Run.todoOf(t))) == True{} : Bool}:
  match a:
    case (+h, (+x, rest)):
      Lemma.and_true_intro(inv(g, t), allDone(xs, Check.seenOf(t), Run.todoOf(t)), h, x)

law with_descs_once:
  for ds: +List<Gll.Desc>
  for +g: +List<Core.Production>
  for +xs: +List<Gll.Desc>
  for +s: Gll.GState
  for +h: {inv(g, s) == True{} : Bool}
  for +hx: {allDone(xs, Check.seenOf(s), Run.todoOf(s)) == True{} : Bool}
  AfterDesc(g, xs, s, Gll.withDescs(ds, s))

def with_descs_once(ds, g, xs, s, h, hx):
  match ds:
    case Nil{}:
      (h, (hx, ({==}, ({==}, {==}))))
    case Con{+d, +rest}:
      +s1 = Gll.withDesc(d, s)
      +f = after_facts(g, xs, s, s1, with_desc_once(g, xs, d, s, h, hx))
      after_trans(g, xs, s, s1, Gll.withDescs(rest, s1), with_desc_once(g, xs, d, s, h, hx),
        with_descs_once(rest, g, xs, s1, Lemma.and_true_left(inv(g, s1), allDone(xs, Check.seenOf(s1), Run.todoOf(s1)), f),
          Lemma.and_true_right_side(inv(g, s1), allDone(xs, Check.seenOf(s1), Run.todoOf(s1)), f)))

# ======== A STEP ========

def src_pick(+y: Core.Bsr, +z: Core.Bsr, +zs: +List<Core.Bsr>,
  cases: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, zs) == True{} : Bool}>,
  later: {Core.member(y, zs) == True{} : Bool} -> {Gll.descIn(srcOf(y), stepSrcs(zs)) == True{} : Bool})
  -> {Gll.descIn(srcOf(y), stepSrcs(z <> zs)) == True{} : Bool}:
  match cases:
    case Inl{e}:
      +eq = G.bsr_eq_sound(y, z, e)
      %eq : {Bool.or(Gll.descEq(srcOf(y), srcOf(_)), Gll.descIn(srcOf(y), stepSrcs(zs))) == True{} : Bool}
      Lemma.or_true_left_intro(Gll.descEq(srcOf(y), srcOf(y)), Gll.descIn(srcOf(y), stepSrcs(zs)), C.desc_eq_refl(srcOf(y)))
    case Inr{m}:
      Lemma.or_true_right_intro(Gll.descEq(srcOf(y), srcOf(z)), Gll.descIn(srcOf(y), stepSrcs(zs)), later(m))

# A step in the list has its source among the list's sources.
law member_src:
  for +y: Core.Bsr
  for ys: +List<Core.Bsr>
  for +h: {Core.member(y, ys) == True{} : Bool}
  {Gll.descIn(srcOf(y), stepSrcs(ys)) == True{} : Bool}

def member_src(y, ys, h):
  match ys:
    case Nil{}:
      Empty.absurd({Gll.descIn(srcOf(y), []) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{+z, +zs}:
      src_pick(y, z, zs, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, zs), h), m => member_src(y, zs, m))

def fresh_pick(b: Bool, +y: Core.Bsr, +ys: +List<Core.Bsr>, +e: {Core.member(y, ys) == b : Bool},
  +h: {Gll.descIn(srcOf(y), stepSrcs(ys)) == False{} : Bool}) -> {Core.member(y, ys) == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Core.member(y, ys) == False{} : Bool}, true_false(Gll.descIn(srcOf(y), stepSrcs(ys)), member_src(y, ys, e), h))
    case False{}:
      e

# A step whose source has no step yet is new.
def fresh_by_src(+y: Core.Bsr, +ys: +List<Core.Bsr>, +h: {Gll.descIn(srcOf(y), stepSrcs(ys)) == False{} : Bool}) -> {Core.member(y, ys) == False{} : Bool}:
  fresh_pick(Core.member(y, ys), y, ys, {==}, h)

def step_parts(+g: +List<Core.Production>, +y: Core.Bsr, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, todo, rs, ps, ys),
  +hm: {Core.member(y, ys) == False{} : Bool},
  +hd: {doneIn(srcOf(y), seen, todo) == True{} : Bool},
  +hp: {popKnown(popOf(g, y), ps) == True{} : Bool}) -> {inv(g, Gll.GState{seen, todo, cs, rs, ps, y <> ys}) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
      inv_join(g, seen, todo, cs, rs, ps, y <> ys, (h1, (h2,
        (Lemma.and_true_intro(doneIn(srcOf(y), seen, todo), allDone(stepSrcs(ys), seen, todo), hd, h3),
         (Lemma.and_true_intro(popKnown(popOf(g, y), ps), stepsPopped(g, ys, ps), hp, h4),
          (h5, (h6, (h7, (h8, Lemma.and_true_intro(Bool.not(Core.member(y, ys)), Core.once(ys), not_false(Core.member(y, ys), hm), h9))))))))))

# A new step whose source is processed and whose pop is there keeps the invariant.
law with_step_once:
  for +g: +List<Core.Production>
  for +y: Core.Bsr
  for s: Gll.GState
  for +h: {inv(g, s) == True{} : Bool}
  for +hm: {Core.member(y, Check.stepsOf(s)) == False{} : Bool}
  for +hd: {doneIn(srcOf(y), Check.seenOf(s), Run.todoOf(s)) == True{} : Bool}
  for +hp: {popKnown(popOf(g, y), Check.popsOf(s)) == True{} : Bool}
  {inv(g, Gll.withStep(y, s)) == True{} : Bool}

def with_step_once(g, y, s, h, hm, hd, hp):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      step_parts(g, y, seen, todo, cs, rs, ps, ys, inv_split(g, seen, todo, cs, rs, ps, ys, h), hm, hd, hp)

def step_seen(+y: Core.Bsr, s: Gll.GState) -> {Check.seenOf(Gll.withStep(y, s)) == Check.seenOf(s) : +List<Gll.Desc>}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      {==}

def step_todo(+y: Core.Bsr, s: Gll.GState) -> {Run.todoOf(Gll.withStep(y, s)) == Run.todoOf(s) : +List<Gll.Desc>}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      {==}

def step_pops(+y: Core.Bsr, s: Gll.GState) -> {Check.popsOf(Gll.withStep(y, s)) == Check.popsOf(s) : +List<Gll.Pop>}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      {==}

def step_steps(+y: Core.Bsr, s: Gll.GState) -> {Check.stepsOf(Gll.withStep(y, s)) == y <> Check.stepsOf(s) : +List<Core.Bsr>}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      {==}

# ======== A NEW POP: EVERY RETURN EDGE ONCE ========

def popIs(m: Maybe<&2, Gll.Pop>, +key: Gll.CKey, +j: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Gll.Pop{k2, j2}}:
      Bool.and(Gll.keyEq(key, k2), Nat.is_eq(j, j2))

# While the pop (key, j) resumes the return edges l: no step at that pop has the source of one
# of them.
def loopA(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, ys: +List<Core.Bsr>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+y, rest}:
      Bool.and(Bool.or(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(l)))), loopA(g, key, j, l, rest))

def nextA(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, +t: Gll.GState) -> Bool:
  Bool.and(inv(g, t), Bool.and(Gll.popIn(key, j, Check.popsOf(t)), Bool.and(allDone(retSrcs(l), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, l, Check.stepsOf(t)))))

def or_not_or(a: Bool, +b: Bool, +c: Bool, +h: {Bool.or(a, Bool.not(Bool.or(b, c))) == True{} : Bool}) -> {Bool.or(a, Bool.not(c)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      not_false(c, or_false_right(b, c, not_true(Bool.or(b, c), h)))

def or_not_not(a: Bool, b: Bool, +h: {Bool.or(Bool.not(a), Bool.not(b)) == True{} : Bool}, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> Empty:
  match a:
    case True{}:
      match b:
        case True{}:
          Lemma.false_is_not_true(h)
        case False{}:
          Lemma.false_is_not_true(hb)
    case False{}:
      Lemma.false_is_not_true(ha)

law loopa_tail:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +r: Gll.Ret
  for +rest: +List<Gll.Ret>
  for ys: +List<Core.Bsr>
  for +h: {loopA(g, key, j, r <> rest, ys) == True{} : Bool}
  {loopA(g, key, j, rest, ys) == True{} : Bool}

def loopa_tail(g, key, j, r, rest, ys, h):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yr}:
      +P = {Bool.not(popIs(popOf(g, y), key, j)) : Bool}
      +A = {Bool.or(P, Bool.not(Gll.descIn(srcOf(y), retSrcs(r <> rest)))) : Bool}
      Lemma.and_true_intro(Bool.or(P, Bool.not(Gll.descIn(srcOf(y), retSrcs(rest)))), loopA(g, key, j, rest, yr),
        or_not_or(P, Gll.descEq(srcOf(y), retSrc(r)), Gll.descIn(srcOf(y), retSrcs(rest)), Lemma.and_true_left(A, loopA(g, key, j, r <> rest, yr), h)),
        loopa_tail(g, key, j, r, rest, yr, Lemma.and_true_right_side(A, loopA(g, key, j, r <> rest, yr), h)))

def pop_in_by(+key: Gll.CKey, +j: Nat, +k2: Gll.CKey, +j2: Nat, +ps: +List<Gll.Pop>, +ek: {key == k2 : Gll.CKey}, +ej: {j == j2 : Nat},
  +hk: {Gll.popIn(k2, j2, ps) == True{} : Bool}) -> {Gll.popIn(key, j, ps) == True{} : Bool}:
  %Equal.sym(Gll.CKey, key, k2, ek) : {Gll.popIn(_, j, ps) == True{} : Bool}
  %Equal.sym(Nat, j, j2, ej) : {Gll.popIn(k2, _, ps) == True{} : Bool}
  hk

def is_pick(b: Bool, +key: Gll.CKey, +j: Nat, +k2: Gll.CKey, +j2: Nat, +ps: +List<Gll.Pop>,
  +e: {Bool.and(Gll.keyEq(key, k2), Nat.is_eq(j, j2)) == b : Bool},
  +hk: {Gll.popIn(k2, j2, ps) == True{} : Bool}, +hn: {Gll.popIn(key, j, ps) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +ek = G.key_eq_sound(key, k2, Lemma.and_true_left(Gll.keyEq(key, k2), Nat.is_eq(j, j2), e))
      +ej = Lemma.nat_eq_sound(j, j2, Lemma.and_true_right_side(Gll.keyEq(key, k2), Nat.is_eq(j, j2), e))
      Empty.absurd({True{} == False{} : Bool}, true_false(Gll.popIn(key, j, ps), pop_in_by(key, j, k2, j2, ps, ek, ej, hk), hn))
    case False{}:
      {==}

def known_not_is(m: Maybe<&2, Gll.Pop>, +key: Gll.CKey, +j: Nat, +ps: +List<Gll.Pop>,
  +hk: {popKnown(m, ps) == True{} : Bool}, +hn: {Gll.popIn(key, j, ps) == False{} : Bool}) -> {popIs(m, key, j) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Gll.Pop{+k2, +j2}}:
      is_pick(Bool.and(Gll.keyEq(key, k2), Nat.is_eq(j, j2)), key, j, k2, j2, ps, {==}, hk, hn)

# Before a new pop: no step is at it.
law loopa_init:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +l: +List<Gll.Ret>
  for ys: +List<Core.Bsr>
  for +ps: +List<Gll.Pop>
  for +h: {stepsPopped(g, ys, ps) == True{} : Bool}
  for +hn: {Gll.popIn(key, j, ps) == False{} : Bool}
  {loopA(g, key, j, l, ys) == True{} : Bool}

def loopa_init(g, key, j, l, ys, ps, h, hn):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yr}:
      +K = {popKnown(popOf(g, y), ps) : Bool}
      Lemma.and_true_intro(Bool.or(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(l)))), loopA(g, key, j, l, yr),
        Lemma.or_true_left_intro(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(l))),
          not_false(popIs(popOf(g, y), key, j), known_not_is(popOf(g, y), key, j, ps, Lemma.and_true_left(K, stepsPopped(g, yr, ps), h), hn))),
        loopa_init(g, key, j, l, yr, ps, Lemma.and_true_right_side(K, stepsPopped(g, yr, ps), h), hn))

def known_weaken(m: Maybe<&2, Gll.Pop>, +key: Gll.CKey, +j: Nat, +ps: +List<Gll.Pop>,
  +h: {popKnown(m, ps) == True{} : Bool}) -> {popKnown(m, Gll.Pop{key, j} <> ps) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Gll.Pop{+k2, +j2}}:
      Lemma.or_true_right_intro(Bool.and(Gll.keyEq(k2, key), Nat.is_eq(j2, j)), Gll.popIn(k2, j2, ps), h)

law popped_weaken:
  for +g: +List<Core.Production>
  for ys: +List<Core.Bsr>
  for +key: Gll.CKey
  for +j: Nat
  for +ps: +List<Gll.Pop>
  for +h: {stepsPopped(g, ys, ps) == True{} : Bool}
  {stepsPopped(g, ys, Gll.Pop{key, j} <> ps) == True{} : Bool}

def popped_weaken(g, ys, key, j, ps, h):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yr}:
      +K = {popKnown(popOf(g, y), ps) : Bool}
      Lemma.and_true_intro(popKnown(popOf(g, y), Gll.Pop{key, j} <> ps), stepsPopped(g, yr, Gll.Pop{key, j} <> ps),
        known_weaken(popOf(g, y), key, j, ps, Lemma.and_true_left(K, stepsPopped(g, yr, ps), h)),
        popped_weaken(g, yr, key, j, ps, Lemma.and_true_right_side(K, stepsPopped(g, yr, ps), h)))

def EntryA(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, +y: Core.Bsr) -> Data:
  {Bool.or(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(l)))) == True{} : Bool}

def entry_a_by(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, +y: Core.Bsr, +z: Core.Bsr, +eq: {y == z : Core.Bsr},
  +hz: EntryA(g, key, j, l, z)) -> EntryA(g, key, j, l, y):
  %Equal.sym(Core.Bsr, y, z, eq) : {Bool.or(Bool.not(popIs(popOf(g, _), key, j)), Bool.not(Gll.descIn(srcOf(_), retSrcs(l)))) == True{} : Bool}
  hz

def member_a_pick(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, +y: Core.Bsr, +z: Core.Bsr, +zs: +List<Core.Bsr>,
  cases: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, zs) == True{} : Bool}>,
  +h: {loopA(g, key, j, l, z <> zs) == True{} : Bool},
  later: {Core.member(y, zs) == True{} : Bool} -> EntryA(g, key, j, l, y)) -> EntryA(g, key, j, l, y):
  match cases:
    case Inl{e}:
      +A = {Bool.or(Bool.not(popIs(popOf(g, z), key, j)), Bool.not(Gll.descIn(srcOf(z), retSrcs(l)))) : Bool}
      entry_a_by(g, key, j, l, y, z, G.bsr_eq_sound(y, z, e), Lemma.and_true_left(A, loopA(g, key, j, l, zs), h))
    case Inr{m}:
      later(m)

# A step in the list keeps the loop's condition.
law member_a:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +l: +List<Gll.Ret>
  for +y: Core.Bsr
  for ys: +List<Core.Bsr>
  for +h: {loopA(g, key, j, l, ys) == True{} : Bool}
  for +hm: {Core.member(y, ys) == True{} : Bool}
  EntryA(g, key, j, l, y)

def member_a(g, key, j, l, y, ys, h, hm):
  match ys:
    case Nil{}:
      Empty.absurd(EntryA(g, key, j, l, y), Lemma.false_is_not_true(hm))
    case Con{+z, +zs}:
      +A = {Bool.or(Bool.not(popIs(popOf(g, z), key, j)), Bool.not(Gll.descIn(srcOf(z), retSrcs(l)))) : Bool}
      member_a_pick(g, key, j, l, y, z, zs, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, zs), hm), h,
        m => member_a(g, key, j, l, y, zs, Lemma.and_true_right_side(A, loopA(g, key, j, l, zs), h), m))

def nat_eq_by(+x: Nat, +x2: Nat, +y: Nat, +hx: {Nat.is_eq(x, x2) == True{} : Bool}, +hy: {Nat.is_eq(x2, y) == True{} : Bool}) -> {Nat.is_eq(x, y) == True{} : Bool}:
  %Lemma.nat_eq_sound(x2, y, hy) : {Nat.is_eq(x, _) == True{} : Bool}
  hx

# A return edge's nonterminal is the one at its slot: the step it resumes is at the pop.
def wf_popis(item: Maybe<&2, Core.Sym>, +x: Nat, +x2: Nat, +kc: Nat, +j: Nat,
  +hw: {isNT(item, x2) == True{} : Bool}, +hx: {Nat.is_eq(x, x2) == True{} : Bool})
  -> {popIs(popAt(item, kc, j), Gll.CKey{x, kc}, j) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+y, need}}:
      Lemma.and_true_intro(Gll.keyEq(Gll.CKey{x, kc}, Gll.CKey{y, kc}), Nat.is_eq(j, j),
        Lemma.and_true_intro(Nat.is_eq(x, y), Nat.is_eq(kc, kc), nat_eq_by(x, x2, y, hx, hw), Lemma.nat_eq_refl(kc)), Lemma.nat_eq_refl(j))
    case Some{Core.Terminal{t}}:
      Empty.absurd({popIs(None{}, Gll.CKey{x, kc}, j) == True{} : Bool}, Lemma.false_is_not_true(hw))
    case None{}:
      Empty.absurd({popIs(None{}, Gll.CKey{x, kc}, j) == True{} : Bool}, Lemma.false_is_not_true(hw))

def wf_known(item: Maybe<&2, Core.Sym>, +x: Nat, +x2: Nat, +kc: Nat, +j: Nat, +ps: +List<Gll.Pop>,
  +hw: {isNT(item, x2) == True{} : Bool}, +hx: {Nat.is_eq(x, x2) == True{} : Bool},
  +hp: {Gll.popIn(Gll.CKey{x, kc}, j, ps) == True{} : Bool}) -> {popKnown(popAt(item, kc, j), ps) == True{} : Bool}:
  match item:
    case Some{Core.Nonterminal{+y, need}}:
      %Lemma.nat_eq_sound(x, y, nat_eq_by(x, x2, y, hx, hw)) : {Gll.popIn(Gll.CKey{_, kc}, j, ps) == True{} : Bool}
      hp
    case Some{Core.Terminal{t}}:
      {==}
    case None{}:
      {==}

law next_tail:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for +r: Gll.Ret
  for +rest: +List<Gll.Ret>
  for +t: Gll.GState
  for +h: {nextA(g, key, j, r <> rest, t) == True{} : Bool}
  {nextA(g, key, j, rest, t) == True{} : Bool}

def next_tail(g, key, j, r, rest, t, h):
  +I = {inv(g, t) : Bool}
  +P = {Gll.popIn(key, j, Check.popsOf(t)) : Bool}
  +D = {allDone(retSrcs(r <> rest), Check.seenOf(t), Run.todoOf(t)) : Bool}
  +A = {loopA(g, key, j, r <> rest, Check.stepsOf(t)) : Bool}
  +r1 = Lemma.and_true_right_side(I, Bool.and(P, Bool.and(D, A)), h)
  +r2 = Lemma.and_true_right_side(P, Bool.and(D, A), r1)
  +hd = Lemma.and_true_right_side(doneIn(retSrc(r), Check.seenOf(t), Run.todoOf(t)), allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), Lemma.and_true_left(D, A, r2))
  Lemma.and_true_intro(I, Bool.and(P, Bool.and(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t)))), Lemma.and_true_left(I, Bool.and(P, Bool.and(D, A)), h),
    Lemma.and_true_intro(P, Bool.and(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t))), Lemma.and_true_left(P, Bool.and(D, A), r1),
      Lemma.and_true_intro(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t)), hd,
        loopa_tail(g, key, j, r, rest, Check.stepsOf(t), Lemma.and_true_right_side(D, A, r2)))))

def tr_pop_in(+key: Gll.CKey, +j: Nat, +a: +List<Gll.Pop>, +b: +List<Gll.Pop>, +e: {a == b : +List<Gll.Pop>},
  +h: {Gll.popIn(key, j, b) == True{} : Bool}) -> {Gll.popIn(key, j, a) == True{} : Bool}:
  %Equal.sym(+List<Gll.Pop>, a, b, e) : {Gll.popIn(key, j, _) == True{} : Bool}
  h

def tr_loopa(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +l: +List<Gll.Ret>, +a: +List<Core.Bsr>, +b: +List<Core.Bsr>, +e: {a == b : +List<Core.Bsr>},
  +h: {loopA(g, key, j, l, b) == True{} : Bool}) -> {loopA(g, key, j, l, a) == True{} : Bool}:
  %Equal.sym(+List<Core.Bsr>, a, b, e) : {loopA(g, key, j, l, _) == True{} : Bool}
  h

def tr_done(+xs: +List<Gll.Desc>, +a1: +List<Gll.Desc>, +b1: +List<Gll.Desc>, +a2: +List<Gll.Desc>, +b2: +List<Gll.Desc>,
  +e1: {a1 == b1 : +List<Gll.Desc>}, +e2: {a2 == b2 : +List<Gll.Desc>},
  +h: {allDone(xs, b1, b2) == True{} : Bool}) -> {allDone(xs, a1, a2) == True{} : Bool}:
  %Equal.sym(+List<Gll.Desc>, a1, b1, e1) : {allDone(xs, _, a2) == True{} : Bool}
  %Equal.sym(+List<Gll.Desc>, a2, b2, e2) : {allDone(xs, b1, _) == True{} : Bool}
  h

def done_by_eq(+q: Nat, +d: Nat, +k: Nat, +kc: Nat, +i2: Nat, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +e: {kc == i2 : Nat},
  +h: {doneIn(Gll.Desc{q, d, k, i2}, seen, todo) == True{} : Bool}) -> {doneIn(Gll.Desc{q, d, k, kc}, seen, todo) == True{} : Bool}:
  %Equal.sym(Nat, kc, i2, e) : {doneIn(Gll.Desc{q, d, k, _}, seen, todo) == True{} : Bool}
  h

def notin_by_eq(+q: Nat, +d: Nat, +k: Nat, +kc: Nat, +i2: Nat, +xs: +List<Gll.Desc>, +e: {kc == i2 : Nat},
  +h: {Gll.descIn(Gll.Desc{q, d, k, i2}, xs) == False{} : Bool}) -> {Gll.descIn(Gll.Desc{q, d, k, kc}, xs) == False{} : Bool}:
  %Equal.sym(Nat, kc, i2, e) : {Gll.descIn(Gll.Desc{q, d, k, _}, xs) == False{} : Bool}
  h

def key_eq_refl(key: Gll.CKey) -> {Gll.keyEq(key, key) == True{} : Bool}:
  match key:
    case Gll.CKey{+x, +i}:
      Lemma.and_true_intro(Nat.is_eq(x, x), Nat.is_eq(i, i), Lemma.nat_eq_refl(x), Lemma.nat_eq_refl(i))

def src_eq(+q: Nat, +d: Nat, +k: Nat, +kc: Nat, +i2: Nat, +ei: {Nat.is_eq(kc, i2) == True{} : Bool})
  -> {Gll.descEq(Gll.Desc{q, d, k, kc}, Gll.Desc{q, d, k, i2}) == True{} : Bool}:
  Lemma.and_true_intro(Nat.is_eq(q, q), Bool.and(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Nat.is_eq(kc, i2))), Lemma.nat_eq_refl(q),
    Lemma.and_true_intro(Nat.is_eq(d, d), Bool.and(Nat.is_eq(k, k), Nat.is_eq(kc, i2)), Lemma.nat_eq_refl(d),
      Lemma.and_true_intro(Nat.is_eq(k, k), Nat.is_eq(kc, i2), Lemma.nat_eq_refl(k), ei)))

# The step return edge R writes at the new pop is new: a step at that pop does not have R's source.
def fresh_a(b: Bool, +g: +List<Core.Production>, +x: Nat, +kc: Nat, +j: Nat, +x2: Nat, +i2: Nat, +q: Nat, +d: Nat, +k: Nat, +rest: +List<Gll.Ret>, +ys: +List<Core.Bsr>,
  +e: {Core.member(Core.Bsr{q, 1n+d, k, kc, j}, ys) == b : Bool},
  +hA: {loopA(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest, ys) == True{} : Bool},
  +hw: {isNT(Gll.nthSym(Core.rhsOf(g, q), d), x2) == True{} : Bool},
  +ex: {Nat.is_eq(x, x2) == True{} : Bool}, +ei: {Nat.is_eq(kc, i2) == True{} : Bool})
  -> {Core.member(Core.Bsr{q, 1n+d, k, kc, j}, ys) == False{} : Bool}:
  match b:
    case True{}:
      +y = {Core.Bsr{q, 1n+d, k, kc, j} : Core.Bsr}
      +R = {Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} : Gll.Ret}
      +inR = Lemma.or_true_left_intro(Gll.descEq(Gll.Desc{q, d, k, kc}, Gll.Desc{q, d, k, i2}), Gll.descIn(Gll.Desc{q, d, k, kc}, retSrcs(rest)), src_eq(q, d, k, kc, i2, ei))
      Empty.absurd({Core.member(Core.Bsr{q, 1n+d, k, kc, j}, ys) == False{} : Bool},
        or_not_not(popIs(popOf(g, y), Gll.CKey{x, kc}, j), Gll.descIn(srcOf(y), retSrcs(R <> rest)),
          member_a(g, Gll.CKey{x, kc}, j, R <> rest, y, ys, hA, e), wf_popis(Gll.nthSym(Core.rhsOf(g, q), d), x, x2, kc, j, hw, ex), inR))
    case False{}:
      e

def resume_with(+g: +List<Core.Production>, +x: Nat, +kc: Nat, +j: Nat, +x2: Nat, +i2: Nat, +q: Nat, +d: Nat, +k: Nat, +rest: +List<Gll.Ret>, +s: Gll.GState, +t1: Gll.GState,
  a: AfterDesc(g, retSrcs(Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest), s, t1),
  +hP: {Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(s)) == True{} : Bool},
  +hA: {loopA(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest, Check.stepsOf(s)) == True{} : Bool},
  +hd: {dnodup(retSrcs(Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest)) == True{} : Bool},
  +hw: {isNT(Gll.nthSym(Core.rhsOf(g, q), d), x2) == True{} : Bool},
  +ex: {Nat.is_eq(x, x2) == True{} : Bool}, +ei: {Nat.is_eq(kc, i2) == True{} : Bool})
  -> {nextA(g, Gll.CKey{x, kc}, j, rest, Gll.withStep(Core.Bsr{q, 1n+d, k, kc, j}, t1)) == True{} : Bool}:
  match a:
    case (+hI1, (+hD1, (eR, (+eP, eY)))):
      +key = {Gll.CKey{x, kc} : Gll.CKey}
      +R = {Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} : Gll.Ret}
      +y = {Core.Bsr{q, 1n+d, k, kc, j} : Core.Bsr}
      +t = Gll.withStep(y, t1)
      +ek = Lemma.nat_eq_sound(kc, i2, ei)
      +hP1 = tr_pop_in(key, j, Check.popsOf(t1), Check.popsOf(s), eP, hP)
      +hA1 = tr_loopa(g, key, j, R <> rest, Check.stepsOf(t1), Check.stepsOf(s), eY, hA)
      +D0 = {doneIn(Gll.Desc{q, d, k, i2}, Check.seenOf(t1), Run.todoOf(t1)) : Bool}
      +DR = {allDone(retSrcs(rest), Check.seenOf(t1), Run.todoOf(t1)) : Bool}
      +hm = fresh_a(Core.member(y, Check.stepsOf(t1)), g, x, kc, j, x2, i2, q, d, k, rest, Check.stepsOf(t1), {==}, hA1, hw, ex, ei)
      +hdn = done_by_eq(q, d, k, kc, i2, Check.seenOf(t1), Run.todoOf(t1), ek, Lemma.and_true_left(D0, DR, hD1))
      +hp = wf_known(Gll.nthSym(Core.rhsOf(g, q), d), x, x2, kc, j, Check.popsOf(t1), hw, ex, hP1)
      +hI2 = with_step_once(g, y, t1, hI1, hm, hdn, hp)
      +nr = notin_by_eq(q, d, k, kc, i2, retSrcs(rest), ek, not_true(Gll.descIn(Gll.Desc{q, d, k, i2}, retSrcs(rest)), Lemma.and_true_left(Bool.not(Gll.descIn(Gll.Desc{q, d, k, i2}, retSrcs(rest))), dnodup(retSrcs(rest)), hd)))
      +E = {Bool.or(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(rest)))) : Bool}
      +hy = Lemma.or_true_right_intro(Bool.not(popIs(popOf(g, y), key, j)), Bool.not(Gll.descIn(srcOf(y), retSrcs(rest))), not_false(Gll.descIn(srcOf(y), retSrcs(rest)), nr))
      +hL = Lemma.and_true_intro(E, loopA(g, key, j, rest, Check.stepsOf(t1)), hy, loopa_tail(g, key, j, R, rest, Check.stepsOf(t1), hA1))
      Lemma.and_true_intro(inv(g, t), Bool.and(Gll.popIn(key, j, Check.popsOf(t)), Bool.and(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t)))), hI2,
        Lemma.and_true_intro(Gll.popIn(key, j, Check.popsOf(t)), Bool.and(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t))),
          tr_pop_in(key, j, Check.popsOf(t), Check.popsOf(t1), step_pops(y, t1), hP1),
          Lemma.and_true_intro(allDone(retSrcs(rest), Check.seenOf(t), Run.todoOf(t)), loopA(g, key, j, rest, Check.stepsOf(t)),
            tr_done(retSrcs(rest), Check.seenOf(t), Check.seenOf(t1), Run.todoOf(t), Run.todoOf(t1), step_seen(y, t1), step_todo(y, t1), Lemma.and_true_right_side(D0, DR, hD1)),
            tr_loopa(g, key, j, rest, Check.stepsOf(t), y <> Check.stepsOf(t1), step_steps(y, t1), hL))))

def need_once(ok: Bool, +g: +List<Core.Production>, +x: Nat, +kc: Nat, +j: Nat, +x2: Nat, +i2: Nat, +q: Nat, +d: Nat, +k: Nat, +rest: +List<Gll.Ret>, +s: Gll.GState,
  +hn: {nextA(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest, s) == True{} : Bool},
  +hd: {dnodup(retSrcs(Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest)) == True{} : Bool},
  +hw: {isNT(Gll.nthSym(Core.rhsOf(g, q), d), x2) == True{} : Bool},
  +ex: {Nat.is_eq(x, x2) == True{} : Bool}, +ei: {Nat.is_eq(kc, i2) == True{} : Bool})
  -> {nextA(g, Gll.CKey{x, kc}, j, rest, Gll.resumePick(ok, q, d, k, kc, j, s)) == True{} : Bool}:
  match ok:
    case False{}:
      next_tail(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}}, rest, s, hn)
    case True{}:
      +key = {Gll.CKey{x, kc} : Gll.CKey}
      +l = {Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest : +List<Gll.Ret>}
      +I = {inv(g, s) : Bool}
      +P = {Gll.popIn(key, j, Check.popsOf(s)) : Bool}
      +D = {allDone(retSrcs(l), Check.seenOf(s), Run.todoOf(s)) : Bool}
      +A = {loopA(g, key, j, l, Check.stepsOf(s)) : Bool}
      +r1 = Lemma.and_true_right_side(I, Bool.and(P, Bool.and(D, A)), hn)
      +r2 = Lemma.and_true_right_side(P, Bool.and(D, A), r1)
      resume_with(g, x, kc, j, x2, i2, q, d, k, rest, s, Gll.withDesc(Gll.Desc{q, 1n+d, k, j}, s),
        with_desc_once(g, retSrcs(l), Gll.Desc{q, 1n+d, k, j}, s, Lemma.and_true_left(I, Bool.and(P, Bool.and(D, A)), hn), Lemma.and_true_left(D, A, r2)),
        Lemma.and_true_left(P, Bool.and(D, A), r1), Lemma.and_true_right_side(D, A, r2), hd, hw, ex, ei)

def hit_once(hit: Bool, +g: +List<Core.Production>, +x: Nat, +kc: Nat, +j: Nat, +x2: Nat, +i2: Nat, +q: Nat, +d: Nat, +k: Nat, +rest: +List<Gll.Ret>, +s: Gll.GState,
  +e: {Gll.keyEq(Gll.CKey{x, kc}, Gll.CKey{x2, i2}) == hit : Bool},
  +hn: {nextA(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest, s) == True{} : Bool},
  +hd: {dnodup(retSrcs(Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}} <> rest)) == True{} : Bool},
  +hw: {isNT(Gll.nthSym(Core.rhsOf(g, q), d), x2) == True{} : Bool})
  -> {nextA(g, Gll.CKey{x, kc}, j, rest, Gll.resumeIf(hit, g, Gll.Edge{q, d, k}, kc, j, s)) == True{} : Bool}:
  match hit:
    case False{}:
      next_tail(g, Gll.CKey{x, kc}, j, Gll.Ret{Gll.CKey{x2, i2}, Gll.Edge{q, d, k}}, rest, s, hn)
    case True{}:
      need_once(Gll.needHolds(Gll.needAt(g, q, d), kc, j), g, x, kc, j, x2, i2, q, d, k, rest, s, hn, hd, hw,
        Lemma.and_true_left(Nat.is_eq(x, x2), Nat.is_eq(kc, i2), e), Lemma.and_true_right_side(Nat.is_eq(x, x2), Nat.is_eq(kc, i2), e))

# The new pop resumes the return edges l, each once.
law all_once:
  for l: +List<Gll.Ret>
  for +g: +List<Core.Production>
  for key: Gll.CKey
  for +j: Nat
  for +s: Gll.GState
  for +hn: {nextA(g, key, j, l, s) == True{} : Bool}
  for +hd: {dnodup(retSrcs(l)) == True{} : Bool}
  for +hw: {retsWf(g, l) == True{} : Bool}
  {inv(g, Gll.resumeAll(l, g, key, j, s)) == True{} : Bool}

def all_once(l, g, key, j, s, hn, hd, hw):
  match l key:
    case Nil{} Gll.CKey{+x, +kc}:
      Lemma.and_true_left(inv(g, s), Bool.and(Gll.popIn(Gll.CKey{x, kc}, j, Check.popsOf(s)), Bool.and(True{}, loopA(g, Gll.CKey{x, kc}, j, [], Check.stepsOf(s)))), hn)
    case Con{Gll.Ret{Gll.CKey{+x2, +i2}, Gll.Edge{+q, +d, +k}}, +rest} Gll.CKey{+x, +kc}:
      +S0 = {Gll.Desc{q, d, k, i2} : Gll.Desc}
      +W0 = {isNT(Gll.nthSym(Core.rhsOf(g, q), d), x2) : Bool}
      +hw0 = Lemma.and_true_left(W0, retsWf(g, rest), hw)
      all_once(rest, g, Gll.CKey{x, kc}, j, Gll.resumeIf(Gll.keyEq(Gll.CKey{x, kc}, Gll.CKey{x2, i2}), g, Gll.Edge{q, d, k}, kc, j, s),
        hit_once(Gll.keyEq(Gll.CKey{x, kc}, Gll.CKey{x2, i2}), g, x, kc, j, x2, i2, q, d, k, rest, s, {==}, hn, hd, hw0),
        Lemma.and_true_right_side(Bool.not(Gll.descIn(S0, retSrcs(rest))), dnodup(retSrcs(rest)), hd),
        Lemma.and_true_right_side(W0, retsWf(g, rest), hw))

def leave_new(+g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, todo, rs, ps, ys),
  +e: {Gll.popIn(key, j, ps) == False{} : Bool})
  -> {inv(g, Gll.resumeAll(rs, g, key, j, Gll.GState{seen, todo, cs, rs, Gll.Pop{key, j} <> ps, ys})) == True{} : Bool}:
  match p:
    case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
      +ps2 = {Gll.Pop{key, j} <> ps : +List<Gll.Pop>}
      +s2 = {Gll.GState{seen, todo, cs, rs, ps2, ys} : Gll.GState}
      +pn = Lemma.and_true_intro(Bool.not(Gll.popIn(key, j, ps)), pnodup(ps), not_false(Gll.popIn(key, j, ps), e), h8)
      +hi = inv_join(g, seen, todo, cs, rs, ps2, ys, (h1, (h2, (h3, (popped_weaken(g, ys, key, j, ps, h4), (h5, (h6, (h7, (pn, h9)))))))))
      +pin = Lemma.or_true_left_intro(Bool.and(Gll.keyEq(key, key), Nat.is_eq(j, j)), Gll.popIn(key, j, ps),
        Lemma.and_true_intro(Gll.keyEq(key, key), Nat.is_eq(j, j), key_eq_refl(key), Lemma.nat_eq_refl(j)))
      +la = loopa_init(g, key, j, rs, ys, ps, h4, e)
      all_once(rs, g, key, j, s2,
        Lemma.and_true_intro(inv(g, s2), Bool.and(Gll.popIn(key, j, ps2), Bool.and(allDone(retSrcs(rs), seen, todo), loopA(g, key, j, rs, ys))), hi,
          Lemma.and_true_intro(Gll.popIn(key, j, ps2), Bool.and(allDone(retSrcs(rs), seen, todo), loopA(g, key, j, rs, ys)), pin,
            Lemma.and_true_intro(allDone(retSrcs(rs), seen, todo), loopA(g, key, j, rs, ys), h5, la))),
        h6, h7)

def leave_pick_once(b: Bool, +g: +List<Core.Production>, +key: Gll.CKey, +j: Nat, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +e: {Gll.popIn(key, j, ps) == b : Bool},
  +h: {inv(g, Gll.GState{seen, todo, cs, rs, ps, ys}) == True{} : Bool})
  -> {inv(g, Gll.leavePick(b, g, key, j, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      leave_new(g, key, j, seen, todo, cs, rs, ps, ys, inv_split(g, seen, todo, cs, rs, ps, ys, h), e)

# Leaving: a pop that is there already does nothing; a new one resumes each return edge once.
law leave_once:
  for +g: +List<Core.Production>
  for +key: Gll.CKey
  for +j: Nat
  for s: Gll.GState
  for +h: {inv(g, s) == True{} : Bool}
  {inv(g, Gll.leave(g, key, j, s)) == True{} : Bool}

def leave_once(g, key, j, s, h):
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      leave_pick_once(Gll.popIn(key, j, ps), g, key, j, seen, todo, cs, rs, ps, ys, {==}, h)

law pop_weaken:
  for xs: +List<Gll.Pop>
  for +a: Gll.CKey
  for +b: Nat
  for +ys: +List<Gll.Pop>
  for +h: {Run.subPops(xs, ys) == True{} : Bool}
  {Run.subPops(xs, Gll.Pop{a, b} <> ys) == True{} : Bool}

def pop_weaken(xs, a, b, ys, h):
  match xs:
    case Nil{}:
      {==}
    case Con{Gll.Pop{+a2, +b2}, +rest}:
      Lemma.and_true_intro(Gll.popIn(a2, b2, Gll.Pop{a, b} <> ys), Run.subPops(rest, Gll.Pop{a, b} <> ys),
        Lemma.or_true_right_intro(Bool.and(Gll.keyEq(a2, a), Nat.is_eq(b2, b)), Gll.popIn(a2, b2, ys), Lemma.and_true_left(Gll.popIn(a2, b2, ys), Run.subPops(rest, ys), h)),
        pop_weaken(rest, a, b, ys, Lemma.and_true_right_side(Gll.popIn(a2, b2, ys), Run.subPops(rest, ys), h)))

law pop_refl:
  for xs: +List<Gll.Pop>
  {Run.subPops(xs, xs) == True{} : Bool}

def pop_refl(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{Gll.Pop{+a, +b}, +rest}:
      Lemma.and_true_intro(Gll.popIn(a, b, Gll.Pop{a, b} <> rest), Run.subPops(rest, Gll.Pop{a, b} <> rest),
        Lemma.or_true_left_intro(Bool.and(Gll.keyEq(a, a), Nat.is_eq(b, b)), Gll.popIn(a, b, rest), Lemma.and_true_intro(Gll.keyEq(a, a), Nat.is_eq(b, b), key_eq_refl(a), Lemma.nat_eq_refl(b))),
        pop_weaken(rest, a, b, rest, pop_refl(rest)))

# ======== A NEW RETURN EDGE: EVERY POP ONCE ========

def popMissing(m: Maybe<&2, Gll.Pop>, +l: +List<Gll.Pop>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Gll.Pop{+key, +j}}:
      Bool.not(Gll.popIn(key, j, l))

# While the call of descriptor dd resumes at the pops l: no step from dd is at one of them.
def loopB(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, ys: +List<Core.Bsr>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+y, rest}:
      Bool.and(Bool.or(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), l)), loopB(g, dd, l, rest))

def nextB(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, +t: Gll.GState) -> Bool:
  Bool.and(inv(g, t), Bool.and(allDone([dd], Check.seenOf(t), Run.todoOf(t)), Bool.and(Run.subPops(l, Check.popsOf(t)), loopB(g, dd, l, Check.stepsOf(t)))))

def missing_tail(m: Maybe<&2, Gll.Pop>, +k3: Gll.CKey, +j3: Nat, +rest: +List<Gll.Pop>,
  +h: {popMissing(m, Gll.Pop{k3, j3} <> rest) == True{} : Bool}) -> {popMissing(m, rest) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Gll.Pop{+key, +j}}:
      not_false(Gll.popIn(key, j, rest), or_false_right(Bool.and(Gll.keyEq(key, k3), Nat.is_eq(j, j3)), Gll.popIn(key, j, rest),
        not_true(Gll.popIn(key, j, Gll.Pop{k3, j3} <> rest), h)))

def or_mono(a: Bool, +b: Bool, +c: Bool, +h: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

law loopb_tail:
  for +g: +List<Core.Production>
  for +dd: Gll.Desc
  for +k3: Gll.CKey
  for +j3: Nat
  for +rest: +List<Gll.Pop>
  for ys: +List<Core.Bsr>
  for +h: {loopB(g, dd, Gll.Pop{k3, j3} <> rest, ys) == True{} : Bool}
  {loopB(g, dd, rest, ys) == True{} : Bool}

def loopb_tail(g, dd, k3, j3, rest, ys, h):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yr}:
      +N = {Bool.not(Gll.descEq(srcOf(y), dd)) : Bool}
      +A = {Bool.or(N, popMissing(popOf(g, y), Gll.Pop{k3, j3} <> rest)) : Bool}
      Lemma.and_true_intro(Bool.or(N, popMissing(popOf(g, y), rest)), loopB(g, dd, rest, yr),
        or_mono(N, popMissing(popOf(g, y), Gll.Pop{k3, j3} <> rest), popMissing(popOf(g, y), rest), Lemma.and_true_left(A, loopB(g, dd, Gll.Pop{k3, j3} <> rest, yr), h),
          m => missing_tail(popOf(g, y), k3, j3, rest, m)),
        loopb_tail(g, dd, k3, j3, rest, yr, Lemma.and_true_right_side(A, loopB(g, dd, Gll.Pop{k3, j3} <> rest, yr), h)))

# Before the call: no step comes from its descriptor.
law loopb_init:
  for +g: +List<Core.Production>
  for +dd: Gll.Desc
  for +l: +List<Gll.Pop>
  for ys: +List<Core.Bsr>
  for +h: {Gll.descIn(dd, stepSrcs(ys)) == False{} : Bool}
  {loopB(g, dd, l, ys) == True{} : Bool}

def loopb_init(g, dd, l, ys, h):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yr}:
      +ne = or_false_left(Gll.descEq(dd, srcOf(y)), Gll.descIn(dd, stepSrcs(yr)), h)
      +sy = desc_eq_symm(srcOf(y), dd)
      Lemma.and_true_intro(Bool.or(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), l)), loopB(g, dd, l, yr),
        Lemma.or_true_left_intro(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), l),
          not_false(Gll.descEq(srcOf(y), dd), Equal.trans(Bool, Gll.descEq(srcOf(y), dd), Gll.descEq(dd, srcOf(y)), False{}, sy, ne))),
        loopb_init(g, dd, l, yr, or_false_right(Gll.descEq(dd, srcOf(y)), Gll.descIn(dd, stepSrcs(yr)), h)))

def EntryB(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, +y: Core.Bsr) -> Data:
  {Bool.or(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), l)) == True{} : Bool}

def entry_b_by(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, +y: Core.Bsr, +z: Core.Bsr, +eq: {y == z : Core.Bsr},
  +hz: EntryB(g, dd, l, z)) -> EntryB(g, dd, l, y):
  %Equal.sym(Core.Bsr, y, z, eq) : {Bool.or(Bool.not(Gll.descEq(srcOf(_), dd)), popMissing(popOf(g, _), l)) == True{} : Bool}
  hz

def member_b_pick(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, +y: Core.Bsr, +z: Core.Bsr, +zs: +List<Core.Bsr>,
  cases: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, zs) == True{} : Bool}>,
  +h: {loopB(g, dd, l, z <> zs) == True{} : Bool},
  later: {Core.member(y, zs) == True{} : Bool} -> EntryB(g, dd, l, y)) -> EntryB(g, dd, l, y):
  match cases:
    case Inl{e}:
      +A = {Bool.or(Bool.not(Gll.descEq(srcOf(z), dd)), popMissing(popOf(g, z), l)) : Bool}
      entry_b_by(g, dd, l, y, z, G.bsr_eq_sound(y, z, e), Lemma.and_true_left(A, loopB(g, dd, l, zs), h))
    case Inr{m}:
      later(m)

law member_b:
  for +g: +List<Core.Production>
  for +dd: Gll.Desc
  for +l: +List<Gll.Pop>
  for +y: Core.Bsr
  for ys: +List<Core.Bsr>
  for +h: {loopB(g, dd, l, ys) == True{} : Bool}
  for +hm: {Core.member(y, ys) == True{} : Bool}
  EntryB(g, dd, l, y)

def member_b(g, dd, l, y, ys, h, hm):
  match ys:
    case Nil{}:
      Empty.absurd(EntryB(g, dd, l, y), Lemma.false_is_not_true(hm))
    case Con{+z, +zs}:
      +A = {Bool.or(Bool.not(Gll.descEq(srcOf(z), dd)), popMissing(popOf(g, z), l)) : Bool}
      member_b_pick(g, dd, l, y, z, zs, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, zs), hm), h,
        m => member_b(g, dd, l, y, zs, Lemma.and_true_right_side(A, loopB(g, dd, l, zs), h), m))

# The item at the call's slot is the nonterminal called: the step after it is at the pop.
def missing_at(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +x: Nat, +need: Core.Need, +kc: Nat, +j: Nat, +l: +List<Gll.Pop>, +a: Bool,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +h: {Bool.or(a, popMissing(popAt(Gll.nthSym(Core.rhsOf(g, q), dot), kc, j), l)) == True{} : Bool})
  -> {Bool.or(a, popMissing(popAt(Some{Core.Nonterminal{x, need}}, kc, j), l)) == True{} : Bool}:
  %hi : {Bool.or(a, popMissing(popAt(_, kc, j), l)) == True{} : Bool}
  h

def missing_at_rev(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +x: Nat, +need: Core.Need, +kc: Nat, +j: Nat, +l: +List<Gll.Pop>,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +h: {popMissing(popAt(Some{Core.Nonterminal{x, need}}, kc, j), l) == True{} : Bool})
  -> {popMissing(popAt(Gll.nthSym(Core.rhsOf(g, q), dot), kc, j), l) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), dot), Some{Core.Nonterminal{x, need}}, hi) : {popMissing(popAt(_, kc, j), l) == True{} : Bool}
  h

def known_at(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +x: Nat, +need: Core.Need, +kc: Nat, +j: Nat, +ps: +List<Gll.Pop>,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +h: {Gll.popIn(Gll.CKey{x, kc}, j, ps) == True{} : Bool})
  -> {popKnown(popAt(Gll.nthSym(Core.rhsOf(g, q), dot), kc, j), ps) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), dot), Some{Core.Nonterminal{x, need}}, hi) : {popKnown(popAt(_, kc, j), ps) == True{} : Bool}
  h

def tr_loopb(+g: +List<Core.Production>, +dd: Gll.Desc, +l: +List<Gll.Pop>, +a: +List<Core.Bsr>, +b: +List<Core.Bsr>, +e: {a == b : +List<Core.Bsr>},
  +h: {loopB(g, dd, l, b) == True{} : Bool}) -> {loopB(g, dd, l, a) == True{} : Bool}:
  %Equal.sym(+List<Core.Bsr>, a, b, e) : {loopB(g, dd, l, _) == True{} : Bool}
  h

def tr_subpops(+l: +List<Gll.Pop>, +a: +List<Gll.Pop>, +b: +List<Gll.Pop>, +e: {a == b : +List<Gll.Pop>},
  +h: {Run.subPops(l, b) == True{} : Bool}) -> {Run.subPops(l, a) == True{} : Bool}:
  %Equal.sym(+List<Gll.Pop>, a, b, e) : {Run.subPops(l, _) == True{} : Bool}
  h

def not_in_key(+k2: Gll.CKey, +key: Gll.CKey, +j: Nat, +rest: +List<Gll.Pop>, +keq: {key == k2 : Gll.CKey},
  +h: {Bool.not(Gll.popIn(k2, j, rest)) == True{} : Bool}) -> {Bool.not(Gll.popIn(key, j, rest)) == True{} : Bool}:
  %Equal.sym(Gll.CKey, key, k2, keq) : {Bool.not(Gll.popIn(_, j, rest)) == True{} : Bool}
  h

law nextb_tail:
  for +g: +List<Core.Production>
  for +dd: Gll.Desc
  for +k2: Gll.CKey
  for +j: Nat
  for +rest: +List<Gll.Pop>
  for +t: Gll.GState
  for +h: {nextB(g, dd, Gll.Pop{k2, j} <> rest, t) == True{} : Bool}
  {nextB(g, dd, rest, t) == True{} : Bool}

def nextb_tail(g, dd, k2, j, rest, t, h):
  +I = {inv(g, t) : Bool}
  +D = {allDone([dd], Check.seenOf(t), Run.todoOf(t)) : Bool}
  +S = {Run.subPops(Gll.Pop{k2, j} <> rest, Check.popsOf(t)) : Bool}
  +B = {loopB(g, dd, Gll.Pop{k2, j} <> rest, Check.stepsOf(t)) : Bool}
  +r1 = Lemma.and_true_right_side(I, Bool.and(D, Bool.and(S, B)), h)
  +r2 = Lemma.and_true_right_side(D, Bool.and(S, B), r1)
  +hs = Lemma.and_true_right_side(Gll.popIn(k2, j, Check.popsOf(t)), Run.subPops(rest, Check.popsOf(t)), Lemma.and_true_left(S, B, r2))
  Lemma.and_true_intro(I, Bool.and(D, Bool.and(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t)))), Lemma.and_true_left(I, Bool.and(D, Bool.and(S, B)), h),
    Lemma.and_true_intro(D, Bool.and(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t))), Lemma.and_true_left(D, Bool.and(S, B), r1),
      Lemma.and_true_intro(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t)), hs,
        loopb_tail(g, dd, k2, j, rest, Check.stepsOf(t), Lemma.and_true_right_side(S, B, r2)))))

# The step the call writes at pop (k2, j) is new: no step from the call's descriptor is at it.
def fresh_b(b: Bool, +g: +List<Core.Production>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +k2: Gll.CKey, +j: Nat, +rest: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  +e: {Core.member(Core.Bsr{q, 1n+dot, k, i, j}, ys) == b : Bool},
  +hB: {loopB(g, Gll.Desc{q, dot, k, i}, Gll.Pop{k2, j} <> rest, ys) == True{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +ek: {Gll.keyEq(Gll.CKey{x, i}, k2) == True{} : Bool})
  -> {Core.member(Core.Bsr{q, 1n+dot, k, i, j}, ys) == False{} : Bool}:
  match b:
    case True{}:
      +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
      +L = {Gll.Pop{k2, j} <> rest : +List<Gll.Pop>}
      +en = member_b(g, dd, L, Core.Bsr{q, 1n+dot, k, i, j}, ys, hB, e)
      +pin = Lemma.or_true_left_intro(Bool.and(Gll.keyEq(Gll.CKey{x, i}, k2), Nat.is_eq(j, j)), Gll.popIn(Gll.CKey{x, i}, j, rest),
        Lemma.and_true_intro(Gll.keyEq(Gll.CKey{x, i}, k2), Nat.is_eq(j, j), ek, Lemma.nat_eq_refl(j)))
      Empty.absurd({Core.member(Core.Bsr{q, 1n+dot, k, i, j}, ys) == False{} : Bool},
        or_not_not(Gll.descEq(dd, dd), Gll.popIn(Gll.CKey{x, i}, j, L),
          missing_at(g, q, dot, x, need, i, j, L, Bool.not(Gll.descEq(dd, dd)), hi, en), C.desc_eq_refl(dd), pin))
    case False{}:
      e

def resume_b_with(+g: +List<Core.Production>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +k2: Gll.CKey, +j: Nat, +rest: +List<Gll.Pop>, +s: Gll.GState, +t1: Gll.GState,
  a: AfterDesc(g, [Gll.Desc{q, dot, k, i}], s, t1),
  +hS: {Run.subPops(Gll.Pop{k2, j} <> rest, Check.popsOf(s)) == True{} : Bool},
  +hB: {loopB(g, Gll.Desc{q, dot, k, i}, Gll.Pop{k2, j} <> rest, Check.stepsOf(s)) == True{} : Bool},
  +hd: {pnodup(Gll.Pop{k2, j} <> rest) == True{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +ek: {Gll.keyEq(Gll.CKey{x, i}, k2) == True{} : Bool})
  -> {nextB(g, Gll.Desc{q, dot, k, i}, rest, Gll.withStep(Core.Bsr{q, 1n+dot, k, i, j}, t1)) == True{} : Bool}:
  match a:
    case (+hI1, (+hD1, (eR, (+eP, eY)))):
      +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
      +key = {Gll.CKey{x, i} : Gll.CKey}
      +y = {Core.Bsr{q, 1n+dot, k, i, j} : Core.Bsr}
      +t = Gll.withStep(y, t1)
      +keq = G.key_eq_sound(key, k2, ek)
      +hs0 = Lemma.and_true_left(Gll.popIn(k2, j, Check.popsOf(s)), Run.subPops(rest, Check.popsOf(s)), hS)
      +hsr = Lemma.and_true_right_side(Gll.popIn(k2, j, Check.popsOf(s)), Run.subPops(rest, Check.popsOf(s)), hS)
      +hP1 = tr_pop_in(key, j, Check.popsOf(t1), Check.popsOf(s), eP, pop_in_by(key, j, k2, j, Check.popsOf(s), keq, {==}, hs0))
      +hB1 = tr_loopb(g, dd, Gll.Pop{k2, j} <> rest, Check.stepsOf(t1), Check.stepsOf(s), eY, hB)
      +hm = fresh_b(Core.member(y, Check.stepsOf(t1)), g, x, need, i, q, dot, k, k2, j, rest, Check.stepsOf(t1), {==}, hB1, hi, ek)
      +hdn = Lemma.and_true_left(doneIn(dd, Check.seenOf(t1), Run.todoOf(t1)), True{}, hD1)
      +hI2 = with_step_once(g, y, t1, hI1, hm, hdn, known_at(g, q, dot, x, need, i, j, Check.popsOf(t1), hi, hP1))
      +nm = not_in_key(k2, key, j, rest, keq, Lemma.and_true_left(Bool.not(Gll.popIn(k2, j, rest)), pnodup(rest), hd))
      +E = {Bool.or(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), rest)) : Bool}
      +hy = Lemma.or_true_right_intro(Bool.not(Gll.descEq(srcOf(y), dd)), popMissing(popOf(g, y), rest), missing_at_rev(g, q, dot, x, need, i, j, rest, hi, nm))
      +hL = Lemma.and_true_intro(E, loopB(g, dd, rest, Check.stepsOf(t1)), hy, loopb_tail(g, dd, k2, j, rest, Check.stepsOf(t1), hB1))
      +eP2 = Equal.trans(+List<Gll.Pop>, Check.popsOf(t), Check.popsOf(t1), Check.popsOf(s), step_pops(y, t1), eP)
      Lemma.and_true_intro(inv(g, t), Bool.and(allDone([dd], Check.seenOf(t), Run.todoOf(t)), Bool.and(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t)))), hI2,
        Lemma.and_true_intro(allDone([dd], Check.seenOf(t), Run.todoOf(t)), Bool.and(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t))),
          tr_done([dd], Check.seenOf(t), Check.seenOf(t1), Run.todoOf(t), Run.todoOf(t1), step_seen(y, t1), step_todo(y, t1), hD1),
          Lemma.and_true_intro(Run.subPops(rest, Check.popsOf(t)), loopB(g, dd, rest, Check.stepsOf(t)),
            tr_subpops(rest, Check.popsOf(t), Check.popsOf(s), eP2, hsr),
            tr_loopb(g, dd, rest, Check.stepsOf(t), y <> Check.stepsOf(t1), step_steps(y, t1), hL))))

def need_b_once(ok: Bool, +g: +List<Core.Production>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +k2: Gll.CKey, +j: Nat, +rest: +List<Gll.Pop>, +s: Gll.GState,
  +hn: {nextB(g, Gll.Desc{q, dot, k, i}, Gll.Pop{k2, j} <> rest, s) == True{} : Bool},
  +hd: {pnodup(Gll.Pop{k2, j} <> rest) == True{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>},
  +ek: {Gll.keyEq(Gll.CKey{x, i}, k2) == True{} : Bool})
  -> {nextB(g, Gll.Desc{q, dot, k, i}, rest, Gll.resumePick(ok, q, dot, k, i, j, s)) == True{} : Bool}:
  match ok:
    case False{}:
      nextb_tail(g, Gll.Desc{q, dot, k, i}, k2, j, rest, s, hn)
    case True{}:
      +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
      +L = {Gll.Pop{k2, j} <> rest : +List<Gll.Pop>}
      +I = {inv(g, s) : Bool}
      +D = {allDone([dd], Check.seenOf(s), Run.todoOf(s)) : Bool}
      +S = {Run.subPops(L, Check.popsOf(s)) : Bool}
      +B = {loopB(g, dd, L, Check.stepsOf(s)) : Bool}
      +r1 = Lemma.and_true_right_side(I, Bool.and(D, Bool.and(S, B)), hn)
      +r2 = Lemma.and_true_right_side(D, Bool.and(S, B), r1)
      resume_b_with(g, x, need, i, q, dot, k, k2, j, rest, s, Gll.withDesc(Gll.Desc{q, 1n+dot, k, j}, s),
        with_desc_once(g, [dd], Gll.Desc{q, 1n+dot, k, j}, s, Lemma.and_true_left(I, Bool.and(D, Bool.and(S, B)), hn), Lemma.and_true_left(D, Bool.and(S, B), r1)),
        Lemma.and_true_left(S, B, r2), Lemma.and_true_right_side(S, B, r2), hd, hi, ek)

def hit_b_once(hit: Bool, +g: +List<Core.Production>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +k2: Gll.CKey, +j: Nat, +rest: +List<Gll.Pop>, +s: Gll.GState,
  +e: {Gll.keyEq(Gll.CKey{x, i}, k2) == hit : Bool},
  +hn: {nextB(g, Gll.Desc{q, dot, k, i}, Gll.Pop{k2, j} <> rest, s) == True{} : Bool},
  +hd: {pnodup(Gll.Pop{k2, j} <> rest) == True{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>})
  -> {nextB(g, Gll.Desc{q, dot, k, i}, rest, Gll.resumeIf(hit, g, Gll.Edge{q, dot, k}, i, j, s)) == True{} : Bool}:
  match hit:
    case False{}:
      nextb_tail(g, Gll.Desc{q, dot, k, i}, k2, j, rest, s, hn)
    case True{}:
      need_b_once(Gll.needHolds(Gll.needAt(g, q, dot), i, j), g, x, need, i, q, dot, k, k2, j, rest, s, hn, hd, hi, e)

# The new return edge resumes at the pops l, each once.
law pops_once:
  for l: +List<Gll.Pop>
  for +g: +List<Core.Production>
  for +x: Nat
  for +need: Core.Need
  for +i: Nat
  for +q: Nat
  for +dot: Nat
  for +k: Nat
  for +s: Gll.GState
  for +hn: {nextB(g, Gll.Desc{q, dot, k, i}, l, s) == True{} : Bool}
  for +hd: {pnodup(l) == True{} : Bool}
  for +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}
  {inv(g, Gll.resumePops(l, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, s)) == True{} : Bool}

def pops_once(l, g, x, need, i, q, dot, k, s, hn, hd, hi):
  match l:
    case Nil{}:
      Lemma.and_true_left(inv(g, s), Bool.and(allDone([Gll.Desc{q, dot, k, i}], Check.seenOf(s), Run.todoOf(s)), Bool.and(True{}, loopB(g, Gll.Desc{q, dot, k, i}, [], Check.stepsOf(s)))), hn)
    case Con{Gll.Pop{+k2, +j}, +rest}:
      pops_once(rest, g, x, need, i, q, dot, k, Gll.resumeIf(Gll.keyEq(Gll.CKey{x, i}, k2), g, Gll.Edge{q, dot, k}, i, j, s),
        hit_b_once(Gll.keyEq(Gll.CKey{x, i}, k2), g, x, need, i, q, dot, k, k2, j, rest, s, {==}, hn, hd, hi),
        Lemma.and_true_right_side(Bool.not(Gll.popIn(k2, j, rest)), pnodup(rest), hd), hi)

def wf_at(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +x: Nat, +need: Core.Need,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>}) -> {isNT(Gll.nthSym(Core.rhsOf(g, q), dot), x) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), dot), Some{Core.Nonterminal{x, need}}, hi) : {isNT(_, x) == True{} : Bool}
  Lemma.nat_eq_refl(x)

# The call adds its return edge (new: its source is the descriptor being processed), then
# starts the nonterminal (a new cluster) or resumes at the pops there (a known one).
def call_pick_once(known: Bool, +g: +List<Core.Production>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, +seeds: +List<Gll.Desc>,
  +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, todo, rs, ps, ys),
  +hD: {doneIn(Gll.Desc{q, dot, k, i}, seen, todo) == True{} : Bool},
  +hS: {Gll.descIn(Gll.Desc{q, dot, k, i}, stepSrcs(ys)) == False{} : Bool},
  +hR: {Gll.descIn(Gll.Desc{q, dot, k, i}, retSrcs(rs)) == False{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>})
  -> {inv(g, Gll.callPick(known, g, Gll.CKey{x, i}, Gll.Edge{q, dot, k}, seeds, Gll.GState{seen, todo, cs, rs, ps, ys})) == True{} : Bool}:
  match known:
    case False{}:
      match p:
        case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
          +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
          +key = {Gll.CKey{x, i} : Gll.CKey}
          +rs2 = {Gll.Ret{key, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>}
          +s2 = {Gll.GState{seen, todo, key <> cs, rs2, ps, ys} : Gll.GState}
          +hi2 = inv_join(g, seen, todo, key <> cs, rs2, ps, ys, (h1, (h2, (h3, (h4,
            (Lemma.and_true_intro(doneIn(dd, seen, todo), allDone(retSrcs(rs), seen, todo), hD, h5),
             (Lemma.and_true_intro(Bool.not(Gll.descIn(dd, retSrcs(rs))), dnodup(retSrcs(rs)), not_false(Gll.descIn(dd, retSrcs(rs)), hR), h6),
              (Lemma.and_true_intro(isNT(Gll.nthSym(Core.rhsOf(g, q), dot), x), retsWf(g, rs), wf_at(g, q, dot, x, need, hi), h7), (h8, h9)))))))))
          +f = after_facts(g, [], s2, Gll.withDescs(seeds, s2), with_descs_once(seeds, g, [], s2, hi2, {==}))
          Lemma.and_true_left(inv(g, Gll.withDescs(seeds, s2)), True{}, f)
    case True{}:
      match p:
        case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
          +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
          +key = {Gll.CKey{x, i} : Gll.CKey}
          +rs2 = {Gll.Ret{key, Gll.Edge{q, dot, k}} <> rs : +List<Gll.Ret>}
          +s2 = {Gll.GState{seen, todo, cs, rs2, ps, ys} : Gll.GState}
          +hi2 = inv_join(g, seen, todo, cs, rs2, ps, ys, (h1, (h2, (h3, (h4,
            (Lemma.and_true_intro(doneIn(dd, seen, todo), allDone(retSrcs(rs), seen, todo), hD, h5),
             (Lemma.and_true_intro(Bool.not(Gll.descIn(dd, retSrcs(rs))), dnodup(retSrcs(rs)), not_false(Gll.descIn(dd, retSrcs(rs)), hR), h6),
              (Lemma.and_true_intro(isNT(Gll.nthSym(Core.rhsOf(g, q), dot), x), retsWf(g, rs), wf_at(g, q, dot, x, need, hi), h7), (h8, h9)))))))))
          +hd1 = Lemma.and_true_intro(doneIn(dd, seen, todo), True{}, hD, {==})
          pops_once(ps, g, x, need, i, q, dot, k, s2,
            Lemma.and_true_intro(inv(g, s2), Bool.and(allDone([dd], seen, todo), Bool.and(Run.subPops(ps, ps), loopB(g, dd, ps, ys))), hi2,
              Lemma.and_true_intro(allDone([dd], seen, todo), Bool.and(Run.subPops(ps, ps), loopB(g, dd, ps, ys)), hd1,
                Lemma.and_true_intro(Run.subPops(ps, ps), loopB(g, dd, ps, ys), pop_refl(ps), loopb_init(g, dd, ps, ys, hS)))),
            h8, hi)

# What processing descriptor (q, dot, k, i) starts from: the invariant, the descriptor
# processed (taken off the to-do list), and no step and no return edge from it yet.
def Pre(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, +s: Gll.GState) -> Type:
  {inv(g, s) == True{} : Bool} & {doneIn(Gll.Desc{q, dot, k, i}, Check.seenOf(s), Run.todoOf(s)) == True{} : Bool} &
  {Gll.descIn(Gll.Desc{q, dot, k, i}, stepSrcs(Check.stepsOf(s))) == False{} : Bool} &
  {Gll.descIn(Gll.Desc{q, dot, k, i}, retSrcs(Check.returnsOf(s))) == False{} : Bool}

def call_once(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +x: Nat, +need: Core.Need, +i: Nat, +q: Nat, +dot: Nat, +k: Nat, s: Gll.GState,
  p: Pre(g, q, dot, k, i, s),
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Nonterminal{x, need}} : Maybe<&2, Core.Sym>})
  -> {inv(g, Gll.call(pred, g, input, x, i, Gll.Edge{q, dot, k}, s)) == True{} : Bool}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      match p:
        case (+h, (+hD, (+hS, hR))):
          call_pick_once(Gll.keyIn(Gll.CKey{x, i}, cs), g, x, need, i, q, dot, k, Gll.productionsOf(g, pred, Core.tokAt(input, i), x, 0n, i),
            seen, todo, cs, rs, ps, ys, inv_split(g, seen, todo, cs, rs, ps, ys, h), hD, hS, hR, hi)

def tr_srcs(+dd: Gll.Desc, +a: +List<Core.Bsr>, +b: +List<Core.Bsr>, +e: {a == b : +List<Core.Bsr>},
  +h: {Gll.descIn(dd, stepSrcs(b)) == False{} : Bool}) -> {Gll.descIn(dd, stepSrcs(a)) == False{} : Bool}:
  %Equal.sym(+List<Core.Bsr>, a, b, e) : {Gll.descIn(dd, stepSrcs(_)) == False{} : Bool}
  h

def known_term(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +t: Nat, +kc: Nat, +j: Nat, +ps: +List<Gll.Pop>,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Terminal{t}} : Maybe<&2, Core.Sym>})
  -> {popKnown(popAt(Gll.nthSym(Core.rhsOf(g, q), dot), kc, j), ps) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Core.Sym>, Gll.nthSym(Core.rhsOf(g, q), dot), Some{Core.Terminal{t}}, hi) : {popKnown(popAt(_, kc, j), ps) == True{} : Bool}
  {==}

def token_with(+g: +List<Core.Production>, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, +t: Nat, +s: Gll.GState, +t1: Gll.GState,
  a: AfterDesc(g, [Gll.Desc{q, dot, k, i}], s, t1),
  +hS: {Gll.descIn(Gll.Desc{q, dot, k, i}, stepSrcs(Check.stepsOf(s))) == False{} : Bool},
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Terminal{t}} : Maybe<&2, Core.Sym>})
  -> {inv(g, Gll.withStep(Core.Bsr{q, 1n+dot, k, i, 1n+i}, t1)) == True{} : Bool}:
  match a:
    case (+hI1, (+hD1, (eR, (eP, eY)))):
      +y = {Core.Bsr{q, 1n+dot, k, i, 1n+i} : Core.Bsr}
      with_step_once(g, y, t1, hI1,
        fresh_by_src(y, Check.stepsOf(t1), tr_srcs(Gll.Desc{q, dot, k, i}, Check.stepsOf(t1), Check.stepsOf(s), eY, hS)),
        Lemma.and_true_left(doneIn(Gll.Desc{q, dot, k, i}, Check.seenOf(t1), Run.todoOf(t1)), True{}, hD1),
        known_term(g, q, dot, t, i, 1n+i, Check.popsOf(t1), hi))

def token_once(ok: Bool, +g: +List<Core.Production>, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, +t: Nat, +s: Gll.GState,
  p: Pre(g, q, dot, k, i, s),
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == Some{Core.Terminal{t}} : Maybe<&2, Core.Sym>})
  -> {inv(g, Gll.matchToken(ok, q, dot, k, i, s)) == True{} : Bool}:
  match ok:
    case False{}:
      match p:
        case (+h, rest):
          h
    case True{}:
      match p:
        case (+h, (+hD, (+hS, hR))):
          token_with(g, q, dot, k, i, t, s, Gll.withDesc(Gll.Desc{q, 1n+dot, k, 1n+i}, s),
            with_desc_once(g, [Gll.Desc{q, dot, k, i}], Gll.Desc{q, 1n+dot, k, 1n+i}, s, h, Lemma.and_true_intro(doneIn(Gll.Desc{q, dot, k, i}, Check.seenOf(s), Run.todoOf(s)), True{}, hD, {==})),
            hS, hi)

def empty_once(dot: Nat, +g: +List<Core.Production>, +q: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  p: Pre(g, q, dot, k, i, s)) -> {inv(g, Gll.emptyIf(dot, q, k, i, s)) == True{} : Bool}:
  match dot:
    case 0n:
      match p:
        case (+h, (+hD, (+hS, hR))):
          with_step_once(g, Core.Bsr{q, 0n, k, i, i}, s, h, fresh_by_src(Core.Bsr{q, 0n, k, i, i}, Check.stepsOf(s), hS), hD, {==})
    case 1n+d:
      match p:
        case (+h, rest):
          h

def item_once(item: Maybe<&2, Core.Sym>, +pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, +q: Nat, +dot: Nat, +k: Nat, +i: Nat, +s: Gll.GState,
  +hi: {Gll.nthSym(Core.rhsOf(g, q), dot) == item : Maybe<&2, Core.Sym>},
  p: Pre(g, q, dot, k, i, s))
  -> {inv(g, Gll.stepItem(item, pred, g, input, q, dot, k, i, s)) == True{} : Bool}:
  match item:
    case Some{Core.Terminal{+t}}:
      token_once(Core.tokIs(Core.tokAt(input, i), t), g, q, dot, k, i, t, s, p, hi)
    case Some{Core.Nonterminal{+x, +need}}:
      call_once(pred, g, input, x, need, i, q, dot, k, s, p, hi)
    case None{}:
      leave_once(g, Gll.CKey{Gll.lhsOf(g, q), k}, i, Gll.emptyIf(dot, q, k, i, s), empty_once(dot, g, q, k, i, s, p))

# Taking descriptor d off the to-do list: the invariant holds, and nothing comes from d yet.
def take_once(+pred: Gll.Pred, +g: +List<Core.Production>, +input: +List<Nat>, d: Gll.Desc, +seen: +List<Gll.Desc>, +rest: +List<Gll.Desc>, +cs: +List<Gll.CKey>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, d <> rest, rs, ps, ys))
  -> {inv(g, Gll.step(d, pred, g, input, Gll.GState{seen, rest, cs, rs, ps, ys})) == True{} : Bool}:
  match d:
    case Gll.Desc{+q, +dot, +k, +i}:
      match p:
        case (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, h9)))))))):
          +dd = {Gll.Desc{q, dot, k, i} : Gll.Desc}
          +hs = Lemma.and_true_left(Gll.descIn(dd, seen), Run.subDescs(rest, seen), h1)
          +hn = Lemma.and_true_left(Bool.not(Gll.descIn(dd, rest)), dnodup(rest), h2)
          +hI = inv_join(g, seen, rest, cs, rs, ps, ys, (Lemma.and_true_right_side(Gll.descIn(dd, seen), Run.subDescs(rest, seen), h1),
            (Lemma.and_true_right_side(Bool.not(Gll.descIn(dd, rest)), dnodup(rest), h2),
             (all_done_tail(stepSrcs(ys), dd, seen, rest, h3), (h4, (all_done_tail(retSrcs(rs), dd, seen, rest, h5), (h6, (h7, (h8, h9)))))))))
          item_once(Gll.nthSym(Core.rhsOf(g, q), dot), pred, g, input, q, dot, k, i, Gll.GState{seen, rest, cs, rs, ps, ys}, {==},
            (hI, (Lemma.and_true_intro(Gll.descIn(dd, seen), Bool.not(Gll.descIn(dd, rest)), hs, hn),
              (all_done_head(stepSrcs(ys), dd, seen, rest, h3), all_done_head(retSrcs(rs), dd, seen, rest, h5)))))

# ======== THE LOOP ========

law run_once:
  for fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +input: +List<Nat>
  for s: Gll.GState
  for +h: {inv(g, s) == True{} : Bool}
  {inv(g, Gll.stateOf(Gll.run(fuel, pred, g, input, s))) == True{} : Bool}

def run_once(fuel, pred, g, input, s, h):
  match fuel s:
    case 0n Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      h
    case 1n+f Gll.GState{+seen, Nil{}, +cs, +rs, +ps, +ys}:
      h
    case 1n+f Gll.GState{+seen, Con{+d, +rest}, +cs, +rs, +ps, +ys}:
      run_once(f, pred, g, input, Gll.step(d, pred, g, input, Gll.GState{seen, rest, cs, rs, ps, ys}),
        take_once(pred, g, input, d, seen, rest, cs, rs, ps, ys, inv_split(g, seen, d <> rest, cs, rs, ps, ys, h)))

def once_parts(+g: +List<Core.Production>, +seen: +List<Gll.Desc>, +todo: +List<Gll.Desc>, +rs: +List<Gll.Ret>, +ps: +List<Gll.Pop>, +ys: +List<Core.Bsr>,
  p: Parts(g, seen, todo, rs, ps, ys)) -> {Core.once(ys) == True{} : Bool}:
  match p:
    case (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, h9)))))))):
      h9

def once_of(+g: +List<Core.Production>, s: Gll.GState, +h: {inv(g, s) == True{} : Bool}) -> {Core.once(Check.stepsOf(s)) == True{} : Bool}:
  match s:
    case Gll.GState{+seen, +todo, +cs, +rs, +ps, +ys}:
      once_parts(g, seen, todo, rs, ps, ys, inv_split(g, seen, todo, cs, rs, ps, ys, h))

# THE LAW: every run of the engine, with any predictor and any fuel, writes no step twice.
law gll_writes_once:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +g: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {Core.once(Check.stepsOf(Gll.stateOf(Gll.parseWith(fuel, pred, g, start, input)))) == True{} : Bool}

def gll_writes_once(fuel, pred, g, start, input):
  +s0 = {Gll.GState{[], [], [Gll.CKey{start, 0n}], [], [], []} : Gll.GState}
  +s1 = Gll.withDescs(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), s0)
  +f = after_facts(g, [], s0, s1, with_descs_once(Gll.productionsOf(g, pred, Core.tokAt(input, 0n), start, 0n, 0n), g, [], s0, {==}, {==}))
  once_of(g, Gll.stateOf(Gll.run(fuel, pred, g, input, s1)), run_once(fuel, pred, g, input, s1, Lemma.and_true_left(inv(g, s1), True{}, f)))
