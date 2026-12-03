import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_GLL.bend as G
import ./PROOF_LL1.bend as PL
import ./PROOF_COVER.bend as PC
import ./PROOF_PRUNE.bend as PP
import ./PROOF_INLINE.bend as PI
import ./PROOF_ABSTRACT.bend as PA

# GROUP IS A COVER. For productions ps = p₀ … of X, the grammar `group` makes (ps killed, X = B
# at |G|, B = β for the t-th of ps at |G| + 1 + t) covers G: it is what abstract makes when
# nothing is shared, so a parse tree maps as there (PROOF_ABSTRACT.bend, `mapA` with a = 0) and
# reads the same input; a node of B starts where its X does, so its own steps stand for the
# steps of the production of ps by Same.

# ======== THE RULES AT A POSITION ========

def sameFor(+g: +List<Core.Production>, +q: Nat, +nq: Nat) -> +List<C.Rule>:
  C.sameRules(List.length(&2, Core.Sym, Core.rhsOf(g, q)), nq, q)

def grulesOk(m: Maybe<&2, Nat>, +rules: +List<C.Rule>, +g: +List<Core.Production>, +q: Nat, +size: Nat, +t0: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+t}:
      PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+Nat.add(t, t0))), rules)

def grules_step(b: Bool, m: Maybe<&2, Nat>, +p: Nat, +rest: +List<Nat>, +g: +List<Core.Production>, +q: Nat, +size: Nat, +t0: Nat,
  +eb: {Nat.is_eq(q, p) == b : Bool},
  +ih: {grulesOk(m, C.groupRules(rest, g, size, 1n+t0), g, q, size, 1n+t0) == True{} : Bool})
  -> {grulesOk(PA.posHere(b, m), C.groupRules(p <> rest, g, size, t0), g, q, size, t0) == True{} : Bool}:
  match b:
    case True{}:
      +hd = {sameFor(g, p, Nat.add(size, 1n+t0)) : +List<C.Rule>}
      +tl = {C.groupRules(rest, g, size, 1n+t0) : +List<C.Rule>}
      +ep = Lemma.nat_eq_sound(q, p, eb)
      Equal.trans(Bool, PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+t0)), List.append(&2, C.Rule, hd, tl)), PI.rulesWithin(hd, List.append(&2, C.Rule, hd, tl)), True{},
        Equal.cong(Nat, Bool, v => PI.rulesWithin(sameFor(g, v, Nat.add(size, 1n+t0)), List.append(&2, C.Rule, hd, tl)), q, p, ep),
        PI.within_app_left(hd, hd, tl, PI.within_refl(hd)))
    case False{}:
      match m:
        case None{}:
          {==}
        case Some{+t}:
          +hd = {sameFor(g, p, Nat.add(size, 1n+t0)) : +List<C.Rule>}
          +tl = {C.groupRules(rest, g, size, 1n+t0) : +List<C.Rule>}
          +e = Equal.cong(Nat, Bool, v => PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+v)), tl), 1n+Nat.add(t, t0), Nat.add(t, 1n+t0), Equal.sym(Nat, Nat.add(t, 1n+t0), 1n+Nat.add(t, t0), Lemma.add_succ_right(t, t0)))
          PI.within_app_right(sameFor(g, q, Nat.add(size, 1n+(1n+Nat.add(t, t0)))), hd, tl,
            Equal.trans(Bool, PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+(1n+Nat.add(t, t0)))), tl), PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+Nat.add(t, 1n+t0))), tl), True{}, e, ih))

law grules_at:
  for ps: +List<Nat>
  for +g: +List<Core.Production>
  for +q: Nat
  for +size: Nat
  for +t0: Nat
  {grulesOk(PA.posIn(ps, q), C.groupRules(ps, g, size, t0), g, q, size, t0) == True{} : Bool}

def grules_at(ps, g, q, size, t0):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      grules_step(Nat.is_eq(q, p), PA.posIn(rest, q), p, rest, g, q, size, t0, {==}, grules_at(rest, g, q, size, 1n+t0))

law app_nil_T:
  for xs: +List<Core.Tree>
  {List.append(&2, Core.Tree, xs, []) == xs : +List<Core.Tree>}

def app_nil_T(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(+List<Core.Tree>, +List<Core.Tree>, v => x <> v, List.append(&2, Core.Tree, rest, []), rest, app_nil_T(rest))

# ======== ONE NODE OF ps ========

# B's own steps are the node's own steps (Same), also for an empty β (its step at dot 0).
def own_G(ch: +List<Core.Tree>, +q: Nat, +nq: Nat, +ps: +List<Nat>, +size: Nat, +rules: +List<C.Rule>, +k: Nat, +set: +List<Core.Bsr>,
  +hn: {C.below(nq, size) == False{} : Bool},
  +hr: {PI.rulesWithin(C.sameRules(List.length(&2, Core.Tree, ch), nq, q), rules) == True{} : Bool},
  +ho: {Core.allIn(Core.own(nq, PA.mapA(ch, ps, size, 0n), 0n, k, k), set) == True{} : Bool})
  -> {Core.allIn(Core.own(q, ch, 0n, k, k), C.lift(C.StepMap{size, rules}, set)) == True{} : Bool}:
  match ch:
    case Nil{}:
      +lift = {C.lift(C.StepMap{size, rules}, set) : +List<Core.Bsr>}
      +hx = Lemma.and_true_left(Core.member(Core.Bsr{nq, 0n, k, k, k}, set), True{}, ho)
      +hx2 = Equal.trans(Bool, Core.member(Core.Bsr{nq, 0n, k, k, Nat.add(k, 0n)}, set), Core.member(Core.Bsr{nq, 0n, k, k, k}, set), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{nq, 0n, k, k, v}, set), Nat.add(k, 0n), k, Lemma.add_zero_right(k)), hx)
      +hrr = Lemma.and_true_left(PI.ruleIn(C.Rule{nq, 0n, q, 0n, C.Same{}}, rules), True{}, hr)
      +m = PI.same_in_lift(size, rules, nq, 0n, k, k, 0n, 0n, set, q, 0n, hx2, hrr, hn, {==})
      +m2 = Equal.trans(Bool, Core.member(Core.Bsr{q, 0n, k, k, k}, lift), Core.member(Core.Bsr{q, 0n, k, k, Nat.add(k, 0n)}, lift), True{},
        Equal.cong(Nat, Bool, v => Core.member(Core.Bsr{q, 0n, k, k, v}, lift), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Lemma.add_zero_right(k))), m)
      Lemma.and_true_intro(Core.member(Core.Bsr{q, 0n, k, k, k}, lift), True{}, m2, {==})
    case Con{+c1, +cr}:
      +mch = {PA.mapA(c1 <> cr, ps, size, 0n) : +List<Core.Tree>}
      +hs = Equal.trans(Bool, Core.allIn(Core.own(nq, List.append(&2, Core.Tree, mch, []), 0n, k, k), set), Core.allIn(Core.own(nq, mch, 0n, k, k), set), True{},
        Equal.cong(+List<Core.Tree>, Bool, v => Core.allIn(Core.own(nq, v, 0n, k, k), set), List.append(&2, Core.Tree, mch, []), mch, app_nil_T(mch)), ho)
      PA.walk_same_A(cr, c1, [], q, nq, ps, size, 0n, rules, 0n, 0n, k, k, set, hn, hs, hr)

# A node of the t-th of ps: X = B with B's node holding the children.
def spliced_G(+q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +ps: +List<Nat>, +size: Nat, +k: Nat, +t: Nat,
  +hr: {PI.rulesWithin(C.sameRules(List.length(&2, Core.Tree, ch), Nat.add(size, 1n+t), q), C.groupRules(ps, g, size, 0n)) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)}, Core.steps(PA.mapA(ch, ps, size, 0n), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)}, Core.steps(PA.mapA(ts, ps, size, 0n), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)},
       Core.steps(PA.spliceA(Some{t}, q, PA.mapA(ch, ps, size, 0n), size, 0n) <> PA.mapA(ts, ps, size, 0n), k))) == True{} : Bool}:
  +rules = {C.groupRules(ps, g, size, 0n) : +List<C.Rule>}
  +m = {C.StepMap{size, rules} : C.StepMap}
  +mch = {PA.mapA(ch, ps, size, 0n) : +List<Core.Tree>}
  +mts = {PA.mapA(ts, ps, size, 0n) : +List<Core.Tree>}
  +nq = {Nat.add(size, 1n+t) : Nat}
  +nn = {Core.Node{nq, mch} : Core.Tree}
  +wG = {Core.width(Core.Node{q, ch}) : Nat}
  +wF = {Core.width(Core.Node{size, [nn]}) : Nat}
  +oF = {Core.own(size, [nn], 0n, k, k) : +List<Core.Bsr>}
  +sN = {Core.steps([nn], k) : +List<Core.Bsr>}
  +tF = {Core.steps(mts, Nat.add(k, wF)) : +List<Core.Bsr>}
  +sf = {List.append(&2, Core.Bsr, oF, List.append(&2, Core.Bsr, sN, tF)) : +List<Core.Bsr>}
  +ls = {C.lift(m, sf) : +List<Core.Bsr>}
  +hsN = PC.all_in_weaken_right(sN, oF, List.append(&2, Core.Bsr, sN, tF), PC.all_in_weaken_left(sN, sN, tF, PL.all_in_refl(sN)))
  +htF = PC.all_in_weaken_right(tF, oF, List.append(&2, Core.Bsr, sN, tF), PC.all_in_weaken_right(tF, sN, tF, PL.all_in_refl(tF)))
  +oN = {Core.own(nq, mch, 0n, k, k) : +List<Core.Bsr>}
  +sM = {Core.steps(mch, k) : +List<Core.Bsr>}
  +hoN = PP.in_app_left(oN, List.append(&2, Core.Bsr, sM, []), sf, hsN)
  +hM = PP.in_app_left(sM, [], sf, PP.in_app_right(oN, List.append(&2, Core.Bsr, sM, []), sf, hsN))
  # the node's own steps, from B's
  +hA = own_G(ch, q, nq, ps, size, rules, k, sf, PI.below_new(size, 1n+t), hr, hoN)
  # the children
  +hB = PC.all_in_trans(Core.steps(ch, k), C.lift(m, sM), ls, ihc, PC.lift_mono(m, sM, sf, hM))
  # what follows the node
  +ew = PA.splice_width_A(Some{t}, q, mch, ch, size, 0n, PA.map_leaves_A(ch, ps, size, 0n))
  +htF2 = Equal.trans(Bool, Core.allIn(Core.steps(mts, Nat.add(k, wG)), sf), Core.allIn(tF, sf), True{},
    Equal.cong(Nat, Bool, v => Core.allIn(Core.steps(mts, Nat.add(k, v)), sf), wG, wF, Equal.sym(Nat, wF, wG, ew)), htF)
  +hE = PC.all_in_trans(Core.steps(ts, Nat.add(k, wG)), C.lift(m, Core.steps(mts, Nat.add(k, wG))), ls, iht, PC.lift_mono(m, Core.steps(mts, Nat.add(k, wG)), sf, htF2))
  G.all_in_app(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG))), ls, hA,
    G.all_in_app(Core.steps(ch, k), Core.steps(ts, Nat.add(k, wG)), ls, hB, hE))

# One node: kept (not among ps), or grouped.
def node_steps_G(pos: Maybe<&2, Nat>, +q: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +g: +List<Core.Production>, +ps: +List<Nat>, +size: Nat, +k: Nat,
  +eq: {PA.posIn(ps, q) == pos : Maybe<&2, Nat>},
  +ho: {PA.headOkA(pos, ch, g, q, 0n) == True{} : Bool},
  +hb: {C.below(q, size) == True{} : Bool},
  +ihc: {Core.allIn(Core.steps(ch, k), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)}, Core.steps(PA.mapA(ch, ps, size, 0n), k))) == True{} : Bool},
  +iht: {Core.allIn(Core.steps(ts, Nat.add(k, Core.width(Core.Node{q, ch}))), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)}, Core.steps(PA.mapA(ts, ps, size, 0n), Nat.add(k, Core.width(Core.Node{q, ch}))))) == True{} : Bool})
  -> {Core.allIn(Core.steps(Core.Node{q, ch} <> ts, k), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)},
       Core.steps(PA.spliceA(pos, q, PA.mapA(ch, ps, size, 0n), size, 0n) <> PA.mapA(ts, ps, size, 0n), k))) == True{} : Bool}:
  match pos:
    case None{}:
      PI.kept(q, ch, ts, PA.mapA(ch, ps, size, 0n), PA.mapA(ts, ps, size, 0n), k, size, C.groupRules(ps, g, size, 0n), hb, ihc, iht,
        PA.own_map_A(q, ch, 0n, k, k, ps, size, 0n), PI.width_eq(q, q, PA.mapA(ch, ps, size, 0n), ch, PA.map_leaves_A(ch, ps, size, 0n)))
    case Some{+t}:
      +rules = {C.groupRules(ps, g, size, 0n) : +List<C.Rule>}
      +ro = Equal.trans(Bool, grulesOk(Some{t}, rules, g, q, size, 0n), grulesOk(PA.posIn(ps, q), rules, g, q, size, 0n), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => grulesOk(v, rules, g, q, size, 0n), Some{t}, PA.posIn(ps, q), Equal.sym(Maybe<&2, Nat>, PA.posIn(ps, q), Some{t}, eq)), grules_at(ps, g, q, size, 0n))
      +hr = Equal.trans(Bool, PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+t)), rules), PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+Nat.add(t, 0n))), rules), True{},
        Equal.cong(Nat, Bool, v => PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+v)), rules), t, Nat.add(t, 0n), Equal.sym(Nat, Nat.add(t, 0n), t, Lemma.add_zero_right(t))), ro)
      +e1b = {Nat.is_eq(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q))) : Bool}
      +hlen = Lemma.nat_eq_sound(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q)), Lemma.and_true_left(e1b, Nat.is_eq(List.length(&2, Core.Tree, PA.takeT(0n, ch)), 0n), ho))
      +hr2 = Equal.trans(Bool, PI.rulesWithin(C.sameRules(List.length(&2, Core.Tree, ch), Nat.add(size, 1n+t), q), rules), PI.rulesWithin(sameFor(g, q, Nat.add(size, 1n+t)), rules), True{},
        Equal.cong(Nat, Bool, v => PI.rulesWithin(C.sameRules(v, Nat.add(size, 1n+t), q), rules), List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q)), hlen), hr)
      spliced_G(q, ch, ts, g, ps, size, k, t, hr2, ihc, iht)

# THE STEPS OF A GOOD FOREST ARE AMONG ITS IMAGE'S STEPS, CARRIED BACK.
law map_steps_G:
  for f: +List<Core.Tree>
  for +g: +List<Core.Production>
  for +ps: +List<Nat>
  for +size: Nat
  for +k: Nat
  for +hg: {PA.goodA(f, g, ps, 0n, size) == True{} : Bool}
  {Core.allIn(Core.steps(f, k), C.lift(C.StepMap{size, C.groupRules(ps, g, size, 0n)}, Core.steps(PA.mapA(f, ps, size, 0n), k))) == True{} : Bool}

def map_steps_G(f, g, ps, size, k, hg):
  match f:
    case Nil{}:
      {==}
    case Con{Core.Leaf{+b}, +ts}:
      map_steps_G(ts, g, ps, size, 1n+k, hg)
    case Con{Core.Node{+q, +ch}, +ts}:
      +bb = {C.below(q, size) : Bool}
      +h = {PA.headOkA(PA.posIn(ps, q), ch, g, q, 0n) : Bool}
      +gc = {PA.goodA(ch, g, ps, 0n, size) : Bool}
      +gt = {PA.goodA(ts, g, ps, 0n, size) : Bool}
      +hbh = Lemma.and_true_left(Bool.and(bb, h), Bool.and(gc, gt), hg)
      +hgg = Lemma.and_true_right_side(Bool.and(bb, h), Bool.and(gc, gt), hg)
      node_steps_G(PA.posIn(ps, q), q, ch, ts, g, ps, size, k, {==}, Lemma.and_true_right_side(bb, h, hbh), Lemma.and_true_left(bb, h, hbh),
        map_steps_G(ch, g, ps, size, k, Lemma.and_true_left(gc, gt, hgg)),
        map_steps_G(ts, g, ps, size, Nat.add(k, Core.width(Core.Node{q, ch})), Lemma.and_true_right_side(gc, gt, hgg)))

# ======== A PARSE TREE OF G IS GOOD ========

def head_good_G(pos: Maybe<&2, Nat>, +q: Nat, +ch: +List<Core.Tree>, +g: +List<Core.Production>, +input: +List<Nat>, +k: Nat,
  +rc: {Core.reads(ch, g, Core.rhsOf(g, q), input, k) == True{} : Bool})
  -> {PA.headOkA(pos, ch, g, q, 0n) == True{} : Bool}:
  match pos:
    case None{}:
      {==}
    case Some{+t}:
      +hlen = PP.reads_length(ch, Core.rhsOf(g, q), g, input, k, rc)
      Lemma.and_true_intro(Nat.is_eq(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q))), Nat.is_eq(List.length(&2, Core.Tree, PA.takeT(0n, ch)), 0n),
        PI.eq_of_len(List.length(&2, Core.Tree, ch), List.length(&2, Core.Sym, Core.rhsOf(g, q)), hlen), {==})

law reads_good_G:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +g: +List<Core.Production>
  for +ps: +List<Nat>
  for +input: +List<Nat>
  for +k: Nat
  for +r: {Core.reads(f, g, items, input, k) == True{} : Bool}
  {PA.goodA(f, g, ps, 0n, List.length(&2, Core.Production, g)) == True{} : Bool}

def reads_good_G(f, items, g, ps, input, k, r):
  match f items:
    case Nil{} _:
      {==}
    case Con{Core.Leaf{+b}, +ts} Nil{}:
      Empty.absurd({PA.goodA(Core.Leaf{b} <> ts, g, ps, 0n, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Nonterminal{+y, +need}, +more}:
      Empty.absurd({PA.goodA(Core.Leaf{b} <> ts, g, ps, 0n, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+b}, +ts} Con{Core.Terminal{+tt}, +more}:
      +m2 = {Bool.and(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k)) : Bool}
      +r2 = Lemma.and_true_right_side(Nat.is_eq(b, tt), m2, r)
      reads_good_G(ts, more, g, ps, input, 1n+k, Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), b), Core.reads(ts, g, more, input, 1n+k), r2))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({PA.goodA(Core.Node{q, ch} <> ts, g, ps, 0n, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+tt}, +more}:
      Empty.absurd({PA.goodA(Core.Node{q, ch} <> ts, g, ps, 0n, List.length(&2, Core.Production, g)) == True{} : Bool}, Lemma.false_is_not_true(r))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+id, +need}, +more}:
      +size = {List.length(&2, Core.Production, g) : Nat}
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +own = {Bool.and(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k)) : Bool}
      +ok = Lemma.and_true_left(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, g, more, input, Nat.add(k, w)), r)
      +o2 = Lemma.and_true_left(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +rc = Lemma.and_true_right_side(Bool.and(Core.lhsIs(g, q, id), Core.needOk(need, w)), Core.reads(ch, g, Core.rhsOf(g, q), input, k), ok)
      +bb = {C.below(q, size) : Bool}
      +h = {PA.headOkA(PA.posIn(ps, q), ch, g, q, 0n) : Bool}
      +gc = {PA.goodA(ch, g, ps, 0n, size) : Bool}
      +gt = {PA.goodA(ts, g, ps, 0n, size) : Bool}
      Lemma.and_true_intro(Bool.and(bb, h), Bool.and(gc, gt),
        Lemma.and_true_intro(bb, h, PI.lhs_bound(g, q, id, Lemma.and_true_left(Core.lhsIs(g, q, id), Core.needOk(need, w), o2)),
          head_good_G(PA.posIn(ps, q), q, ch, g, input, k, rc)),
        Lemma.and_true_intro(gc, gt, reads_good_G(ch, Core.rhsOf(g, q), g, ps, input, k, rc),
          reads_good_G(ts, more, g, ps, input, Nat.add(k, w), rt)))

# ======== GROUP IS A COVER ========

def group_tree(+g: +List<Core.Production>, +start: Nat, +x: Nat, +p0: Nat, +rest: +List<Nat>, +b: Nat, +dead: Nat,
  +hs: {C.shares(p0 <> rest, g, x, 0n, []) == True{} : Bool},
  +input: +List<Nat>, tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree))
  -> &other: Core.Tree -> Core.ParseTree(C.abstracted(g, x, p0, rest, 0n, b, dead), start, input, other) &
       {Core.allIn(Core.steps([tree], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.groupRules(p0 <> rest, g, List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool}:
  match tree:
    case Core.Leaf{+lb}:
      match pt:
        case (+r, l):
          Empty.absurd(&other: Core.Tree -> Core.ParseTree(C.abstracted(g, x, p0, rest, 0n, b, dead), start, input, other) &
            {Core.allIn(Core.steps([Core.Leaf{lb}], 0n), C.liftChain([C.StepMap{List.length(&2, Core.Production, g), C.groupRules(p0 <> rest, g, List.length(&2, Core.Production, g), 0n)}], Core.steps([other], 0n))) == True{} : Bool},
            Lemma.false_is_not_true(r))
    case Core.Node{+q, +ch}:
      match pt:
        case (+r, +l):
          +ps = {p0 <> rest : +List<Nat>}
          +size = {List.length(&2, Core.Production, g) : Nat}
          +t = {Core.Node{q, ch} : Core.Tree}
          +other = {PA.spliceA(PA.posIn(ps, q), q, PA.mapA(ch, ps, size, 0n), size, 0n) : Core.Tree}
          +items = {[Core.Nonterminal{start, Core.Anything{}}] : +List<Core.Sym>}
          +rF = PA.map_reads_A([t], items, g, x, p0, rest, 0n, b, dead, input, 0n, hs, r)
          +lF = Equal.trans(Nat, List.length(&2, Nat, Core.leaves([other])), List.length(&2, Nat, Core.leaves([t])), List.length(&2, Nat, input),
            Equal.cong(+List<Nat>, Nat, v => List.length(&2, Nat, v), Core.leaves([other]), Core.leaves([t]), PA.map_leaves_A([t], ps, size, 0n)), l)
          +st = map_steps_G([t], g, ps, size, 0n, reads_good_G([t], items, g, ps, input, 0n, r))
          (other, ((rF, lF), st))

# GROUP IS A COVER: for productions p0 rest of X, F covers G through the group's map. B and
# dead need not be fresh.
law group_covers:
  for +g: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +p0: Nat
  for +rest: +List<Nat>
  for +b: Nat
  for +dead: Nat
  for +hs: {C.shares(p0 <> rest, g, x, 0n, []) == True{} : Bool}
  C.Covers(g, start, C.abstracted(g, x, p0, rest, 0n, b, dead), start, [C.StepMap{List.length(&2, Core.Production, g), C.groupRules(p0 <> rest, g, List.length(&2, Core.Production, g), 0n)}])

def group_covers(g, start, x, p0, rest, b, dead, hs):
  input => tree => pt => group_tree(g, start, x, p0, rest, b, dead, hs, input, tree, pt)
