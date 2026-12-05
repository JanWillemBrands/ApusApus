import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./NEED.bend as N
import ./PROOF_GLL.bend as G
import ./SETS.bend as Sets
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./PROOF_PRUNE.bend as P
import ./PROOF_LL1.bend as L
import ./PROOF_TABLES.bend as PT
import ./PROOF_DECIDE.bend as D
import ./PROOF_PREDICT.bend as PPr
import ./PROOF_RULE.bend as Rule

# A STATE CLOSED BY NEED HAS EVERY STEP OF EVERY PARSE TREE whose nodes the predictor admits by
# their needs. The walk of PROOF_GLL.bend, with one change: a node's production is started by the
# seeds its caller's return edge asks for, by the need of the occurrence it called, instead of
# the seeds of its cluster.

# ======== FROM THE CHECK TO SINGLE FACTS ========

def nd_descs(+npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState,
  +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool}) -> {Check.allDescs(Check.seenOf(s), grammar, input, s) == True{} : Bool}:
  Lemma.and_true_left(Check.allDescs(Check.seenOf(s), grammar, input, s), Bool.and(N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), N.allSeeded(Check.returnsOf(s), npred, grammar, input, s)), hc)

def nd_returns(+npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState,
  +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool}) -> {N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s) == True{} : Bool}:
  +r = Lemma.and_true_right_side(Check.allDescs(Check.seenOf(s), grammar, input, s), Bool.and(N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), N.allSeeded(Check.returnsOf(s), npred, grammar, input, s)), hc)
  Lemma.and_true_left(N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), N.allSeeded(Check.returnsOf(s), npred, grammar, input, s), r)

def nd_seeded(+npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState,
  +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool}) -> {N.allSeeded(Check.returnsOf(s), npred, grammar, input, s) == True{} : Bool}:
  +r = Lemma.and_true_right_side(Check.allDescs(Check.seenOf(s), grammar, input, s), Bool.and(N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), N.allSeeded(Check.returnsOf(s), npred, grammar, input, s)), hc)
  Lemma.and_true_right_side(N.allReturnsN(Check.returnsOf(s), npred, grammar, input, Check.popsOf(s), s), N.allSeeded(Check.returnsOf(s), npred, grammar, input, s), r)

# ---- A return edge has its seeds ----

def seeds_pick(+key: Gll.CKey, +edge: Gll.Edge, +k2: Gll.CKey, +e2: Gll.Edge, +rest: +List<Gll.Ret>, +npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState,
  cases: Either<{Bool.and(Gll.keyEq(key, k2), Check.edgeEq(edge, e2)) == True{} : Bool}, {Check.retIn(key, edge, rest) == True{} : Bool}>,
  +here: {N.edgeSeeds(grammar, npred, input, k2, e2, s) == True{} : Bool},
  later: {Check.retIn(key, edge, rest) == True{} : Bool} -> {N.edgeSeeds(grammar, npred, input, key, edge, s) == True{} : Bool})
  -> {N.edgeSeeds(grammar, npred, input, key, edge, s) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      +ek = G.key_eq_sound(key, k2, Lemma.and_true_left(Gll.keyEq(key, k2), Check.edgeEq(edge, e2), e))
      +ee = G.edge_eq_sound(edge, e2, Lemma.and_true_right_side(Gll.keyEq(key, k2), Check.edgeEq(edge, e2), e))
      %Equal.sym(Gll.CKey, key, k2, ek) : {N.edgeSeeds(grammar, npred, input, _, edge, s) == True{} : Bool}
      %Equal.sym(Gll.Edge, edge, e2, ee) : {N.edgeSeeds(grammar, npred, input, k2, _, s) == True{} : Bool}
      here
    case Inr{m}:
      later(m)

law ret_seeds:
  for rs: +List<Gll.Ret>
  for +key: Gll.CKey
  for +edge: Gll.Edge
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +all: {N.allSeeded(rs, npred, grammar, input, s) == True{} : Bool}
  for +m: {Check.retIn(key, edge, rs) == True{} : Bool}
  {N.edgeSeeds(grammar, npred, input, key, edge, s) == True{} : Bool}

def ret_seeds(rs, key, edge, npred, grammar, input, s, all, m):
  match rs:
    case Nil{}:
      Empty.absurd({N.edgeSeeds(grammar, npred, input, key, edge, s) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{Gll.Ret{+k2, +e2}, +rest}:
      +mine = {N.edgeSeeds(grammar, npred, input, k2, e2, s) : Bool}
      seeds_pick(key, edge, k2, e2, rest, npred, grammar, input, s, Lemma.or_true_cases(Bool.and(Gll.keyEq(key, k2), Check.edgeEq(edge, e2)), Check.retIn(key, edge, rest), m),
        Lemma.and_true_left(mine, N.allSeeded(rest, npred, grammar, input, s), all),
        later => ret_seeds(rest, key, edge, npred, grammar, input, s, Lemma.and_true_right_side(mine, N.allSeeded(rest, npred, grammar, input, s), all), later))

# ---- An admitted production is seeded ----

law seed_seen_n:
  for g: +List<Core.Production>
  for q: Nat
  for +x: Nat
  for +base: Nat
  for +i: Nat
  for +s: Gll.GState
  for +npred: N.NPred
  for +need: Core.Need
  for +tok: Maybe<&2, Nat>
  for +h: {Core.lhsIs(g, q, x) == True{} : Bool}
  for +ha: {N.admitsBy(npred, need, Nat.add(base, q), tok) == True{} : Bool}
  for +all: {Check.allSeen(N.productionsBy(g, npred, need, tok, x, base, i), s) == True{} : Bool}
  {Check.seenIn(Gll.Desc{Nat.add(base, q), 0n, i, i}, s) == True{} : Bool}

def seed_seen_n(g, q, x, base, i, s, npred, need, tok, h, ha, all):
  match g q:
    case Nil{} +q0:
      Empty.absurd({Check.seenIn(Gll.Desc{Nat.add(base, q0), 0n, i, i}, s) == True{} : Bool}, Lemma.false_is_not_true(h))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      +ha0 = {(%Lemma.add_zero_right(base) : {N.admitsBy(npred, need, _, tok) == True{} : Bool}
        ha) : {N.admitsBy(npred, need, base, tok) == True{} : Bool}}
      %Equal.sym(Nat, Nat.add(base, 0n), base, Lemma.add_zero_right(base)) : {Check.seenIn(Gll.Desc{_, 0n, i, i}, s) == True{} : Bool}
      G.keep_here(Bool.and(N.admitsBy(npred, need, base, tok), Nat.is_eq(lhs, x)), Gll.Desc{base, 0n, i, i}, N.productionsBy(rest, npred, need, tok, x, 1n+base, i), s,
        Lemma.and_true_intro(N.admitsBy(npred, need, base, tok), Nat.is_eq(lhs, x), ha0, h), all)
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      +ha1 = {(%Lemma.add_succ_right(base, n) : {N.admitsBy(npred, need, _, tok) == True{} : Bool}
        ha) : {N.admitsBy(npred, need, 1n+Nat.add(base, n), tok) == True{} : Bool}}
      %Equal.sym(Nat, Nat.add(base, 1n+n), 1n+Nat.add(base, n), Lemma.add_succ_right(base, n)) : {Check.seenIn(Gll.Desc{_, 0n, i, i}, s) == True{} : Bool}
      seed_seen_n(rest, n, x, 1n+base, i, s, npred, need, tok, h, ha1, G.keep_rest(Bool.and(N.admitsBy(npred, need, base, tok), Nat.is_eq(lhs, x)), Gll.Desc{base, 0n, i, i}, N.productionsBy(rest, npred, need, tok, x, 1n+base, i), s, all))

# ---- A return edge at a pop ----

def ret_pick_n(+key: Gll.CKey, +edge: Gll.Edge, +k2: Gll.CKey, +e2: Gll.Edge, +rest: +List<Gll.Ret>, +npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +pops: +List<Gll.Pop>, +s: Gll.GState,
  cases: Either<{Bool.and(Gll.keyEq(key, k2), Check.edgeEq(edge, e2)) == True{} : Bool}, {Check.retIn(key, edge, rest) == True{} : Bool}>,
  +here: {N.edgePopsN(pops, npred, grammar, input, k2, e2, s) == True{} : Bool},
  later: {Check.retIn(key, edge, rest) == True{} : Bool} -> {N.edgePopsN(pops, npred, grammar, input, key, edge, s) == True{} : Bool})
  -> {N.edgePopsN(pops, npred, grammar, input, key, edge, s) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      +ek = G.key_eq_sound(key, k2, Lemma.and_true_left(Gll.keyEq(key, k2), Check.edgeEq(edge, e2), e))
      +ee = G.edge_eq_sound(edge, e2, Lemma.and_true_right_side(Gll.keyEq(key, k2), Check.edgeEq(edge, e2), e))
      %Equal.sym(Gll.CKey, key, k2, ek) : {N.edgePopsN(pops, npred, grammar, input, _, edge, s) == True{} : Bool}
      %Equal.sym(Gll.Edge, edge, e2, ee) : {N.edgePopsN(pops, npred, grammar, input, k2, _, s) == True{} : Bool}
      here
    case Inr{m}:
      later(m)

law ret_ok_n:
  for rs: +List<Gll.Ret>
  for +key: Gll.CKey
  for +edge: Gll.Edge
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +pops: +List<Gll.Pop>
  for +s: Gll.GState
  for +all: {N.allReturnsN(rs, npred, grammar, input, pops, s) == True{} : Bool}
  for +m: {Check.retIn(key, edge, rs) == True{} : Bool}
  {N.edgePopsN(pops, npred, grammar, input, key, edge, s) == True{} : Bool}

def ret_ok_n(rs, key, edge, npred, grammar, input, pops, s, all, m):
  match rs:
    case Nil{}:
      Empty.absurd({N.edgePopsN(pops, npred, grammar, input, key, edge, s) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{Gll.Ret{+k2, +e2}, +rest}:
      +mine = {N.edgePopsN(pops, npred, grammar, input, k2, e2, s) : Bool}
      ret_pick_n(key, edge, k2, e2, rest, npred, grammar, input, pops, s, Lemma.or_true_cases(Bool.and(Gll.keyEq(key, k2), Check.edgeEq(edge, e2)), Check.retIn(key, edge, rest), m),
        Lemma.and_true_left(mine, N.allReturnsN(rest, npred, grammar, input, pops, s), all),
        later => ret_ok_n(rest, key, edge, npred, grammar, input, pops, s, Lemma.and_true_right_side(mine, N.allReturnsN(rest, npred, grammar, input, pops, s), all), later))

law hit_true_n:
  for b: Bool
  for +edge: Gll.Edge
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +kc: Nat
  for +j: Nat
  for +s: Gll.GState
  for +eb: {b == True{} : Bool}
  for +h: {N.hitOkN(b, edge, npred, grammar, input, kc, j, s) == True{} : Bool}
  {N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool}

def hit_true_n(b, edge, npred, grammar, input, kc, j, s, eb, h):
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd({N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool}, Lemma.false_is_not_true(eb))

def pop_pick_n(+x: Nat, +kc: Nat, +edge: Gll.Edge, +j: Nat, +k2: Gll.CKey, +j2: Nat, +rest: +List<Gll.Pop>, +npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState,
  cases: Either<{Bool.and(Gll.keyEq(Gll.CKey{x, kc}, k2), Nat.is_eq(j, j2)) == True{} : Bool}, {Gll.popIn(Gll.CKey{x, kc}, j, rest) == True{} : Bool}>,
  +here: {N.hitOkN(Gll.keyEq(Gll.CKey{x, kc}, k2), edge, npred, grammar, input, kc, j2, s) == True{} : Bool},
  later: {Gll.popIn(Gll.CKey{x, kc}, j, rest) == True{} : Bool} -> {N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool})
  -> {N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool}:
  match cases:
    case Inl{+e}:
      +hk = Lemma.and_true_left(Gll.keyEq(Gll.CKey{x, kc}, k2), Nat.is_eq(j, j2), e)
      +ej = Lemma.nat_eq_sound(j, j2, Lemma.and_true_right_side(Gll.keyEq(Gll.CKey{x, kc}, k2), Nat.is_eq(j, j2), e))
      %Equal.sym(Nat, j, j2, ej) : {N.edgeOkN(edge, npred, grammar, input, kc, _, s) == True{} : Bool}
      hit_true_n(Gll.keyEq(Gll.CKey{x, kc}, k2), edge, npred, grammar, input, kc, j2, s, hk, here)
    case Inr{m}:
      later(m)

law pop_ok_n:
  for ps: +List<Gll.Pop>
  for +x: Nat
  for +kc: Nat
  for +edge: Gll.Edge
  for +j: Nat
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +all: {N.edgePopsN(ps, npred, grammar, input, Gll.CKey{x, kc}, edge, s) == True{} : Bool}
  for +m: {Gll.popIn(Gll.CKey{x, kc}, j, ps) == True{} : Bool}
  {N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool}

def pop_ok_n(ps, x, kc, edge, j, npred, grammar, input, s, all, m):
  match ps:
    case Nil{}:
      Empty.absurd({N.edgeOkN(edge, npred, grammar, input, kc, j, s) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{Gll.Pop{+k2, +j2}, +rest}:
      +mine = {N.hitOkN(Gll.keyEq(Gll.CKey{x, kc}, k2), edge, npred, grammar, input, kc, j2, s) : Bool}
      pop_pick_n(x, kc, edge, j, k2, j2, rest, npred, grammar, input, s, Lemma.or_true_cases(Bool.and(Gll.keyEq(Gll.CKey{x, kc}, k2), Nat.is_eq(j, j2)), Gll.popIn(Gll.CKey{x, kc}, j, rest), m),
        Lemma.and_true_left(mine, N.edgePopsN(rest, npred, grammar, input, Gll.CKey{x, kc}, edge, s), all),
        later => pop_ok_n(rest, x, kc, edge, j, npred, grammar, input, s, Lemma.and_true_right_side(mine, N.edgePopsN(rest, npred, grammar, input, Gll.CKey{x, kc}, edge, s), all), later))

# ======== THE WALK ========

def node_rest_n(+npred: N.NPred, +grammar: +List<Core.Production>, +input: +List<Nat>, +s: Gll.GState, +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool},
  +q: Nat, +ks: Nat, +q2: Nat, +ch: +List<Core.Tree>, +ts: +List<Core.Tree>, +d: Nat, +k: Nat, +x: Nat, +need: Core.Need, +rest: +List<Core.Sym>,
  +ie: {G.dropFrom(d, Core.rhsOf(grammar, q)) == Core.Nonterminal{x, need} <> rest : +List<Core.Sym>},
  +lhs: {Core.lhsIs(grammar, q2, x) == True{} : Bool},
  +nk: {Core.needOk(need, Core.width(Core.Node{q2, ch})) == True{} : Bool},
  +rt: {Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)) == True{} : Bool},
  +hk: {N.contAdmits(npred, q, 1n+d, Core.tokAt(input, Nat.add(k, Core.width(Core.Node{q2, ch})))) == True{} : Bool},
  below: G.Walked(grammar, s, q2, k, ch, 0n, k),
  recTs: {Check.seenIn(Gll.Desc{q, 1n+d, ks, Nat.add(k, Core.width(Core.Node{q2, ch}))}, s) == True{} : Bool} -> G.Walked(grammar, s, q, ks, ts, 1n+d, Nat.add(k, Core.width(Core.Node{q2, ch}))))
  -> G.Walked(grammar, s, q, ks, Core.Node{q2, ch} <> ts, d, k):
  match below:
    case (oc, (sc, pc)):
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +edge = {Gll.Edge{q, d, ks} : Gll.Edge}
      +ep = ret_ok_n(Check.returnsOf(s), Gll.CKey{x, k}, edge, npred, grammar, input, Check.popsOf(s), s, nd_returns(npred, grammar, input, s, hc), rt)
      +eo = pop_ok_n(Check.popsOf(s), x, k, edge, far, npred, grammar, input, s, ep, G.pop_at(grammar, s, q2, x, ch, k, lhs, pc))
      +nh = G.need_here(grammar, q, d, x, need, rest, k, Core.width(Core.Node{q2, ch}), ie, nk)
      +nb = {Bool.and(Gll.needHolds(Gll.needAt(grammar, q, d), k, far), N.contAdmits(npred, q, 1n+d, Core.tokAt(input, far))) : Bool}
      +both = G.resume_parts(nb, q, d, ks, k, far, s, Lemma.and_true_intro(Gll.needHolds(Gll.needAt(grammar, q, d), k, far), N.contAdmits(npred, q, 1n+d, Core.tokAt(input, far)), nh, hk), eo)
      +seen = Lemma.and_true_left(Check.seenIn(Gll.Desc{q, 1n+d, ks, far}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), both)
      +step = Lemma.and_true_right_side(Check.seenIn(Gll.Desc{q, 1n+d, ks, far}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, far}, s), both)
      G.node_join(grammar, s, q, ks, q2, ch, ts, d, k, step, oc, sc, recTs(seen))


law walk_n:
  for f: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +input: +List<Nat>
  for +s: Gll.GState
  for +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool}
  for +q: Nat
  for +d: Nat
  for +ks: Nat
  for +k: Nat
  for +ie: {G.dropFrom(d, Core.rhsOf(grammar, q)) == items : +List<Core.Sym>}
  for +r: {Core.reads(f, grammar, items, input, k) == True{} : Bool}
  for +sd: {Check.seenIn(Gll.Desc{q, d, ks, k}, s) == True{} : Bool}
  for +ad: {N.admitsAllN(f, items, q, d, grammar, npred, input, k) == True{} : Bool}
  G.Walked(grammar, s, q, ks, f, d, k)

def walk_n(f, items, npred, grammar, input, s, hc, q, d, ks, k, ie, r, sd, ad):
  match f items:
    case Nil{} Nil{}:
      +ok = G.desc_end(grammar, input, s, q, d, ks, k, ie, G.desc_ok(Check.seenOf(s), Gll.Desc{q, d, ks, k}, grammar, input, s, nd_descs(npred, grammar, input, s, hc), sd))
      +em = {Check.emptyOk(d, q, ks, k, s) : Bool}
      +pop = {Gll.popIn(Gll.CKey{Gll.lhsOf(grammar, q), ks}, k, Check.popsOf(s)) : Bool}
      +own = G.empty_own(d, q, ks, k, s, Lemma.and_true_left(em, pop, ok))
      +ended = Lemma.and_true_right_side(em, pop, ok)
      {(own, ({==}, ended)) : G.Walked(grammar, s, q, ks, [], d, k)}
    case Nil{} Con{+y, +ys}:
      Empty.absurd(G.Walked(grammar, s, q, ks, [], d, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd(G.Walked(grammar, s, q, ks, Core.Leaf{a} <> ts, d, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      Empty.absurd(G.Walked(grammar, s, q, ks, Core.Leaf{a} <> ts, d, k), Lemma.false_is_not_true(r))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k)) : Bool}
      +ea = Lemma.nat_eq_sound(a, t, Lemma.and_true_left(Nat.is_eq(a, t), more, r))
      +tk = G.token_here(input, k, a, t, ea, Lemma.and_true_left(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, r)))
      +rt = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, r))
      +ok = G.desc_item(grammar, input, s, q, d, ks, k, Core.Terminal{t}, rest, ie, G.desc_ok(Check.seenOf(s), Gll.Desc{q, d, ks, k}, grammar, input, s, nd_descs(npred, grammar, input, s, hc), sd))
      +both = G.token_parts(Core.tokIs(Core.tokAt(input, k), t), q, d, ks, k, s, tk, ok)
      +seen = Lemma.and_true_left(Check.seenIn(Gll.Desc{q, 1n+d, ks, 1n+k}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s), both)
      +step = Lemma.and_true_right_side(Check.seenIn(Gll.Desc{q, 1n+d, ks, 1n+k}, s), Check.stepIn(Core.Bsr{q, 1n+d, ks, k, 1n+k}, s), both)
      G.leaf_join(grammar, s, q, ks, a, ts, d, k, step,
        walk_n(ts, rest, npred, grammar, input, s, hc, q, 1n+d, ks, 1n+k, G.drop_next(Core.rhsOf(grammar, q), d, Core.Terminal{t}, rest, ie), rt, seen, ad))
    case Con{Core.Node{+q2, +ch}, +ts} Nil{}:
      Empty.absurd(G.Walked(grammar, s, q, ks, Core.Node{q2, ch} <> ts, d, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Terminal{+t}, +rest}:
      Empty.absurd(G.Walked(grammar, s, q, ks, Core.Node{q2, ch} <> ts, d, k), Lemma.false_is_not_true(r))
    case Con{Core.Node{+q2, +ch}, +ts} Con{Core.Nonterminal{+x, +need}, +rest}:
      +far = {Nat.add(k, Core.width(Core.Node{q2, ch})) : Nat}
      +head = {Bool.and(Core.lhsIs(grammar, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch}))) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q2), input, k)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads(ts, grammar, rest, input, far), r)
      +hd = Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q2), input, k), left)
      +lhs = Lemma.and_true_left(Core.lhsIs(grammar, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch})), hd)
      +nk = Lemma.and_true_right_side(Core.lhsIs(grammar, q2, x), Core.needOk(need, Core.width(Core.Node{q2, ch})), hd)
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q2), input, k), left)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, grammar, rest, input, far), r)
      +ok = G.desc_item(grammar, input, s, q, d, ks, k, Core.Nonterminal{x, need}, rest, ie, G.desc_ok(Check.seenOf(s), Gll.Desc{q, d, ks, k}, grammar, input, s, nd_descs(npred, grammar, input, s, hc), sd))
      +cl = Lemma.and_true_left(Gll.keyIn(Gll.CKey{x, k}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), ok)
      +re = Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{x, k}, Check.clustersOf(s)), Check.retIn(Gll.CKey{x, k}, Gll.Edge{q, d, ks}, Check.returnsOf(s)), ok)
      +tok = Core.tokAt(input, k)
      +adb = {N.admitsBy(npred, need, q2, tok) : Bool}
      +adk = {N.contAdmits(npred, q, 1n+d, Core.tokAt(input, far)) : Bool}
      +adh = {Bool.and(adb, adk) : Bool}
      +adc = {N.admitsAllN(ch, Core.rhsOf(grammar, q2), q2, 0n, grammar, npred, input, k) : Bool}
      +adt = {N.admitsAllN(ts, rest, q, 1n+d, grammar, npred, input, far) : Bool}
      +sds = ret_seeds(Check.returnsOf(s), Gll.CKey{x, k}, Gll.Edge{q, d, ks}, npred, grammar, input, s, nd_seeded(npred, grammar, input, s, hc), re)
      +sds2 = Equal.trans(Bool, Check.allSeen(N.productionsBy(grammar, npred, need, tok, x, 0n, k), s), Check.allSeen(N.productionsBy(grammar, npred, Gll.needAt(grammar, q, d), tok, x, 0n, k), s), True{},
        Equal.cong(Core.Need, Bool, v => Check.allSeen(N.productionsBy(grammar, npred, v, tok, x, 0n, k), s), need, Gll.needAt(grammar, q, d), Equal.sym(Core.Need, Gll.needAt(grammar, q, d), need, G.need_at(grammar, q, d, x, need, rest, ie))), sds)
      +adhh = Lemma.and_true_left(adh, Bool.and(adc, adt), ad)
      +seed = seed_seen_n(grammar, q2, x, 0n, k, s, npred, need, tok, lhs, Lemma.and_true_left(adb, adk, adhh), sds2)
      +adr = Lemma.and_true_right_side(adh, Bool.and(adc, adt), ad)
      node_rest_n(npred, grammar, input, s, hc, q, ks, q2, ch, ts, d, k, x, need, rest, ie, lhs, nk, re, Lemma.and_true_right_side(adb, adk, adhh),
        walk_n(ch, Core.rhsOf(grammar, q2), npred, grammar, input, s, hc, q2, 0n, k, k, {==}, rc, seed, Lemma.and_true_left(adc, adt, adr)),
        seen => walk_n(ts, rest, npred, grammar, input, s, hc, q, 1n+d, ks, far, G.drop_next(Core.rhsOf(grammar, q), d, Core.Nonterminal{x, need}, rest, ie), rt, seen, Lemma.and_true_right_side(adc, adt, adr)))


# ======== THE THEOREM ========

law tree_steps_n:
  for tree: Core.Tree
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +s: Gll.GState
  for +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool}
  for +hr: {N.rootSeeded(npred, grammar, start, input, s) == True{} : Bool}
  for +rr: {Core.reads([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +ad: {N.admitsRoot(tree, grammar, npred, input) == True{} : Bool}
  {Core.allIn(Core.steps([tree], 0n), Check.stepsOf(s)) == True{} : Bool}

def tree_steps_n(tree, npred, grammar, start, input, s, hc, hr, rr, ad):
  match tree:
    case Core.Leaf{+a}:
      Empty.absurd({Core.allIn(Core.steps([Core.Leaf{a}], 0n), Check.stepsOf(s)) == True{} : Bool}, Lemma.false_is_not_true(rr))
    case Core.Node{+q, +ch}:
      +w = {Core.width(Core.Node{q, ch}) : Nat}
      +head = {Bool.and(Core.lhsIs(grammar, q, start), True{}) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads([], grammar, [], input, Nat.add(0n, w)), rr)
      +lhs = Lemma.and_true_left(Core.lhsIs(grammar, q, start), True{}, Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left))
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left)
      +tok = {Core.tokAt(input, 0n) : Maybe<&2, Nat>}
      +adh = {N.admitsBy(npred, Core.Anything{}, q, tok) : Bool}
      +adc = {N.admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, npred, input, 0n) : Bool}
      +rs = Lemma.and_true_right_side(Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(s)), Check.allSeen(N.productionsBy(grammar, npred, Core.Anything{}, tok, start, 0n, 0n), s), hr)
      +seed = seed_seen_n(grammar, q, start, 0n, 0n, s, npred, Core.Anything{}, tok, lhs, Lemma.and_true_left(adh, adc, ad), rs)
      G.tree_join(grammar, s, q, ch, walk_n(ch, Core.rhsOf(grammar, q), npred, grammar, input, s, hc, q, 0n, 0n, 0n, {==}, rc, seed, Lemma.and_true_right_side(adh, adc, ad)))

# A predictor that admits every node of every parse tree by its need.
def Sound(+npred: N.NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>) -> Type:
  @tree: Core.Tree -> Core.ParseTree(grammar, start, input, tree) -> {N.admitsRoot(tree, grammar, npred, input) == True{} : Bool}

def from_tree_n(+npred: N.NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +set: +List<Core.Bsr>,
  +hc: {N.closedByNeed(npred, grammar, input, s) == True{} : Bool},
  +hr: {N.rootSeeded(npred, grammar, start, input, s) == True{} : Bool},
  +es: {Check.stepsOf(s) == set : +List<Core.Bsr>},
  sound: Sound(npred, grammar, start, input),
  +tree: Core.Tree, +x: Core.Bsr, pt: Core.ParseTree(grammar, start, input, tree),
  +m: {Core.member(x, Core.steps([tree], 0n)) == True{} : Bool}) -> {Core.member(x, set) == True{} : Bool}:
  match pt:
    case (+rr, +rl):
      +ad = sound(tree, (rr, rl))
      %es : {Core.member(x, _) == True{} : Bool}
      G.all_in_member(Core.steps([tree], 0n), Check.stepsOf(s), x, tree_steps_n(tree, npred, grammar, start, input, s, hc, hr, rr, ad), m)

def checked_pick_n(b: Bool, +npred: N.NPred, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +s: Gll.GState, +set: +List<Core.Bsr>,
  +eb: {b == Bool.and(N.closedByNeed(npred, grammar, input, s), N.rootSeeded(npred, grammar, start, input, s)) : Bool},
  +e: {Check.checkPick(b, s) == Some{set} : Maybe<&2, +List<Core.Bsr>>},
  sound: Sound(npred, grammar, start, input)) -> Core.EveryParseStep(grammar, start, input, set):
  match b:
    case True{}:
      +both = Equal.sym(Bool, True{}, Bool.and(N.closedByNeed(npred, grammar, input, s), N.rootSeeded(npred, grammar, start, input, s)), eb)
      +hc = Lemma.and_true_left(N.closedByNeed(npred, grammar, input, s), N.rootSeeded(npred, grammar, start, input, s), both)
      +hr = Lemma.and_true_right_side(N.closedByNeed(npred, grammar, input, s), N.rootSeeded(npred, grammar, start, input, s), both)
      +es = Equal.cong(Maybe<&2, +List<Core.Bsr>>, +List<Core.Bsr>, v => G.setOr(v, []), Some{Check.stepsOf(s)}, Some{set}, e)
      tree => x => pt => m => from_tree_n(npred, grammar, start, input, s, set, hc, hr, es, sound, tree, x, pt, m)
    case False{}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

# A STATE THAT PASSES THE CHECK BY NEED HAS EVERY STEP OF EVERY PARSE TREE, when its predictor
# admits every node of every parse tree by its need.
law checked_by_need:
  for +npred: N.NPred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +s: Gll.GState
  for +set: +List<Core.Bsr>
  for +got: {N.checkedBy(npred, grammar, start, input, s) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  for sound: Sound(npred, grammar, start, input)
  Core.EveryParseStep(grammar, start, input, set)

def checked_by_need(npred, grammar, start, input, s, set, got, sound):
  checked_pick_n(Bool.and(N.closedByNeed(npred, grammar, input, s), N.rootSeeded(npred, grammar, start, input, s)), npred, grammar, start, input, s, set, {==}, got, sound)

# ======== THE PREDICTOR FROM THE TABLES ADMITS EVERY PARSE TREE BY NEED ========
#
# A caller that accepts anything, or nothing, is admitted by the predict sets (PROOF_PREDICT.bend);
# one that must read something reads a first token, which is in FIRST of the right side
# (PROOF_TABLES.bend, `first_in`).

law tok_some:
  for +t: Nat
  for ts: +List<Nat>
  {Gll.tokIn(Some{t}, T.someAll(ts)) == Sets.natIn(t, ts) : Bool}

def tok_some(t, ts):
  match ts:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Equal.cong(Bool, Bool, v => Bool.or(Nat.is_eq(t, y), v), Gll.tokIn(Some{t}, T.someAll(rest)), Sets.natIn(t, rest), tok_some(t, rest))

law starts_at:
  for g: +List<Core.Production>
  for q: Nat
  for +z: Nat
  for +firsts: +List<T.FirstFact>
  for +nulls: +List<Nat>
  for +hl: {Core.lhsIs(g, q, z) == True{} : Bool}
  {Gll.setAt(N.startsOf(g, firsts, nulls), q) == T.someAll(T.firstOfItems(Core.rhsOf(g, q), firsts, nulls)) : +List<Maybe<&2, Nat>>}

def starts_at(g, q, z, firsts, nulls, hl):
  match g q:
    case Nil{} +q0:
      Empty.absurd({Gll.setAt(N.startsOf([], firsts, nulls), q0) == T.someAll(T.firstOfItems(Core.rhsOf([], q0), firsts, nulls)) : +List<Maybe<&2, Nat>>}, Lemma.false_is_not_true(hl))
    case Con{Core.Production{+lhs, +rhs}, +rest} 0n:
      {==}
    case Con{Core.Production{+lhs, +rhs}, +rest} 1n+(+n):
      starts_at(rest, n, z, firsts, nulls, hl)

# A node that must read something reads a first token, in FIRST of its right side.
def some_first(w: +List<Nat>, +grammar: +List<Core.Production>, +firsts: +List<T.FirstFact>, +nulls: +List<Nat>, +q: Nat, +z: Nat, +ch: +List<Core.Tree>, +input: +List<Nat>, +k: Nat,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, q, z) == True{} : Bool},
  +ew: {Core.leaves(ch) == w : +List<Nat>},
  +nk: {Core.needOk(Core.Something{}, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +rc: {Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k) == True{} : Bool})
  -> {Gll.tokIn(Core.tokAt(input, k), Gll.setAt(N.startsOf(grammar, firsts, nulls), q)) == True{} : Bool}:
  match w:
    case Nil{}:
      +c = Equal.cong(+List<Nat>, Bool, v => Core.needOk(Core.Something{}, List.length(&2, Nat, List.append(&2, Nat, v, []))), Core.leaves(ch), [], ew)
      Empty.absurd({Gll.tokIn(Core.tokAt(input, k), Gll.setAt(N.startsOf(grammar, firsts, nulls), q)) == True{} : Bool},
        Lemma.false_is_not_true(Equal.trans(Bool, False{}, Core.needOk(Core.Something{}, Core.width(Core.Node{q, ch})), True{},
          Equal.sym(Bool, Core.needOk(Core.Something{}, Core.width(Core.Node{q, ch})), False{}, c), nk)))
    case Con{+t, +r}:
      +X = {T.firstOfItems(Core.rhsOf(grammar, q), firsts, nulls) : +List<Nat>}
      +st = {N.startsOf(grammar, firsts, nulls) : +List<+List<Maybe<&2, Nat>>>}
      +tk = L.reads_head(ch, Core.rhsOf(grammar, q), grammar, input, k, t, r, rc, ew)
      +fi = PT.first_in(ch, Core.rhsOf(grammar, q), grammar, firsts, nulls, cn, cf, t, r, D.reads_fits(ch, Core.rhsOf(grammar, q), grammar, input, k, rc), ew)
      +ti = Equal.trans(Bool, Gll.tokIn(Some{t}, T.someAll(X)), Sets.natIn(t, X), True{}, tok_some(t, X), fi)
      Equal.trans(Bool, Gll.tokIn(Core.tokAt(input, k), Gll.setAt(st, q)), Gll.tokIn(Some{t}, Gll.setAt(st, q)), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => Gll.tokIn(v, Gll.setAt(st, q)), Core.tokAt(input, k), Some{t}, tk),
        Equal.trans(Bool, Gll.tokIn(Some{t}, Gll.setAt(st, q)), Gll.tokIn(Some{t}, T.someAll(X)), True{},
          Equal.cong(+List<Maybe<&2, Nat>>, Bool, v => Gll.tokIn(Some{t}, v), Gll.setAt(st, q), T.someAll(X), starts_at(grammar, q, z, firsts, nulls, hl)), ti))

# A node is admitted by the predictor from the tables for the need of its item.
def need_admits(need: Core.Need, +w: +List<Nat>, +grammar: +List<Core.Production>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +q: Nat, +z: Nat, +ch: +List<Core.Tree>, +input: +List<Nat>, +k: Nat,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +hl: {Core.lhsIs(grammar, q, z) == True{} : Bool},
  +ew: {Core.leaves(ch) == w : +List<Nat>},
  +nk: {Core.needOk(need, Core.width(Core.Node{q, ch})) == True{} : Bool},
  +rc: {Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k) == True{} : Bool},
  +ad: {Gll.admits(Gll.Allowed{Pr.predictSets(grammar, firsts, follows, nulls)}, q, Core.tokAt(input, k)) == True{} : Bool})
  -> {N.admitsBy(N.byNeedOf(grammar, firsts, follows, nulls), need, q, Core.tokAt(input, k)) == True{} : Bool}:
  match need:
    case Core.Something{}:
      some_first(w, grammar, firsts, nulls, q, z, ch, input, k, cn, cf, hl, ew, nk, rc)
    case Core.Anything{}:
      ad
    case Core.Nothing{}:
      ad

# ---- What can continue after a slot ----

def isNilS(xs: +List<Core.Sym>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      False{}

def tailS(xs: +List<Core.Sym>) -> +List<Core.Sym>:
  match xs:
    case Nil{}:
      []
    case Con{x, +rest}:
      rest

def nil_cons_s(+sy: Core.Sym, +rest: +List<Core.Sym>, +e: {[] == sy <> rest : +List<Core.Sym>}) -> Empty:
  Lemma.false_is_not_true(Equal.sym(Bool, True{}, False{}, Equal.cong(+List<Core.Sym>, Bool, v => isNilS(v), [], sy <> rest, e)))

law drop_nil:
  for d: Nat
  {G.dropFrom(d, []) == [] : +List<Core.Sym>}

def drop_nil(d):
  match d:
    case 0n:
      {==}
    case 1n+m:
      {==}

law head_suffix:
  for +x: Nat
  for items: +List<Core.Sym>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +nulls: +List<Nat>
  {Gll.setAt(N.suffixSets(x, items, firsts, follows, nulls), 0n) == T.predictOf(x, items, firsts, follows, nulls) : +List<Maybe<&2, Nat>>}

def head_suffix(x, items, firsts, follows, nulls):
  match items:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      {==}

law suffix_drop:
  for +x: Nat
  for items: +List<Core.Sym>
  for d: Nat
  for +sy: Core.Sym
  for +rest: +List<Core.Sym>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +nulls: +List<Nat>
  for +ie: {G.dropFrom(d, items) == sy <> rest : +List<Core.Sym>}
  {Gll.setAt(N.suffixSets(x, items, firsts, follows, nulls), 1n+d) == T.predictOf(x, rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>}

def suffix_drop(x, items, d, sy, rest, firsts, follows, nulls, ie):
  match items d:
    case Nil{} +d0:
      Empty.absurd({Gll.setAt(N.suffixSets(x, [], firsts, follows, nulls), 1n+d0) == T.predictOf(x, rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>},
        nil_cons_s(sy, rest, Equal.trans(+List<Core.Sym>, [], G.dropFrom(d0, []), sy <> rest, Equal.sym(+List<Core.Sym>, G.dropFrom(d0, []), [], drop_nil(d0)), ie)))
    case Con{+s1, +r1} 0n:
      +et = Equal.cong(+List<Core.Sym>, +List<Core.Sym>, v => tailS(v), s1 <> r1, sy <> rest, ie)
      Equal.trans(+List<Maybe<&2, Nat>>, Gll.setAt(N.suffixSets(x, r1, firsts, follows, nulls), 0n), T.predictOf(x, r1, firsts, follows, nulls), T.predictOf(x, rest, firsts, follows, nulls),
        head_suffix(x, r1, firsts, follows, nulls), Equal.cong(+List<Core.Sym>, +List<Maybe<&2, Nat>>, v => T.predictOf(x, v, firsts, follows, nulls), r1, rest, et))
    case Con{+s1, +r1} 1n+(+m):
      suffix_drop(x, r1, m, sy, rest, firsts, follows, nulls, ie)

law conts_at:
  for g: +List<Core.Production>
  for p: Nat
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +nulls: +List<Nat>
  for +d: Nat
  for +sy: Core.Sym
  for +rest: +List<Core.Sym>
  for +ie: {G.dropFrom(d, Core.rhsOf(g, p)) == sy <> rest : +List<Core.Sym>}
  {Gll.setAt(N.contsAt(N.contsOf(g, firsts, follows, nulls), p), 1n+d) == T.predictOf(Gll.lhsOf(g, p), rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>}

def conts_at(g, p, firsts, follows, nulls, d, sy, rest, ie):
  match g p:
    case Nil{} +p0:
      Empty.absurd({Gll.setAt(N.contsAt([], p0), 1n+d) == T.predictOf(Gll.lhsOf([], p0), rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>},
        nil_cons_s(sy, rest, Equal.trans(+List<Core.Sym>, [], G.dropFrom(d, []), sy <> rest, Equal.sym(+List<Core.Sym>, G.dropFrom(d, []), [], drop_nil(d)), ie)))
    case Con{Core.Production{+lhs, +rhs}, +rest2} 0n:
      suffix_drop(lhs, rhs, d, sy, rest, firsts, follows, nulls, ie)
    case Con{Core.Production{+lhs, +rhs}, +rest2} 1n+(+n):
      conts_at(rest2, n, firsts, follows, nulls, d, sy, rest, ie)

# The token after a child continues its parent: the rest reads it first, or reads nothing and
# FOLLOW of the parent has it.
def cont_in(w: +List<Nat>, +ts: +List<Core.Tree>, +rest: +List<Core.Sym>, +y: Nat, +far: Nat, +grammar: +List<Core.Production>, +input: +List<Nat>,
  +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +ew: {Core.leaves(ts) == w : +List<Nat>},
  +rt: {Core.reads(ts, grammar, rest, input, far) == True{} : Bool},
  +pf: {T.followHas(y, Core.tokAt(input, G.endOf(ts, far)), follows) == True{} : Bool})
  -> {T.maybeIn(Core.tokAt(input, far), T.predictOf(y, rest, firsts, follows, nulls)) == True{} : Bool}:
  match w:
    case Con{+t, +r}:
      +P = {T.predictOf(y, rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>}
      +A = {T.someAll(T.firstOfItems(rest, firsts, nulls)) : +List<Maybe<&2, Nat>>}
      +B = {T.maybesIf(Sets.allNull(rest, nulls), T.followsOf(y, follows)) : +List<Maybe<&2, Nat>>}
      +fit = D.reads_fits(ts, rest, grammar, input, far, rt)
      +tk = L.reads_head(ts, rest, grammar, input, far, t, r, rt, ew)
      +fi = PT.first_in(ts, rest, grammar, firsts, nulls, cn, cf, t, r, fit, ew)
      +j = PT.maybe_join_left(A, B, Some{t}, PT.some_in(T.firstOfItems(rest, firsts, nulls), t, fi))
      Equal.trans(Bool, T.maybeIn(Core.tokAt(input, far), P), T.maybeIn(Some{t}, P), True{}, Equal.cong(Maybe<&2, Nat>, Bool, v => T.maybeIn(v, P), Core.tokAt(input, far), Some{t}, tk), j)
    case Nil{}:
      +P = {T.predictOf(y, rest, firsts, follows, nulls) : +List<Maybe<&2, Nat>>}
      +A = {T.someAll(T.firstOfItems(rest, firsts, nulls)) : +List<Maybe<&2, Nat>>}
      +B = {T.maybesIf(Sets.allNull(rest, nulls), T.followsOf(y, follows)) : +List<Maybe<&2, Nat>>}
      +fit = D.reads_fits(ts, rest, grammar, input, far, rt)
      +an = Rule.zero_nulls(ts, rest, grammar, nulls, cn, fit, ew)
      +ee = Equal.trans(Nat, G.endOf(ts, far), Nat.add(far, List.length(&2, Nat, Core.leaves(ts))), far, G.end_eq(ts, far),
        Equal.trans(Nat, Nat.add(far, List.length(&2, Nat, Core.leaves(ts))), Nat.add(far, 0n), far,
          Equal.cong(+List<Nat>, Nat, v => Nat.add(far, List.length(&2, Nat, v)), Core.leaves(ts), [], ew), Lemma.add_zero_right(far)))
      +fh = Equal.trans(Bool, T.followHas(y, Core.tokAt(input, far), follows), T.followHas(y, Core.tokAt(input, G.endOf(ts, far)), follows), True{},
        Equal.cong(Nat, Bool, v => T.followHas(y, Core.tokAt(input, v), follows), far, G.endOf(ts, far), Equal.sym(Nat, G.endOf(ts, far), far, ee)), pf)
      PT.maybe_join_right(A, B, Core.tokAt(input, far), PT.maybes_if_true(Sets.allNull(rest, nulls), T.followsOf(y, follows), Core.tokAt(input, far), an, fh))

# ---- The walk ----

law admits_walk_n:
  for fs: +List<Core.Tree>
  for items: +List<Core.Sym>
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +firsts: +List<T.FirstFact>
  for +follows: +List<T.FollowFact>
  for +nulls: +List<Nat>
  for +root: Core.Tree
  for +rr: {Core.reads([root], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool}
  for +rl: {List.length(&2, Nat, Core.leaves([root])) == List.length(&2, Nat, input) : Nat}
  for +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool}
  for +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool}
  for +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool}
  for +cs: {T.followHas(start, None{}, follows) == True{} : Bool}
  for +cr: {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) == True{} : Bool}
  for +k: Nat
  for +rd: {Core.reads(fs, grammar, items, input, k) == True{} : Bool}
  for +inR: {Core.allIn(Core.steps(fs, k), Core.steps([root], 0n)) == True{} : Bool}
  for +p: Nat
  for +d: Nat
  for +y: Nat
  for +ie: {G.dropFrom(d, Core.rhsOf(grammar, p)) == items : +List<Core.Sym>}
  for +hy: {Gll.lhsOf(grammar, p) == y : Nat}
  for +pf: {T.followHas(y, Core.tokAt(input, G.endOf(fs, k)), follows) == True{} : Bool}
  for +sk: {T.suffixOk(items, y, firsts, follows, nulls) == True{} : Bool}
  {N.admitsAllN(fs, items, p, d, grammar, N.byNeedOf(grammar, firsts, follows, nulls), input, k) == True{} : Bool}

def admits_walk_n(fs, items, grammar, start, input, firsts, follows, nulls, root, rr, rl, cn, cf, cfo, cs, cr, k, rd, inR, p, d, y, ie, hy, pf, sk):
  match fs items:
    case Nil{} +its:
      {==}
    case Con{Core.Leaf{+a}, +ts} Con{Core.Terminal{+t}, +rest}:
      +more = {Bool.and(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k)) : Bool}
      +rt = Lemma.and_true_right_side(Core.tokIs(Core.tokAt(input, k), a), Core.reads(ts, grammar, rest, input, 1n+k), Lemma.and_true_right_side(Nat.is_eq(a, t), more, rd))
      +skt = Lemma.and_true_right_side(T.itemOk(Core.Terminal{t}, rest, y, firsts, follows, nulls), T.suffixOk(rest, y, firsts, follows, nulls), sk)
      admits_walk_n(ts, rest, grammar, start, input, firsts, follows, nulls, root, rr, rl, cn, cf, cfo, cs, cr, 1n+k, rt, inR,
        p, 1n+d, y, G.drop_next(Core.rhsOf(grammar, p), d, Core.Terminal{t}, rest, ie), hy, pf, skt)
    case Con{Core.Leaf{+a}, +ts} Nil{}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Leaf{+a}, +ts} Con{Core.Nonterminal{+z, +need}, +rest}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Nil{}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Terminal{+t}, +rest}:
      Empty.absurd({True{} == True{} : Bool}, Lemma.false_is_not_true(rd))
    case Con{Core.Node{+q, +ch}, +ts} Con{Core.Nonterminal{+z, +need}, +rest}:
      +sets = Pr.predictSets(grammar, firsts, follows, nulls)
      +pred = {Gll.Allowed{sets} : Gll.Pred}
      +S = {Core.steps([root], 0n) : +List<Core.Bsr>}
      +far = {Nat.add(k, Core.width(Core.Node{q, ch})) : Nat}
      +head = {Bool.and(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch}))) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads(ts, grammar, rest, input, far), rd)
      +hl = Lemma.and_true_left(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch})), Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left))
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left)
      +rt = Lemma.and_true_right_side(own, Core.reads(ts, grammar, rest, input, far), rd)
      +below = P.in_app_right(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, far)), S, inR)
      +io = P.in_app_left(Core.own(q, ch, 0n, k, k), List.append(&2, Core.Bsr, Core.steps(ch, k), Core.steps(ts, far)), S, inR)
      +ic = P.in_app_left(Core.steps(ch, k), Core.steps(ts, far), S, below)
      +it = P.in_app_right(Core.steps(ch, k), Core.steps(ts, far), S, below)
      pp = L.predicts_node(Core.leaves(ch), grammar, start, input, root, rr, rl, q, ch, k, {==}, rc, io)
      +m = PT.predicts_in(grammar, start, firsts, follows, nulls, q, Core.tokAt(input, k), cn, cf, cfo, cs, cr, pp)
      +ti = PPr.tok_in_of(T.predictOf(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), firsts, follows, nulls), Core.tokAt(input, k), m)
      +ad = {(%Equal.sym(+List<Maybe<&2, Nat>>, Gll.setAt(sets, q), T.predictOf(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), firsts, follows, nulls), PPr.set_at(grammar, q, z, firsts, follows, nulls, hl)) : {Gll.tokIn(Core.tokAt(input, k), _) == True{} : Bool}
        ti) : {Gll.admits(pred, q, Core.tokAt(input, k)) == True{} : Bool}}
      +np = {N.byNeedOf(grammar, firsts, follows, nulls) : N.NPred}
      +nk = Lemma.and_true_right_side(Core.lhsIs(grammar, q, z), Core.needOk(need, Core.width(Core.Node{q, ch})), Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, k), left))
      +adn = need_admits(need, Core.leaves(ch), grammar, firsts, follows, nulls, q, z, ch, input, k, cn, cf, hl, {==}, nk, rc, ad)
      # the token after the child continues p
      +ci = cont_in(Core.leaves(ts), ts, rest, y, far, grammar, input, firsts, follows, nulls, cn, cf, {==}, rt, pf)
      +cs2 = Equal.trans(+List<Maybe<&2, Nat>>, Gll.setAt(N.contsAt(N.contsOf(grammar, firsts, follows, nulls), p), 1n+d), T.predictOf(Gll.lhsOf(grammar, p), rest, firsts, follows, nulls), T.predictOf(y, rest, firsts, follows, nulls),
        conts_at(grammar, p, firsts, follows, nulls, d, Core.Nonterminal{z, need}, rest, ie), Equal.cong(Nat, +List<Maybe<&2, Nat>>, v => T.predictOf(v, rest, firsts, follows, nulls), Gll.lhsOf(grammar, p), y, hy))
      +kt = PPr.tok_in_of(T.predictOf(y, rest, firsts, follows, nulls), Core.tokAt(input, far), ci)
      +kont = Equal.trans(Bool, N.contAdmits(np, p, 1n+d, Core.tokAt(input, far)), Gll.tokIn(Core.tokAt(input, far), T.predictOf(y, rest, firsts, follows, nulls)), True{},
        Equal.cong(+List<Maybe<&2, Nat>>, Bool, v => Gll.tokIn(Core.tokAt(input, far), v), Gll.setAt(N.contsAt(N.contsOf(grammar, firsts, follows, nulls), p), 1n+d), T.predictOf(y, rest, firsts, follows, nulls), cs2), kt)
      # FOLLOW for the children
      +item = {T.itemOk(Core.Nonterminal{z, need}, rest, y, firsts, follows, nulls) : Bool}
      +hi = Lemma.and_true_left(item, T.suffixOk(rest, y, firsts, follows, nulls), sk)
      +skt = Lemma.and_true_right_side(item, T.suffixOk(rest, y, firsts, follows, nulls), sk)
      +childFol = PT.child_follow(Core.leaves(ts), ts, rest, z, y, far, grammar, input, firsts, follows, nulls, cn, cf, {==}, rt, hi, pf)
      +ec = Equal.trans(Nat, G.endOf(ch, k), Nat.add(k, List.length(&2, Nat, Core.leaves(ch))), far, G.end_eq(ch, k),
        Equal.cong(+List<Nat>, Nat, v => Nat.add(k, List.length(&2, Nat, v)), Core.leaves(ch), List.append(&2, Nat, Core.leaves(ch), []), Equal.sym(+List<Nat>, List.append(&2, Nat, Core.leaves(ch), []), Core.leaves(ch), Lemma.append_nil_right(Core.leaves(ch)))))
      +pfc = Equal.trans(Bool, T.followHas(z, Core.tokAt(input, G.endOf(ch, k)), follows), T.followHas(z, Core.tokAt(input, far), follows), True{},
        Equal.cong(Nat, Bool, v => T.followHas(z, Core.tokAt(input, v), follows), G.endOf(ch, k), far, ec), childFol)
      +skc = PT.follow_closed_at(grammar, q, z, firsts, follows, nulls, cfo, hl)
      +aC = {N.admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, np, input, k) : Bool}
      +aT = {N.admitsAllN(ts, rest, p, 1n+d, grammar, np, input, far) : Bool}
      Lemma.and_true_intro(Bool.and(N.admitsBy(np, need, q, Core.tokAt(input, k)), N.contAdmits(np, p, 1n+d, Core.tokAt(input, far))), Bool.and(aC, aT),
        Lemma.and_true_intro(N.admitsBy(np, need, q, Core.tokAt(input, k)), N.contAdmits(np, p, 1n+d, Core.tokAt(input, far)), adn, kont),
        Lemma.and_true_intro(aC, aT,
          admits_walk_n(ch, Core.rhsOf(grammar, q), grammar, start, input, firsts, follows, nulls, root, rr, rl, cn, cf, cfo, cs, cr, k, rc, ic,
            q, 0n, z, {==}, G.lhs_of(grammar, q, z, hl), pfc, skc),
          admits_walk_n(ts, rest, grammar, start, input, firsts, follows, nulls, root, rr, rl, cn, cf, cfo, cs, cr, far, rt, it,
            p, 1n+d, y, G.drop_next(Core.rhsOf(grammar, p), d, Core.Nonterminal{z, need}, rest, ie), hy, pf, skt)))

# The root: its production for a caller that accepts anything, and its children.
def admits_root(+grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +cr: {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) == True{} : Bool},
  tree: Core.Tree,
  +rr: {Core.reads([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +rl: {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat})
  -> {N.admitsRoot(tree, grammar, N.byNeedOf(grammar, firsts, follows, nulls), input) == True{} : Bool}:
  match tree:
    case Core.Leaf{+a}:
      {==}
    case Core.Node{+q, +ch}:
      +t = {Core.Node{q, ch} : Core.Tree}
      +w = {Core.width(t) : Nat}
      +sets = Pr.predictSets(grammar, firsts, follows, nulls)
      +pred = {Gll.Allowed{sets} : Gll.Pred}
      +S = {Core.steps([t], 0n) : +List<Core.Bsr>}
      +head = {Bool.and(Core.lhsIs(grammar, q, start), True{}) : Bool}
      +own = {Bool.and(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n)) : Bool}
      +left = Lemma.and_true_left(own, Core.reads([], grammar, [], input, Nat.add(0n, w)), rr)
      +hl = Lemma.and_true_left(Core.lhsIs(grammar, q, start), True{}, Lemma.and_true_left(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left))
      +rc = Lemma.and_true_right_side(head, Core.reads(ch, grammar, Core.rhsOf(grammar, q), input, 0n), left)
      +all = L.all_in_refl(S)
      +below = P.in_app_right(Core.own(q, ch, 0n, 0n, 0n), List.append(&2, Core.Bsr, Core.steps(ch, 0n), Core.steps([], w)), S, all)
      +io = P.in_app_left(Core.own(q, ch, 0n, 0n, 0n), List.append(&2, Core.Bsr, Core.steps(ch, 0n), Core.steps([], w)), S, all)
      +ic = P.in_app_left(Core.steps(ch, 0n), Core.steps([], w), S, below)
      pp = L.predicts_node(Core.leaves(ch), grammar, start, input, t, rr, rl, q, ch, 0n, {==}, rc, io)
      +m = PT.predicts_in(grammar, start, firsts, follows, nulls, q, Core.tokAt(input, 0n), cn, cf, cfo, cs, cr, pp)
      +ti = PPr.tok_in_of(T.predictOf(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), firsts, follows, nulls), Core.tokAt(input, 0n), m)
      +ad = {(%Equal.sym(+List<Maybe<&2, Nat>>, Gll.setAt(sets, q), T.predictOf(Gll.lhsOf(grammar, q), Core.rhsOf(grammar, q), firsts, follows, nulls), PPr.set_at(grammar, q, start, firsts, follows, nulls, hl)) : {Gll.tokIn(Core.tokAt(input, 0n), _) == True{} : Bool}
        ti) : {Gll.admits(pred, q, Core.tokAt(input, 0n)) == True{} : Bool}}
      +e1 = Equal.trans(Nat, G.endOf(ch, 0n), List.length(&2, Nat, Core.leaves([t])), List.length(&2, Nat, input),
        Equal.trans(Nat, G.endOf(ch, 0n), G.endOf([t], 0n), List.length(&2, Nat, Core.leaves([t])), G.end_node(q, ch, 0n), G.end_eq([t], 0n)), rl)
      +te = Equal.trans(Maybe<&2, Nat>, Core.tokAt(input, G.endOf(ch, 0n)), Core.tokAt(input, List.length(&2, Nat, input)), None{},
        Equal.cong(Nat, Maybe<&2, Nat>, v => Core.tokAt(input, v), G.endOf(ch, 0n), List.length(&2, Nat, input), e1), PT.tok_end(input))
      +pf0 = Equal.trans(Bool, T.followHas(start, Core.tokAt(input, G.endOf(ch, 0n)), follows), T.followHas(start, None{}, follows), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, v => T.followHas(start, v, follows), Core.tokAt(input, G.endOf(ch, 0n)), None{}, te), cs)
      +np = {N.byNeedOf(grammar, firsts, follows, nulls) : N.NPred}
      Lemma.and_true_intro(N.admitsBy(np, Core.Anything{}, q, Core.tokAt(input, 0n)), N.admitsAllN(ch, Core.rhsOf(grammar, q), q, 0n, grammar, np, input, 0n), ad,
        admits_walk_n(ch, Core.rhsOf(grammar, q), grammar, start, input, firsts, follows, nulls, t, rr, rl, cn, cf, cfo, cs, cr, 0n, rc, ic,
          q, 0n, start, {==}, G.lhs_of(grammar, q, start, hl), pf0, PT.follow_closed_at(grammar, q, start, firsts, follows, nulls, cfo, hl)))

# ======== THE LAW ========

def tables_sound(+grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +cr: {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) == True{} : Bool},
  +tree: Core.Tree, pt: Core.ParseTree(grammar, start, input, tree))
  -> {N.admitsRoot(tree, grammar, N.byNeedOf(grammar, firsts, follows, nulls), input) == True{} : Bool}:
  match pt:
    case (+rr, +rl):
      admits_root(grammar, start, input, firsts, follows, nulls, cn, cf, cfo, cs, cr, tree, rr, rl)

def tables_pick_n(b: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +steps: +List<Core.Bsr>, +set: +List<Core.Bsr>,
  +eb: {b == Pr.tablesClosed(grammar, start, nulls, firsts, follows) : Bool},
  +e: {N.tablesPick(b, fuel, grammar, start, input, N.byNeedOf(grammar, firsts, follows, nulls), steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}) -> Core.EveryParseStep(grammar, start, input, set):
  match b:
    case True{}:
      +ok = Equal.sym(Bool, True{}, Pr.tablesClosed(grammar, start, nulls, firsts, follows), eb)
      +a1 = {Sets.nullsClosed(grammar, nulls) : Bool}
      +a2 = {T.firstsClosed(grammar, firsts, nulls) : Bool}
      +a3 = {T.followsClosed(grammar, firsts, follows, nulls) : Bool}
      +a4 = {T.followHas(start, None{}, follows) : Bool}
      +a5 = {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) : Bool}
      +r1 = Lemma.and_true_right_side(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), ok)
      +r2 = Lemma.and_true_right_side(a2, Bool.and(a3, Bool.and(a4, a5)), r1)
      +r3 = Lemma.and_true_right_side(a3, Bool.and(a4, a5), r2)
      +cn = Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), ok)
      +cf = Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a4, a5)), r1)
      +cfo = Lemma.and_true_left(a3, Bool.and(a4, a5), r2)
      +cs = Lemma.and_true_left(a4, a5, r3)
      +cr = Lemma.and_true_right_side(a4, a5, r3)
      +np = {N.byNeedOf(grammar, firsts, follows, nulls) : N.NPred}
      checked_by_need(np, grammar, start, input, N.viewBy(fuel, np, grammar, start, input, steps), set, e,
        tree => pt => tables_sound(grammar, start, input, nulls, firsts, follows, cn, cf, cfo, cs, cr, tree, pt))
    case False{}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

# A SET OF STEPS THAT PASSES THE CHECK BY NEED HAS EVERY STEP OF EVERY PARSE TREE, however it was
# computed: by tinyGLL, by ApusApus, or by anything that seeds a call by its caller's need.
law need_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {N.checkByTables(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

def need_every_parse_step(fuel, grammar, start, input, steps, set, got):
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  tables_pick_n(Pr.tablesClosed(grammar, start, nulls, firsts, follows), f, grammar, start, input, nulls, firsts, follows, steps, set, {==}, got)
