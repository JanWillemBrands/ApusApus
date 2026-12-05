import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./SETS.bend as Sets
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./TABLES.bend as T
import ./PREDICT.bend as Pr
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./RUN.bend as Run
import ./PROOF_GLL.bend as G
import ./PROOF_PREDICT.bend as PP
import ./PROOF_RUN.bend as R
import ./PROOF_GROW.bend as GW
import ./PROOF_ANSWER.bend as PA
import ./SUPPORT.bend as Sup
import ./PROOF_HOLD.bend as H
import ./PROOF_SUPPORT.bend as PS
import ./PROOF_LL1.bend as L
import ./BUDGET.bend as Bg
import ./PROOF_BUDGET.bend as PB
import ./PROOF_LAZY_INV.bend as PI

# THE LAZY PARSER MISSES NOTHING. With closed tables every node of a parse tree is admitted
# (PROOF_PREDICT.bend), and lazy CNP's finished state holds every step of every admitted tree
# (`lazy_complete`, PROOF_LAZY_INV.bend). No step check: the steps handed out are the run's.
# It always answers with enough fuel: the tables close (PROOF_GROW.bend) and the run finishes
# (PROOF_BUDGET.bend).

# ======== MISSES NOTHING ========

def from_tree(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>,
  +t: Gll.GState, +set: +List<Core.Bsr>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +cr: {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) == True{} : Bool},
  +er: {Lz.parseWith(fuel, Gll.Allowed{Pr.predictSets(grammar, firsts, follows, nulls)}, grammar, start, input) == Gll.GDone{t} : Gll.GRun},
  +es: {Check.stepsOf(t) == set : +List<Core.Bsr>},
  +tree: Core.Tree, +x: Core.Bsr, pt: Core.ParseTree(grammar, start, input, tree),
  +m: {Core.member(x, Core.steps([tree], 0n)) == True{} : Bool}) -> {Core.member(x, set) == True{} : Bool}:
  match pt:
    case (rr0, rl0):
      +rr = rr0
      +rl = {rl0 : {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat}}
      +ad = PP.admits_walk([tree], [Core.Nonterminal{start, Core.Anything{}}], grammar, start, input, firsts, follows, nulls, tree, rr, rl, cn, cf, cfo, cs, cr, 0n, rr, L.all_in_refl(Core.steps([tree], 0n)))
      %es : {Core.member(x, _) == True{} : Bool}
      G.all_in_member(Core.steps([tree], 0n), Check.stepsOf(t), x, PI.lazy_complete(tree, fuel, Gll.Allowed{Pr.predictSets(grammar, firsts, follows, nulls)}, grammar, start, input, t, er, rr, ad), m)

def from_run(r: Gll.GRun, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +nulls: +List<Nat>, +set: +List<Core.Bsr>,
  +cn: {Sets.nullsClosed(grammar, nulls) == True{} : Bool},
  +cf: {T.firstsClosed(grammar, firsts, nulls) == True{} : Bool},
  +cfo: {T.followsClosed(grammar, firsts, follows, nulls) == True{} : Bool},
  +cs: {T.followHas(start, None{}, follows) == True{} : Bool},
  +cr: {T.suffixOk([Core.Nonterminal{start, Core.Anything{}}], start, firsts, follows, nulls) == True{} : Bool},
  +er: {Lz.parseWith(fuel, Gll.Allowed{Pr.predictSets(grammar, firsts, follows, nulls)}, grammar, start, input) == r : Gll.GRun},
  +e: {Lz.lazyDone(r) == Some{set} : Maybe<&2, +List<Core.Bsr>>}) -> Core.EveryParseStep(grammar, start, input, set):
  match r:
    case Gll.GDone{+t}:
      +es = Equal.cong(Maybe<&2, +List<Core.Bsr>>, +List<Core.Bsr>, v => G.setOr(v, []), Some{Check.stepsOf(t)}, Some{set}, e)
      tree => x => pt => m => from_tree(fuel, grammar, start, input, firsts, follows, nulls, t, set, cn, cf, cfo, cs, cr, er, es, tree, x, pt, m)
    case Gll.OutOfFuel{+t}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

def lazy_tables(b: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +nulls: +List<Nat>, +firsts: +List<T.FirstFact>, +follows: +List<T.FollowFact>, +set: +List<Core.Bsr>,
  +eb: {b == Pr.tablesClosed(grammar, start, nulls, firsts, follows) : Bool},
  +e: {Lz.lazyPick(b, fuel, grammar, start, input, Pr.predictSets(grammar, firsts, follows, nulls)) == Some{set} : Maybe<&2, +List<Core.Bsr>>}) -> Core.EveryParseStep(grammar, start, input, set):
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
      +sets = Pr.predictSets(grammar, firsts, follows, nulls)
      from_run(Lz.parseWith(fuel, Gll.Allowed{sets}, grammar, start, input), fuel, grammar, start, input, firsts, follows, nulls, set,
        Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), ok),
        Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a4, a5)), r1),
        Lemma.and_true_left(a3, Bool.and(a4, a5), r2),
        Lemma.and_true_left(a4, a5, r3),
        Lemma.and_true_right_side(a4, a5, r3), {==}, e)
    case False{}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

law lazy_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Lz.lazySteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

def lazy_every_parse_step(fuel, grammar, start, input, set, got):
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  lazy_tables(Pr.tablesClosed(grammar, start, nulls, firsts, follows), f, grammar, start, input, nulls, firsts, follows, set, {==}, got)

# ======== ALWAYS ANSWERS ========

def done_answer(r: Gll.GRun, +h: {Bg.isDone(r) == True{} : Bool}) -> {R.isAnswer(Lz.lazyDone(r)) == True{} : Bool}:
  match r:
    case Gll.GDone{+s}:
      {==}
    case Gll.OutOfFuel{+s}:
      Empty.absurd({R.isAnswer(Lz.lazyDone(Gll.OutOfFuel{s})) == True{} : Bool}, Lemma.false_is_not_true(h))

def pick_answer(b: Bool, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +sets: +List<+List<Maybe<&2, Nat>>>,
  +eb: {b == True{} : Bool},
  +hd: {Bg.isDone(Lz.parseWith(fuel, Gll.Allowed{sets}, grammar, start, input)) == True{} : Bool}) -> {R.isAnswer(Lz.lazyPick(b, fuel, grammar, start, input, sets)) == True{} : Bool}:
  match b:
    case True{}:
      done_answer(Lz.parseWith(fuel, Gll.Allowed{sets}, grammar, start, input), hd)
    case False{}:
      Empty.absurd({R.isAnswer(Lz.lazyPick(False{}, fuel, grammar, start, input, sets)) == True{} : Bool}, Lemma.false_is_not_true(eb))

law lazy_parser_answers:
  for +fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +hu: {Nat.is_le(1n+List.length(&2, Gll.Desc, Run.univ(grammar, input)), fuel) == True{} : Bool}
  for +hd: {Nat.is_le(Bg.depthBound(grammar, input), fuel) == True{} : Bool}
  for +ht: {Nat.is_le(1n+GW.tableSize(grammar, start), fuel) == True{} : Bool}
  {R.isAnswer(Lz.lazySteps(fuel, grammar, start, input)) == True{} : Bool}

def lazy_parser_answers(fuel, grammar, start, input, hu, hd, ht):
  +nulls = Sets.growNulls(fuel, grammar, [])
  +firsts = T.growFirsts(fuel, grammar, nulls, [])
  +follows = T.growFollows(fuel, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  +sets = Pr.predictSets(grammar, firsts, follows, nulls)
  pick_answer(Pr.tablesClosed(grammar, start, nulls, firsts, follows), fuel, grammar, start, input, sets,
    GW.tables_closed(fuel, grammar, start, ht), PB.lazy_finishes(fuel, Gll.Allowed{sets}, grammar, start, input, hu, hd))

# ======== SAVES WORK ========

# THE LAZY PARSER SAVES WORK. When the plain engine ends in a closed state and the lazy parser, with any
# predictor, in a supported one, every fact of the lazy parser's state is in the plain state: the
# lazy parser makes no descriptor, cluster, return edge, pop or step that plain GLL does not. The
# proof is PROOF_SUPPORT's for prediction, with the lazy parser's run in place of the engine's.
law lazy_saves_work:
  for fuelPlain: Nat
  for fuelOther: Nat
  for +pr: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +plain: Gll.GState
  for +other: Gll.GState
  for +gotPlain: {Sup.closedState(fuelPlain, grammar, start, input) == Some{plain} : Maybe<&2, Gll.GState>}
  for +gotOther: {Lz.supportedState(fuelOther, pr, grammar, start, input) == Some{other} : Maybe<&2, Gll.GState>}
  {Sup.factsWithin(Sup.factsOf(other), plain) == True{} : Bool}

def lazy_saves_work(fuelPlain, fuelOther, pr, grammar, start, input, plain, other, gotPlain, gotOther):
  +fo = fuelOther
  +goal = {H.InState{plain, pr} : H.Goal}
  +ok = PS.plain_run(Gll.parse(fuelPlain, grammar, start, input), grammar, start, input, plain, pr, gotPlain)
  +sup = PS.other_run(Lz.parseWith(fo, pr, grammar, start, input), fo, pr, grammar, start, input, other, gotOther)
  +root = Lemma.and_true_right_side(Check.closed(grammar, input, plain), Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(plain)), ok)
  +hr0 = Lemma.and_true_intro(Gll.keyIn(Gll.CKey{start, 0n}, Check.clustersOf(plain)), True{}, root, {==})
  +reached = Sup.growReached(fo, pr, grammar, input, Sup.roots(start))
  +hr = PS.grow_hold(fo, goal, grammar, start, input, Sup.roots(start), ok, hr0)
  PS.hold_within(Sup.factsOf(other), plain, pr, grammar, input, H.in_reached(Sup.factsOf(other), reached, goal, grammar, input, sup, hr))
