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

# THE LAZY PARSER MISSES NOTHING, AND ALWAYS ANSWERS. Nothing about its engine is used: when
# its steps pass the check, they are a closed set for prediction with closed tables, so the
# predicting parser's walk (PROOF_PREDICT.bend) finds every step of every parse tree in them;
# otherwise the predicting parser answers, with its own laws.

# ======== MISSES NOTHING ========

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
      PP.run_pick(Gll.GDone{View.viewOf(fuel, Gll.Allowed{sets}, grammar, start, input, Lz.runSteps(Lz.parseWith(fuel, Gll.Allowed{sets}, grammar, start, input)))},
        grammar, start, input, firsts, follows, nulls, set,
        Lemma.and_true_left(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, a5))), ok),
        Lemma.and_true_left(a2, Bool.and(a3, Bool.and(a4, a5)), r1),
        Lemma.and_true_left(a3, Bool.and(a4, a5), r2),
        Lemma.and_true_left(a4, a5, r3),
        Lemma.and_true_right_side(a4, a5, r3), e)
    case False{}:
      Empty.absurd(Core.EveryParseStep(grammar, start, input, set), G.none_not_some(set, e))

# The checked lazy parser misses nothing.
law checked_lazy_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Lz.checkedLazy(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

def checked_lazy_every_parse_step(fuel, grammar, start, input, set, got):
  +f = fuel
  +nulls = Sets.growNulls(f, grammar, [])
  +firsts = T.growFirsts(f, grammar, nulls, [])
  +follows = T.growFollows(f, grammar, firsts, nulls, [T.FollowFact{start, None{}}])
  lazy_tables(Pr.tablesClosed(grammar, start, nulls, firsts, follows), f, grammar, start, input, nulls, firsts, follows, set, {==}, got)

def or_pick(m: Maybe<&2, +List<Core.Bsr>>, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +set: +List<Core.Bsr>,
  +em: {Lz.checkedLazy(fuel, grammar, start, input) == m : Maybe<&2, +List<Core.Bsr>>},
  +e: {Lz.orPredicted(m, fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}) -> Core.EveryParseStep(grammar, start, input, set):
  match m:
    case Some{+set2}:
      +es = Equal.cong(Maybe<&2, +List<Core.Bsr>>, +List<Core.Bsr>, v => G.setOr(v, []), Some{set2}, Some{set}, e)
      %es : Core.EveryParseStep(grammar, start, input, _)
      checked_lazy_every_parse_step(fuel, grammar, start, input, set2, em)
    case None{}:
      PP.predict_every_parse_step(fuel, grammar, start, input, set, e)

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
  or_pick(Lz.checkedLazy(f, grammar, start, input), f, grammar, start, input, set, {==}, got)

# ======== ALWAYS ANSWERS ========

def or_answers(m: Maybe<&2, +List<Core.Bsr>>, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>,
  +ok: {R.isAnswer(Pr.predictedSteps(fuel, grammar, start, input)) == True{} : Bool}) -> {R.isAnswer(Lz.orPredicted(m, fuel, grammar, start, input)) == True{} : Bool}:
  match m:
    case Some{set}:
      {==}
    case None{}:
      ok

law lazy_answers:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Lz.lazySteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), GW.tableSize(grammar, start)), grammar, start, input)) == True{} : Bool}

def lazy_answers(grammar, start, input):
  +f = {1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), GW.tableSize(grammar, start)) : Nat}
  or_answers(Lz.checkedLazy(f, grammar, start, input), f, grammar, start, input, PA.predicted_parser_answers(grammar, start, input))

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
