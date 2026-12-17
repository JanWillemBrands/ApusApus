import Base
import ../CORE.bend as Core
import ../GLL.bend as Gll
import ../CHECK.bend as Check
import ../RUN.bend as Run
import ../SETS.bend as Sets
import ../TABLES.bend as T
import ../PREDICT.bend as Pr
import ../SUPPORT.bend as Sup
import ../PROOF_RUN.bend as R
import ../PROOF_GROW.bend as GW
import ../PROOF_SUPPORTED.bend as Sd

# THE LAWS OF CNP: the GLL engine of GLL.bend (tinyGLL's CNP), with and without prediction.
# Read them as ../LAWS.bend says; that file holds the laws every parser shares (the exact set,
# the oracles, LL(1) grammars, the checks and the covers). Predicates from proof files:
# `R.isAnswer` and `Sd.isState` (an answer came), `GW.tableSize` (the size of the LL(1) tables).

# ======== THE EXACT SET ========

# THE CHECKED PARSER MISSES NOTHING. Whenever the checked GLL parser hands out a set of steps,
# every step of every parse tree of the input is in it.
law gll_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Check.checkedSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# ======== THE WORK ========

# THE ENGINE WRITES EVERY STEP ONCE. GLL.bend adds a step without looking for it, and no run,
# with any predictor and any fuel, writes a step twice: each step is written while its
# source descriptor is processed, or once per new pop and return edge (PROOF_ONCE.bend).
law gll_writes_once:
  for +fuel: Nat
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {Core.once(Check.stepsOf(Gll.stateOf(Gll.parseWith(fuel, pred, grammar, start, input)))) == True{} : Bool}

# ======== THE TWIN ANSWERS ========

# THE CHECKED PARSER ALWAYS ANSWERS. With fuel 1 + the size of the descriptor universe, the
# checked parser (with or without prediction) hands out its steps.
law checked_always_answers:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Check.runCheckedWith(pred, Gll.parseWith(1n+List.length(&2, Gll.Desc, Run.univ(grammar, input)), pred, grammar, start, input), grammar, start, input)) == True{} : Bool}

# THE PREDICTING PARSER ALWAYS ANSWERS. With fuel 1 + the size of the descriptor universe +
# the size of the LL(1) tables, `predictedSteps` hands out its steps.
law predicted_parser_answers:
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {R.isAnswer(Pr.predictedSteps(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), GW.tableSize(grammar, start)), grammar, start, input)) == True{} : Bool}

# THE ENGINE'S RUN IS ALWAYS SUPPORTED. With fuel 1 + twice the size of the descriptor
# universe, the engine with any predictor finishes, and every fact of its final state can be
# derived from the root by the engine's rules (SUPPORT.bend): `Sup.supportedState` hands that
# state out. Each iteration adds facts at most two rounds of the rules deeper than the
# descriptor it takes, and the measure of the engine's run drops at every iteration.
law supported_answers:
  for +pred: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  {Sd.isState(Sup.supportedState(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), pred, grammar, start, input)) == True{} : Bool}

# THE LL(1) PARSER ALWAYS ANSWERS. On a grammar whose tables pass the LL(1) check, with fuel at
# least 1 + twice the size of the descriptor universe, `ll1Steps` hands out its steps.
law ll1_parser_answers:
  for +fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +ll1: {T.ll1ByTables(fuel, grammar, start) == True{} : Bool}
  for +hf: {Nat.is_le(1n+Nat.add(List.length(&2, Gll.Desc, Run.univ(grammar, input)), List.length(&2, Gll.Desc, Run.univ(grammar, input))), fuel) == True{} : Bool}
  {R.isAnswer(Pr.ll1Steps(fuel, grammar, start, input)) == True{} : Bool}

# ======== LL(1) AND PREDICTION ========

# PREDICTION MISSES NOTHING. Whenever the predicting parser (it starts only the productions
# the next token allows) hands out a set of steps, every step of every parse tree is in it.
law predict_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +got: {Pr.predictedSteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

# PREDICTION ONLY SAVES WORK. When the plain parser ends in a closed state and a parser with
# any prediction ends in a supported state (every fact in it is needed, SUPPORT.bend), every
# fact of the second run is also in the first: prediction adds no task, step or edge. The
# predicting run always ends supported (`supported_answers`).
law predict_saves_work:
  for fuelPlain: Nat
  for fuelOther: Nat
  for +pr: Gll.Pred
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +plain: Gll.GState
  for +other: Gll.GState
  for +gotPlain: {Sup.closedState(fuelPlain, grammar, start, input) == Some{plain} : Maybe<&2, Gll.GState>}
  for +gotOther: {Sup.supportedState(fuelOther, pr, grammar, start, input) == Some{other} : Maybe<&2, Gll.GState>}
  {Sup.factsWithin(Sup.factsOf(other), plain) == True{} : Bool}

# AN LL(1) GRAMMAR LEAVES NO DEAD WOOD. When the input has a parse tree and the LL(1) parser
# (PREDICT.bend, `ll1Steps`) hands out a set of steps, that set is exact: the steps of the
# parse trees and nothing else. On an LL(1) grammar it always hands out its steps
# (`ll1_parser_answers`).
law ll1_no_dead_wood:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for +tree: Core.Tree
  for pt: Core.ParseTree(grammar, start, input, tree)
  for +got: {Pr.ll1Steps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.IsExact(grammar, start, input, set)

# PREDICTION STARTS AT MOST ONE PRODUCTION OF x. When x passes that check, the predicting
# parser admits no two different productions of x for the same next token.
law seeds_one_at:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +x: Nat
  for +q1: Nat
  for +q2: Nat
  for +tok: Maybe<&2, Nat>
  for +ok: {T.ll1AtByTables(fuel, grammar, start, x) == True{} : Bool}
  for +neq: {Nat.is_eq(q1, q2) == False{} : Bool}
  for +l1: {Core.lhsIs(grammar, q1, x) == True{} : Bool}
  for +l2: {Core.lhsIs(grammar, q2, x) == True{} : Bool}
  for +a1: {Gll.admits(Gll.Allowed{Pr.predictSets(grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), T.growFollows(fuel, grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), Sets.growNulls(fuel, grammar, []), [T.FollowFact{start, None{}}]), Sets.growNulls(fuel, grammar, []))}, q1, tok) == True{} : Bool}
  for +a2: {Gll.admits(Gll.Allowed{Pr.predictSets(grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), T.growFollows(fuel, grammar, T.growFirsts(fuel, grammar, Sets.growNulls(fuel, grammar, []), []), Sets.growNulls(fuel, grammar, []), [T.FollowFact{start, None{}}]), Sets.growNulls(fuel, grammar, []))}, q2, tok) == True{} : Bool}
  Empty
