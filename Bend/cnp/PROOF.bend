import Base
import ./LAWS.bend as Laws
import ../PROOF_ANSWER.bend as ProofAnswer
import ../PROOF_GLL.bend as ProofGll
import ../PROOF_LL1_AT_TABLES.bend as ProofLl1AtTables
import ../PROOF_PREDICT.bend as ProofPredict
import ../PROOF_RUN.bend as ProofRun
import ../PROOF_ONCE.bend as ProofOnce
import ../PROOF_SUPPORT.bend as ProofSupport
import ../PROOF_SUPPORTED.bend as ProofSupported

# THE GATE OF CNP/. `bend PROOF.bend` in this directory checks the laws of LAWS.bend here,
# each proven by a def of the same name below, in its proof file in ../:
#
#   PROOF_GLL      the checked parser misses no step of any parse tree: gll_every_parse_step
#   PROOF_ONCE     the engine writes every step once, without looking for it: gll_writes_once
#   PROOF_RUN      the engine finishes and the checked parser answers: checked_always_answers
#   PROOF_ANSWER   the predicting parser answers: predicted_parser_answers
#   PROOF_SUPPORTED the engine's run is supported and the LL(1) parser answers:
#                  supported_answers, ll1_parser_answers
#   PROOF_PREDICT  prediction misses no step of any parse tree: predict_every_parse_step
#   PROOF_SUPPORT  a supported state is within a closed one, and the LL(1) parser has no dead
#                  wood: predict_saves_work, ll1_no_dead_wood
#   PROOF_LL1_AT_TABLES  prediction starts at most one production of x: seeds_one_at

def Laws.gll_every_parse_step(fuel, grammar, start, input, set, got):
  ProofGll.gll_every_parse_step(fuel, grammar, start, input, set, got)

def Laws.gll_writes_once(fuel, pred, grammar, start, input):
  ProofOnce.gll_writes_once(fuel, pred, grammar, start, input)

def Laws.checked_always_answers(pred, grammar, start, input):
  ProofRun.checked_always_answers(pred, grammar, start, input)

def Laws.predicted_parser_answers(grammar, start, input):
  ProofAnswer.predicted_parser_answers(grammar, start, input)

def Laws.predict_every_parse_step(fuel, grammar, start, input, set, got):
  ProofPredict.predict_every_parse_step(fuel, grammar, start, input, set, got)

def Laws.supported_answers(pred, grammar, start, input):
  ProofSupported.supported_answers(pred, grammar, start, input)

def Laws.ll1_parser_answers(fuel, grammar, start, input, ll1, hf):
  ProofSupported.ll1_parser_answers(fuel, grammar, start, input, ll1, hf)

def Laws.predict_saves_work(fuelPlain, fuelOther, pr, grammar, start, input, plain, other, gotPlain, gotOther):
  ProofSupport.predict_saves_work(fuelPlain, fuelOther, pr, grammar, start, input, plain, other, gotPlain, gotOther)

def Laws.ll1_no_dead_wood(fuel, grammar, start, input, set, tree, pt, got):
  ProofSupport.ll1_no_dead_wood(fuel, grammar, start, input, set, tree, pt, got)

def Laws.seeds_one_at(fuel, grammar, start, x, q1, q2, tok, ok, neq, l1, l2, a1, a2):
  ProofLl1AtTables.seeds_one_at(fuel, grammar, start, x, q1, q2, tok, ok, neq, l1, l2, a1, a2)
