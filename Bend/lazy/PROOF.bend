import Base
import ./LAWS.bend as Laws
import ../PROOF_LAZY.bend as ProofLazy
import ../PROOF_BUDGET.bend as ProofBudget
import ../PROOF_LAZY_INV.bend as ProofLazyInv
import ../PROOF_COVER.bend as ProofCover

# THE GATE OF LAZY/. `bend PROOF.bend` in this directory checks the laws of LAWS.bend here,
# each proven by a def of the same name below, in its proof file in ../:
#
#   PROOF_LAZY_INV lazy CNP is complete: its finished state holds every step of every admitted
#                  parse tree, with no step check: lazy_complete (with PROOF_LAZY_RUN,
#                  PROOF_LAZY_STATE, PROOF_LAZY_WALK)
#   PROOF_LAZY     the lazy parser misses no step of any parse tree, always answers, and saves
#                  work when supported: lazy_every_parse_step, lazy_parser_answers, lazy_saves_work
#   PROOF_BUDGET   the lazy parser always finishes within a polynomial budget: every run in place
#                  within `depthBound`, the loop within 1 + |univ|: lazy_finishes
#   PROOF_COVER    the lazy parser on a cover misses nothing of the grammar as written:
#                  lazy_cover_every_parse_step

def Laws.lazy_every_parse_step(fuel, grammar, start, input, set, got):
  ProofLazy.lazy_every_parse_step(fuel, grammar, start, input, set, got)

def Laws.lazy_complete(tree, fuel, pred, g, start, input, t, e, rr, ad):
  ProofLazyInv.lazy_complete(tree, fuel, pred, g, start, input, t, e, rr, ad)

def Laws.lazy_parser_answers(fuel, grammar, start, input, hu, hd, ht):
  ProofLazy.lazy_parser_answers(fuel, grammar, start, input, hu, hd, ht)

def Laws.lazy_finishes(fuel, pred, g, start, input, hu, hd):
  ProofBudget.lazy_finishes(fuel, pred, g, start, input, hu, hd)

def Laws.lazy_saves_work(fuelPlain, fuelOther, pr, grammar, start, input, plain, other, gotPlain, gotOther):
  ProofLazy.lazy_saves_work(fuelPlain, fuelOther, pr, grammar, start, input, plain, other, gotPlain, gotOther)

def Laws.lazy_cover_every_parse_step(fuel, g, start, f, startF, chain, input, set, cover, got):
  ProofCover.lazy_cover_every_parse_step(fuel, g, start, f, startF, chain, input, set, cover, got)
