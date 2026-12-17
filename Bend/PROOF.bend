import Base
import ./LAWS.bend as Laws
import ./PROOF_ANSWER.bend as ProofAnswer
import ./PROOF_EXACT.bend as ProofExact
import ./PROOF_EXTENT.bend as ProofExtent
import ./PROOF_EXTENT_ANSWERS.bend as ProofExtentAnswers
import ./PROOF_FACTOR.bend as ProofFactor
import ./PROOF_GROUP.bend as ProofGroup
import ./PROOF_LOOP.bend as ProofLoop
import ./PROOF_NEED.bend as ProofNeed
import ./PROOF_NEED2.bend as ProofNeed2
import ./PROOF_COVER.bend as ProofCover
import ./PROOF_INLINE.bend as ProofInline
import ./PROOF_ABSTRACT.bend as ProofAbstract
import ./PROOF_LL1.bend as ProofLl1
import ./PROOF_LL1_AT_TABLES.bend as ProofLl1AtTables
import ./PROOF_ORACLE.bend as ProofOracle
import ./PROOF_ORACLE_ANSWERS.bend as ProofOracleAnswers
import ./PROOF_PRUNE.bend as ProofPrune
import ./PROOF_RULE.bend as ProofRule
import ./PROOF_SPELL.bend as ProofSpell
import ./PROOF_TABLES.bend as ProofTables
import ./PROOF_VIEW.bend as ProofView

# THE GATE. `bend PROOF.bend` checks every law in LAWS.bend, each proven by a def of the same
# name below, and every law of every proof file it imports: it prints ALL PROOFS CHECK only
# when each one is proven; `--verdict` checks again with the Lean-proven kernel. A law is
# proven in its file, where it is stated again; LAWS.bend states the claims (README.md has
# every file):
#
#   The exact set (cnp/ and lazy/ have the laws of each parser variant, with their own gates)
#     PROOF_PRUNE    pruning keeps every step of every parse tree: prune_every_parse_step
#     PROOF_EXACT    the exact parser's set is exactly the steps of the parse trees: gll_bsr_exact
#     PROOF_SPELL    trees of exact steps as long as the input spell it: exact_trees_spell
#   The phases
#     PROOF_ORACLE   lookahead, @left, @right (phase 1) and @prefer, @avoid (phase 2): the
#                    oracle's set embeds exactly the chosen trees: oracle_exact
#     PROOF_EXTENT   the chosen set is exact, and @longest, @shortest (phase 3) keep exactly the
#                    selected trees: extent_exact
#     PROOF_RULE     on a grammar without a preference cycle no rival comes back: no_self_rival
#   The twin answers (with fuel 1 + twice the size of the descriptor universe)
#     PROOF_ANSWER   the exact parser answers: exact_parser_answers
#     PROOF_ORACLE_ANSWERS, PROOF_EXTENT_ANSWERS  the oracles answer: oracle_answers,
#                    chosen_answers, extent_answers
#   LL(1) grammars
#     PROOF_TABLES   no conflict by the tables means LL(1): tables_ll1_sound
#     PROOF_LL1      an LL(1) grammar is unambiguous, LL(1) at x decides x: ll1_unambiguous, ll1_at
#     PROOF_LL1_AT_TABLES  the same at one nonterminal: tables_ll1_at
#   Checks, however the steps were computed
#     PROOF_VIEW     a closed set of steps misses no step of any parse tree: steps_every_parse_step
#     PROOF_NEED     a set of steps passing the check by need misses no step of any parse tree:
#                    need_every_parse_step
#     PROOF_NEED2    the same with two tokens of lookahead (TABLES2.bend), as ApusApus predicts:
#                    need2_every_parse_step
#   Covers
#     PROOF_COVER    covers compose and carry every parse step back: covers_chain,
#                    cover_every_parse_step
#     PROOF_INLINE   inline is a cover: inline_covers, inline_is
#     PROOF_ABSTRACT abstract is a cover: abstract_covers, abstract_is
#     PROOF_GROUP    group is a cover: group_covers
#     PROOF_LOOP     loop (left recursion as right recursion of L) is a cover: loop_covers
#     PROOF_FACTOR   a factoring, its primitives admitted, is a cover: factor_covers
#   The phases through a factoring
#     PROOF_ORACLE, PROOF_EXTENT  the oracles on G's steps or a factoring's carried back keep
#                    and select exactly the same trees: oracle_with, extent_with
#
# The rest are the steps of these proofs.

def Laws.prune_every_parse_step(fuel, grammar, start, input, set, got):
  ProofPrune.prune_every_parse_step(fuel, grammar, start, input, set, got)

def Laws.gll_bsr_exact(fuel, grammar, start, input, set, got):
  ProofExact.gll_bsr_exact(fuel, grammar, start, input, set, got)

def Laws.exact_trees_spell(fuel, grammar, start, input, set, got, tree, fitting, inSet, long):
  ProofSpell.exact_trees_spell(fuel, grammar, start, input, set, got, tree, fitting, inSet, long)

def Laws.oracle_exact(fuel, grammar, gmarks, rmarks, start, input, set, got):
  ProofOracle.oracle_exact(fuel, grammar, gmarks, rmarks, start, input, set, got)

def Laws.extent_exact(fuel, grammar, gmarks, rmarks, emarks, start, input, set3, got):
  ProofExtent.extent_exact(fuel, grammar, gmarks, rmarks, emarks, start, input, set3, got)

def Laws.no_self_rival(grammar, marks, q, m, ch, real, o, wf, fit, full):
  ProofRule.no_self_rival(grammar, marks, q, m, ch, real, o, wf, fit, full)

def Laws.exact_parser_answers(grammar, start, input):
  ProofAnswer.exact_parser_answers(grammar, start, input)

def Laws.oracle_answers(grammar, gmarks, rmarks, start, input):
  ProofOracleAnswers.oracle_answers(grammar, gmarks, rmarks, start, input)

def Laws.chosen_answers(grammar, gmarks, rmarks, start, input):
  ProofExtentAnswers.chosen_answers(grammar, gmarks, rmarks, start, input)

def Laws.extent_answers(grammar, gmarks, rmarks, emarks, start, input):
  ProofExtentAnswers.extent_answers(grammar, gmarks, rmarks, emarks, start, input)

def Laws.tables_ll1_sound(fuel, grammar, start, ok):
  ProofTables.tables_ll1_sound(fuel, grammar, start, ok)

def Laws.ll1_unambiguous(grammar, start, input, tree1, tree2, ll1, rr1, rl1, rr2, rl2):
  ProofLl1.ll1_unambiguous(grammar, start, input, tree1, tree2, ll1, rr1, rl1, rr2, rl2)

def Laws.ll1_at(grammar, start, input1, input2, tree1, tree2, x, q1, q2, k, ll1, rr1, rl1, rr2, rl2, l1, l2, n1, n2, same):
  ProofLl1.ll1_at(grammar, start, input1, input2, tree1, tree2, x, q1, q2, k, ll1, rr1, rl1, rr2, rl2, l1, l2, n1, n2, same)

def Laws.tables_ll1_at(fuel, grammar, start, x, ok):
  ProofLl1AtTables.tables_ll1_at(fuel, grammar, start, x, ok)

def Laws.steps_every_parse_step(fuel, grammar, start, input, steps, set, got):
  ProofView.steps_every_parse_step(fuel, grammar, start, input, steps, set, got)

def Laws.covers_chain(g, start, f1, s1, f2, s2, c1, c2, cov1, cov2):
  ProofCover.covers_chain(g, start, f1, s1, f2, s2, c1, c2, cov1, cov2)

def Laws.cover_every_parse_step(g, start, f, startF, chain, input, set, cover, every):
  ProofCover.cover_every_parse_step(g, start, f, startF, chain, input, set, cover, every)

def Laws.inline_covers(g, start, p, y, gamma, dead, hp, nx, ndx, ndy):
  ProofInline.inline_covers(g, start, p, y, gamma, dead, hp, nx, ndx, ndy)

def Laws.inline_is(g, p, y, gamma, dead, hp):
  ProofInline.inline_is(g, p, y, gamma, dead, hp)

def Laws.abstract_covers(g, start, x, p0, rest, a0, n, dead, hs, hal):
  ProofAbstract.abstract_covers(g, start, x, p0, rest, a0, n, dead, hs, hal)

def Laws.abstract_is(g, x, p0, rest, a, n, dead):
  ProofAbstract.abstract_is(g, x, p0, rest, a, n, dead)

def Laws.factor_covers(prims, g, start, ok):
  ProofFactor.factor_covers(prims, g, start, ok)

def Laws.oracle_with(fuel, grammar, source, gmarks, rmarks, start, input, set, got):
  ProofOracle.oracle_with(fuel, grammar, source, gmarks, rmarks, start, input, set, got)

def Laws.extent_with(fuel, grammar, source, gmarks, rmarks, emarks, start, input, set3, got):
  ProofExtent.extent_with(fuel, grammar, source, gmarks, rmarks, emarks, start, input, set3, got)

def Laws.group_covers(g, start, x, p0, rest, b, dead, hs):
  ProofGroup.group_covers(g, start, x, p0, rest, b, dead, hs)

def Laws.loop_covers(g, start, x, pb, pr, l, dead, ok):
  ProofLoop.loop_covers(g, start, x, pb, pr, l, dead, ok)

def Laws.need_every_parse_step(fuel, grammar, start, input, steps, set, got):
  ProofNeed.need_every_parse_step(fuel, grammar, start, input, steps, set, got)

def Laws.need2_every_parse_step(fuel, grammar, start, input, steps, set, got):
  ProofNeed2.need2_every_parse_step(fuel, grammar, start, input, steps, set, got)
