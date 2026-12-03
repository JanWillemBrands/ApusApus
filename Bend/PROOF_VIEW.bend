import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./CHECK.bend as Check
import ./VIEW.bend as View
import ./PROOF_GLL.bend as G

# A CLOSED SET OF STEPS HAS EVERY STEP OF EVERY PARSE TREE. The view of the steps is a GLL
# state; when it passes the closedness check, PROOF_GLL.bend's walk over a parse tree finds
# every step of the tree in the state's steps, which are the given steps. Nothing about the
# algorithm that computed them is used.

law steps_every_parse_step:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {View.checkedSteps(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(grammar, start, input, set)

def steps_every_parse_step(fuel, grammar, start, input, steps, set, got):
  G.checked_run(Gll.GDone{View.viewOf(fuel, Gll.NoPred{}, grammar, start, input, steps)}, grammar, start, input, set, got)
