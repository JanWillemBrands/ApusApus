import Base
import ../SYNTAX.bend as Spec
import ../EBNF.bend as E
import ../CORE.bend as Core
import ../COMPARE.bend as Compare

# The CNP facade accepts the same grammar-as-written model as tinyGLL's
# Parser.swift. The lexer and surface-text reader remain host effects; this layer
# owns EBNF lowering and the exact CNP result.

def coreSteps(+grammar: +List<Spec.Production>, +input: +List<Nat>) -> Maybe<&2, +List<Core.Bsr>>:
  Compare.stepsOf(Compare.Exact{}, E.coreOf(E.towardsSwift(grammar)), 0n, input)

def mapWritten(found: Maybe<&2, +List<Core.Bsr>>, tr: E.Translation) -> Maybe<&2, +List<Spec.Bsr>>:
  match found:
    case Some{+steps}:
      Some{E.stepsToSwift(E.originsIn(tr), steps)}
    case None{}:
      None{}

def writtenStepsFor(+tr: E.Translation, +input: +List<Nat>) -> Maybe<&2, +List<Spec.Bsr>>:
  mapWritten(Compare.stepsOf(Compare.Exact{}, E.coreOf(tr), 0n, input), tr)

def writtenSteps(+grammar: +List<Spec.Production>, +input: +List<Nat>) -> Maybe<&2, +List<Spec.Bsr>>:
  writtenStepsFor(E.towardsSwift(grammar), input)

def accepts(found: Maybe<&2, +List<Core.Bsr>>) -> Bool:
  match found:
    case Some{+steps}:
      Bool.not(List.is_empty(&2, Core.Bsr, steps))
    case None{}:
      False{}
