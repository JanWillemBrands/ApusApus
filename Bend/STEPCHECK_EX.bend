import Base
import ./SYNTAX.bend as Spec
import ./STEPCHECK.bend as SC
import ./swift/loop.bend as Loop

# CHECKING SWIFT'S STEPS ON EXAMPLES. X = "a" { "b" } "c" on abbbc, the steps Swift Apus recorded
# (swift/loop.bend): they pass the check by need. With the step after the loop dropped, the check
# names it.

def isClosed(r: SC.StepReport) -> Bool:
  match r:
    case SC.Closed{n}:
      True{}
    case _:
      False{}

def missingOf(r: SC.StepReport) -> +List<Spec.Bsr>:
  match r:
    case SC.Open{+m, h}:
      m
    case _:
      []

def keep(same: Bool, +y: Spec.Bsr, ys: +List<Spec.Bsr>) -> +List<Spec.Bsr>:
  match same:
    case True{}:
      ys
    case False{}:
      y <> ys

def dropOne(+x: Spec.Bsr, ys: +List<Spec.Bsr>) -> +List<Spec.Bsr>:
  match ys:
    case Nil{}:
      []
    case Con{+y, rest}:
      keep(Spec.bsrMember(y, [x]), y, dropOne(x, rest))

def afterLoop() -> Spec.Bsr:
  Spec.Bsr{Spec.Slot{0n, [2n]}, 0n, 1n, 4n}

law swift_loop_closed:
  {isClosed(SC.stepsReport(Loop.grammar(), Loop.start(), Loop.input(), Loop.swiftSteps())) == True{} : Bool}

def swift_loop_closed():
  {==}

law swift_loop_names_missing:
  {Spec.bsrMember(afterLoop(), missingOf(SC.stepsReport(Loop.grammar(), Loop.start(), Loop.input(), dropOne(afterLoop(), Loop.swiftSteps())))) == True{} : Bool}

def swift_loop_names_missing():
  {==}
