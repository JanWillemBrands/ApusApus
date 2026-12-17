import Base
import ./Facade.bend as Cnp
import ../SYNTAX.bend as Spec
import ../CORE.bend as Core

# The handwritten C reader supplies the grammar and input terms. It intentionally
# stays outside Bend until the lexer phase is specified in Bend itself.

def readGrammar() -> IO(+List<Spec.Production>):
  import "./ReaderEffect.c"
  import "./ReaderEffect.js"

def readInput() -> IO(+List<Nat>):
  import "./ReaderEffect.c"
  import "./ReaderEffect.js"

# Keep the surface constructors reachable while the C reader is being developed.
def touchGrammar(grammar: +List<Spec.Production>) -> +List<Spec.Production>:
  match grammar:
    case Nil{}:
      []
    case Con{+production, rest}:
      match production:
        case Spec.Production{lhs, +rhs}:
          grammar

def bsrPrefix(first: Bool) -> String:
  match first:
    case True{}:
      ""
    case False{}:
      " "

def pathText(path: +List<Nat>, first: Bool) -> String:
  match path:
    case Nil{}:
      ""
    case Con{value, rest}:
      match first:
        case True{}:
          Nat.show(value) ++ pathText(rest, False{})
        case False{}:
          "," ++ Nat.show(value) ++ pathText(rest, False{})

def writtenBsrText(b: Spec.Bsr) -> String:
  match b:
    case Spec.Bsr{Spec.Slot{index, +path}, i, k, j}:
      Nat.show(index) ++ "/" ++ pathText(path, True{}) ++ ":" ++ Nat.show(i) ++ ":" ++ Nat.show(k) ++ ":" ++ Nat.show(j)

def bsrText(b: Core.Bsr) -> String:
  match b:
    case Core.Bsr{q, dot, i, k, j}:
      Nat.show(q) ++ ":" ++ Nat.show(dot) ++ ":" ++ Nat.show(i) ++ ":" ++ Nat.show(k) ++ ":" ++ Nat.show(j)

def writtenTexts(steps: +List<Spec.Bsr>, first: Bool) -> String:
  match steps:
    case Nil{}:
      ""
    case Con{+step, rest}:
      bsrPrefix(first) ++ writtenBsrText(step) ++ writtenTexts(rest, False{})

def bsrTexts(steps: +List<Core.Bsr>, first: Bool) -> String:
  match steps:
    case Nil{}:
      ""
    case Con{+step, rest}:
      bsrPrefix(first) ++ bsrText(step) ++ bsrTexts(rest, False{})

def countText(written: Maybe<&2, +List<Spec.Bsr>>) -> String:
  match written:
    case Some{+steps}:
      match steps:
        case Nil{}:
          "false 0"
        case Con{_, _}:
          "true " ++ Nat.show(List.length(&2, Spec.Bsr, steps)) ++ " " ++ writtenTexts(steps, True{})
    case None{}:
      "false 0"

def main() -> IO(Unit):
  do IO<Unit>:
    grammar : +List<Spec.Production> <- readGrammar()
    input : +List<Nat> <- readInput()
    written : Maybe<&2, +List<Spec.Bsr>> = Cnp.writtenSteps(touchGrammar(grammar), input)
    IO.print(countText(written))
