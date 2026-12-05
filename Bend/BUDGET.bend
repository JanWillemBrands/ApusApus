import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll

# THE BUDGET OF THE LAZY PARSER (LazyCNP.md, section 8, item 4): the fuel one inline run needs at
# most, and whether a run finished. Proven in PROOF_BUDGET.bend (`lazy_finishes`).

# The items of a right side from the dot on.
def left(items: +List<Core.Sym>, d: Nat) -> Nat:
  match items d:
    case Nil{} _:
      0n
    case Con{x, +rest} 0n:
      1n+left(rest, 0n)
    case Con{x, +rest} 1n+m:
      left(rest, m)

def tri(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      1n+1n+1n+tri(m)

def kt(+k: Nat, u: Nat) -> Nat:
  match u:
    case 0n:
      0n
    case 1n+m:
      Nat.add(k, kt(k, m))

def maxN(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n +y:
      y
    case 1n+(+x) 0n:
      1n+x
    case 1n+x 1n+y:
      1n+maxN(x, y)

def maxLeft(g: +List<Core.Production>) -> Nat:
  match g:
    case Nil{}:
      0n
    case Con{Core.Production{lhs, +rhs}, +rest}:
      maxN(left(rhs, 0n), maxLeft(rest))

# The price of covering one pair: a call made in place, its items and its caller's return.
def kOf(+g: +List<Core.Production>) -> Nat:
  1n+1n+1n+tri(maxLeft(g))

# The (production, position) pairs: a call of a production's nonterminal there.
type PJ is Data:
  PJ{p: Nat, j: Nat}

def uJ(+p: Nat, m: Nat) -> +List<PJ>:
  match m:
    case 0n:
      [PJ{p, 0n}]
    case 1n+(+r):
      PJ{p, 1n+r} <> uJ(p, r)

def uP(c: Nat, +n: Nat) -> +List<PJ>:
  match c:
    case 0n:
      []
    case 1n+(+r):
      List.append(&2, PJ, uJ(r, n), uP(r, n))

def pairs(+g: +List<Core.Production>, +input: +List<Nat>) -> +List<PJ>:
  uP(List.length(&2, Core.Production, g), List.length(&2, Nat, input))

# The fuel one inline run needs at most: 3 + 3R + (3R + 3) per pair.
def depthBound(+g: +List<Core.Production>, +input: +List<Nat>) -> Nat:
  1n+1n+1n+Nat.add(tri(maxLeft(g)), kt(kOf(g), List.length(&2, PJ, pairs(g, input))))

def isDone(r: Gll.GRun) -> Bool:
  match r:
    case Gll.GDone{s}:
      True{}
    case Gll.OutOfFuel{s}:
      False{}
