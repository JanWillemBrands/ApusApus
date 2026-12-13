import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./NEED.bend as N
import ./LAZY.bend as Old
import ./_scratch_reuse.bend as New

def nt(x: Nat) -> Core.Sym:
  Core.Nonterminal{x, Core.Anything{}}

def tm(t: Nat) -> Core.Sym:
  Core.Terminal{t}

def P(x: Nat, r: +List<Core.Sym>) -> Core.Production:
  Core.Production{x, r}

def dupIf(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

def dups(ys: +List<Core.Bsr>) -> Nat:
  match ys:
    case Nil{}:
      0n
    case Con{+y, +rest}:
      dupIf(Core.member(y, rest), dups(rest))

def ok(m: Maybe<&2, +List<Core.Bsr>>) -> Nat:
  match m:
    case Some{s}:
      1n
    case None{}:
      0n

def six(+a: +List<Nat>, +b: +List<Nat>) -> +List<Nat>:
  List.append(&2, Nat, a, b)

def stats(m: Maybe<&2, +List<Core.Bsr>>, +g: +List<Core.Production>, +input: +List<Nat>) -> +List<Nat>:
  match m:
    case None{}:
      [999n]
    case Some{+a}:
      [List.length(&2, Core.Bsr, a), dups(a), ok(N.checkByTables(400n, g, 0n, input, a))]

# [steps, dups, passes the check by need] for old, then new
def one(+g: +List<Core.Production>, +input: +List<Nat>) -> +List<Nat>:
  six(stats(Old.lazySteps(400n, g, 0n, input), g, input), stats(New.lazySteps(400n, g, 0n, input), g, input))

def main() -> +List<+List<Nat>>:
  [ one([P(0n, [nt(1n), tm(2n)]), P(0n, [nt(1n), tm(3n)]), P(1n, [tm(1n)])], [1n, 3n]),
    one([P(0n, [nt(1n), nt(2n), tm(2n)]), P(0n, [nt(1n), nt(2n), tm(3n)]), P(1n, [tm(1n)]), P(2n, [tm(1n), tm(1n)])], [1n, 1n, 1n, 3n]),
    one([P(0n, [nt(0n), nt(0n)]), P(0n, [tm(1n)]), P(0n, [])], [1n, 1n, 1n]),
    one([P(0n, [nt(1n), tm(2n)]), P(0n, [nt(1n), tm(3n)]), P(1n, [nt(1n), tm(1n)]), P(1n, [tm(1n)]), P(1n, [])], [1n, 1n, 2n]),
    one([P(0n, [nt(1n), nt(2n)]), P(0n, [nt(1n), tm(4n)]), P(1n, [tm(1n), nt(3n)]), P(3n, [tm(2n)]), P(3n, []), P(2n, [tm(4n)])], [1n, 2n, 4n]),
    one([P(0n, [nt(1n), tm(2n)]), P(0n, [nt(1n), tm(2n), tm(2n)]), P(1n, [nt(2n), nt(2n)]), P(2n, [tm(1n)]), P(2n, [])], [1n, 2n, 2n]),
    one([P(0n, [nt(1n), nt(1n)]), P(1n, [tm(1n), nt(1n)]), P(1n, [])], [1n, 1n]) ]
