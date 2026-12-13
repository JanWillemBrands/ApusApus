import Base
import ./CORE.bend as Core
import ./GLL.bend as Gll
import ./_scratch_reuse.bend as Lz

def nt(x: Nat) -> Core.Sym:
  Core.Nonterminal{x, Core.Anything{}}

def tm(t: Nat) -> Core.Sym:
  Core.Terminal{t}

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

def lcount(m: Maybe<&2, +List<Core.Bsr>>) -> +List<Nat>:
  match m:
    case Some{+ys}:
      [List.length(&2, Core.Bsr, ys), dups(ys)]
    case None{}:
      [999n]

# S ::= A b | A c ;  A ::= a
def g3() -> +List<Core.Production>:
  [Core.Production{0n, [nt(1n), tm(2n)]}, Core.Production{0n, [nt(1n), tm(3n)]}, Core.Production{1n, [tm(1n)]}]

# S ::= A B b | A B c ;  A ::= a ; B ::= a a
def g4() -> +List<Core.Production>:
  [Core.Production{0n, [nt(1n), nt(2n), tm(2n)]}, Core.Production{0n, [nt(1n), nt(2n), tm(3n)]}, Core.Production{1n, [tm(1n)]}, Core.Production{2n, [tm(1n), tm(1n)]}]

def main() -> +List<+List<Nat>>:
  [lcount(Lz.lazySteps(500n, g3(), 0n, [1n, 3n])), lcount(Lz.lazySteps(500n, g4(), 0n, [1n, 1n, 1n, 3n]))]
