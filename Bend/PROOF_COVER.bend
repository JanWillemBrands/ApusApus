import Base
import ./LEMMAS.bend as Lemma
import ./CORE.bend as Core
import ./COVER.bend as C
import ./PROOF_GLL.bend as G
import ./PROOF_LL1.bend as PL
import ./VIEW.bend as View
import ./LAZY.bend as Lz
import ./PROOF_VIEW.bend as PV
import ./PROOF_LAZY.bend as PLz

# COVERS CARRY EVERY PARSE STEP BACK. The map from F's steps to G's is monotone (more steps of F,
# more steps of G), so covers compose, and a set with every step of every parse tree of F,
# carried back through a cover, has every step of every parse tree of G.

# ======== STEPS IN APPENDED LISTS ========

def app_left_pick(+x: Core.Bsr, +y: Core.Bsr, +rest: +List<Core.Bsr>, +b: +List<Core.Bsr>,
  c: Either<{Core.bsrEq(x, y) == True{} : Bool}, {Core.member(x, rest) == True{} : Bool}>,
  later: {Core.member(x, rest) == True{} : Bool} -> {Core.member(x, List.append(&2, Core.Bsr, rest, b)) == True{} : Bool})
  -> {Bool.or(Core.bsrEq(x, y), Core.member(x, List.append(&2, Core.Bsr, rest, b))) == True{} : Bool}:
  match c:
    case Inl{e}:
      Lemma.or_true_left_intro(Core.bsrEq(x, y), Core.member(x, List.append(&2, Core.Bsr, rest, b)), e)
    case Inr{m}:
      Lemma.or_true_right_intro(Core.bsrEq(x, y), Core.member(x, List.append(&2, Core.Bsr, rest, b)), later(m))

law member_app_left:
  for a: +List<Core.Bsr>
  for +b: +List<Core.Bsr>
  for +x: Core.Bsr
  for m: {Core.member(x, a) == True{} : Bool}
  {Core.member(x, List.append(&2, Core.Bsr, a, b)) == True{} : Bool}

def member_app_left(a, b, x, m):
  match a:
    case Nil{}:
      Empty.absurd({Core.member(x, b) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+y, +rest}:
      app_left_pick(x, y, rest, b, Lemma.or_true_cases(Core.bsrEq(x, y), Core.member(x, rest), m),
        later => member_app_left(rest, b, x, later))

law member_app_right:
  for a: +List<Core.Bsr>
  for +b: +List<Core.Bsr>
  for +x: Core.Bsr
  for m: {Core.member(x, b) == True{} : Bool}
  {Core.member(x, List.append(&2, Core.Bsr, a, b)) == True{} : Bool}

def member_app_right(a, b, x, m):
  match a:
    case Nil{}:
      m
    case Con{+y, +rest}:
      Lemma.or_true_right_intro(Core.bsrEq(x, y), Core.member(x, List.append(&2, Core.Bsr, rest, b)), member_app_right(rest, b, x, m))

law all_in_weaken_left:
  for xs: +List<Core.Bsr>
  for +a: +List<Core.Bsr>
  for +b: +List<Core.Bsr>
  for +h: {Core.allIn(xs, a) == True{} : Bool}
  {Core.allIn(xs, List.append(&2, Core.Bsr, a, b)) == True{} : Bool}

def all_in_weaken_left(xs, a, b, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(Core.member(x, List.append(&2, Core.Bsr, a, b)), Core.allIn(rest, List.append(&2, Core.Bsr, a, b)),
        member_app_left(a, b, x, Lemma.and_true_left(Core.member(x, a), Core.allIn(rest, a), h)),
        all_in_weaken_left(rest, a, b, Lemma.and_true_right_side(Core.member(x, a), Core.allIn(rest, a), h)))

law all_in_weaken_right:
  for xs: +List<Core.Bsr>
  for +a: +List<Core.Bsr>
  for +b: +List<Core.Bsr>
  for +h: {Core.allIn(xs, b) == True{} : Bool}
  {Core.allIn(xs, List.append(&2, Core.Bsr, a, b)) == True{} : Bool}

def all_in_weaken_right(xs, a, b, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(Core.member(x, List.append(&2, Core.Bsr, a, b)), Core.allIn(rest, List.append(&2, Core.Bsr, a, b)),
        member_app_right(a, b, x, Lemma.and_true_left(Core.member(x, b), Core.allIn(rest, b), h)),
        all_in_weaken_right(rest, a, b, Lemma.and_true_right_side(Core.member(x, b), Core.allIn(rest, b), h)))

law all_in_trans:
  for xs: +List<Core.Bsr>
  for +ys: +List<Core.Bsr>
  for +zs: +List<Core.Bsr>
  for +hx: {Core.allIn(xs, ys) == True{} : Bool}
  for +hy: {Core.allIn(ys, zs) == True{} : Bool}
  {Core.allIn(xs, zs) == True{} : Bool}

def all_in_trans(xs, ys, zs, hx, hy):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(Core.member(x, zs), Core.allIn(rest, zs),
        G.all_in_member(ys, zs, x, hy, Lemma.and_true_left(Core.member(x, ys), Core.allIn(rest, ys), hx)),
        all_in_trans(rest, ys, zs, Lemma.and_true_right_side(Core.member(x, ys), Core.allIn(rest, ys), hx), hy))

# ======== THE MAP IS MONOTONE ========

# One step's joins are among the joins of any set that has the step.
def joins_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +p0: Nat, +d0: Nat, +i: Nat, +q: Nat, +ed: Nat, +k: Nat, +j: Nat,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.joinOf(y, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j)) == True{} : Bool})
  -> {Core.allIn(C.joinOf(y, p0, d0, i, q, ed, k, j), List.append(&2, Core.Bsr, C.joinOf(z, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.joinOf(_, p0, d0, i, q, ed, k, j), List.append(&2, Core.Bsr, C.joinOf(z, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j))) == True{} : Bool}
      all_in_weaken_left(C.joinOf(z, p0, d0, i, q, ed, k, j), C.joinOf(z, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j), PL.all_in_refl(C.joinOf(z, p0, d0, i, q, ed, k, j)))
    case Inr{m}:
      all_in_weaken_right(C.joinOf(y, p0, d0, i, q, ed, k, j), C.joinOf(z, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j), later(m))

law join_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +p0: Nat
  for +d0: Nat
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for +k: Nat
  for +j: Nat
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.joinOf(y, p0, d0, i, q, ed, k, j), C.joins(set, p0, d0, i, q, ed, k, j)) == True{} : Bool}

def join_member(set, y, p0, d0, i, q, ed, k, j, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.joinOf(y, p0, d0, i, q, ed, k, j), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      joins_pick(y, z, rest, p0, d0, i, q, ed, k, j, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => join_member(rest, y, p0, d0, i, q, ed, k, j, later))

law joins_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +p0: Nat
  for +d0: Nat
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for +k: Nat
  for +j: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.joins(s1, p0, d0, i, q, ed, k, j), C.joins(s2, p0, d0, i, q, ed, k, j)) == True{} : Bool}

def joins_mono(s1, s2, p0, d0, i, q, ed, k, j, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.joinOf(y, p0, d0, i, q, ed, k, j), C.joins(rest, p0, d0, i, q, ed, k, j), C.joins(s2, p0, d0, i, q, ed, k, j),
        join_member(s2, y, p0, d0, i, q, ed, k, j, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        joins_mono(rest, s2, p0, d0, i, q, ed, k, j, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))


# ======== THE ROOTS ARE MONOTONE ========

def base_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +xp: Nat,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.stepIf(C.isLink(y, xp), y), C.baseRoots(rest, xp)) == True{} : Bool})
  -> {Core.allIn(C.stepIf(C.isLink(y, xp), y), List.append(&2, Core.Bsr, C.stepIf(C.isLink(z, xp), z), C.baseRoots(rest, xp))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.stepIf(C.isLink(_, xp), _), List.append(&2, Core.Bsr, C.stepIf(C.isLink(z, xp), z), C.baseRoots(rest, xp))) == True{} : Bool}
      all_in_weaken_left(C.stepIf(C.isLink(z, xp), z), C.stepIf(C.isLink(z, xp), z), C.baseRoots(rest, xp), PL.all_in_refl(C.stepIf(C.isLink(z, xp), z)))
    case Inr{m}:
      all_in_weaken_right(C.stepIf(C.isLink(y, xp), y), C.stepIf(C.isLink(z, xp), z), C.baseRoots(rest, xp), later(m))

law base_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +xp: Nat
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.stepIf(C.isLink(y, xp), y), C.baseRoots(set, xp)) == True{} : Bool}

def base_member(set, y, xp, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.stepIf(C.isLink(y, xp), y), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      base_pick(y, z, rest, xp, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => base_member(rest, y, xp, later))

law base_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +xp: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.baseRoots(s1, xp), C.baseRoots(s2, xp)) == True{} : Bool}

def base_mono(s1, s2, xp, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.stepIf(C.isLink(y, xp), y), C.baseRoots(rest, xp), C.baseRoots(s2, xp),
        base_member(s2, y, xp, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        base_mono(rest, s2, xp, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))

def ext_set_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +lp: Nat, +roots: +List<Core.Bsr>,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.extendOne(y, lp, roots), C.extendAll(rest, lp, roots)) == True{} : Bool})
  -> {Core.allIn(C.extendOne(y, lp, roots), List.append(&2, Core.Bsr, C.extendOne(z, lp, roots), C.extendAll(rest, lp, roots))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.extendOne(_, lp, roots), List.append(&2, Core.Bsr, C.extendOne(z, lp, roots), C.extendAll(rest, lp, roots))) == True{} : Bool}
      all_in_weaken_left(C.extendOne(z, lp, roots), C.extendOne(z, lp, roots), C.extendAll(rest, lp, roots), PL.all_in_refl(C.extendOne(z, lp, roots)))
    case Inr{m}:
      all_in_weaken_right(C.extendOne(y, lp, roots), C.extendOne(z, lp, roots), C.extendAll(rest, lp, roots), later(m))

law ext_set_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +lp: Nat
  for +roots: +List<Core.Bsr>
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.extendOne(y, lp, roots), C.extendAll(set, lp, roots)) == True{} : Bool}

def ext_set_member(set, y, lp, roots, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.extendOne(y, lp, roots), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      ext_set_pick(y, z, rest, lp, roots, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => ext_set_member(rest, y, lp, roots, later))

law ext_set_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +lp: Nat
  for +roots: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.extendAll(s1, lp, roots), C.extendAll(s2, lp, roots)) == True{} : Bool}

def ext_set_mono(s1, s2, lp, roots, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.extendOne(y, lp, roots), C.extendAll(rest, lp, roots), C.extendAll(s2, lp, roots),
        ext_set_member(s2, y, lp, roots, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        ext_set_mono(rest, s2, lp, roots, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))

def ext_roots_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +p: Nat, +d: Nat, +i: Nat, +k: Nat, +j: Nat, +lp: Nat,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.extendRoot(y, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp)) == True{} : Bool})
  -> {Core.allIn(C.extendRoot(y, p, d, i, k, j, lp), List.append(&2, Core.Bsr, C.extendRoot(z, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.extendRoot(_, p, d, i, k, j, lp), List.append(&2, Core.Bsr, C.extendRoot(z, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp))) == True{} : Bool}
      all_in_weaken_left(C.extendRoot(z, p, d, i, k, j, lp), C.extendRoot(z, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp), PL.all_in_refl(C.extendRoot(z, p, d, i, k, j, lp)))
    case Inr{m}:
      all_in_weaken_right(C.extendRoot(y, p, d, i, k, j, lp), C.extendRoot(z, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp), later(m))

law ext_roots_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +p: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +lp: Nat
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.extendRoot(y, p, d, i, k, j, lp), C.extendBy(set, p, d, i, k, j, lp)) == True{} : Bool}

def ext_roots_member(set, y, p, d, i, k, j, lp, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.extendRoot(y, p, d, i, k, j, lp), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      ext_roots_pick(y, z, rest, p, d, i, k, j, lp, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => ext_roots_member(rest, y, p, d, i, k, j, lp, later))

law ext_roots_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +p: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +lp: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.extendBy(s1, p, d, i, k, j, lp), C.extendBy(s2, p, d, i, k, j, lp)) == True{} : Bool}

def ext_roots_mono(s1, s2, p, d, i, k, j, lp, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.extendRoot(y, p, d, i, k, j, lp), C.extendBy(rest, p, d, i, k, j, lp), C.extendBy(s2, p, d, i, k, j, lp),
        ext_roots_member(s2, y, p, d, i, k, j, lp, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        ext_roots_mono(rest, s2, p, d, i, k, j, lp, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))

def rooted_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +i: Nat, +q: Nat, +ed: Nat, +k: Nat, +j: Nat,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.rootedOne(y, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j)) == True{} : Bool})
  -> {Core.allIn(C.rootedOne(y, i, q, ed, k, j), List.append(&2, Core.Bsr, C.rootedOne(z, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.rootedOne(_, i, q, ed, k, j), List.append(&2, Core.Bsr, C.rootedOne(z, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j))) == True{} : Bool}
      all_in_weaken_left(C.rootedOne(z, i, q, ed, k, j), C.rootedOne(z, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j), PL.all_in_refl(C.rootedOne(z, i, q, ed, k, j)))
    case Inr{m}:
      all_in_weaken_right(C.rootedOne(y, i, q, ed, k, j), C.rootedOne(z, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j), later(m))

law rooted_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for +k: Nat
  for +j: Nat
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.rootedOne(y, i, q, ed, k, j), C.rooted(set, i, q, ed, k, j)) == True{} : Bool}

def rooted_member(set, y, i, q, ed, k, j, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.rootedOne(y, i, q, ed, k, j), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      rooted_pick(y, z, rest, i, q, ed, k, j, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => rooted_member(rest, y, i, q, ed, k, j, later))

law rooted_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for +k: Nat
  for +j: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.rooted(s1, i, q, ed, k, j), C.rooted(s2, i, q, ed, k, j)) == True{} : Bool}

def rooted_mono(s1, s2, i, q, ed, k, j, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.rootedOne(y, i, q, ed, k, j), C.rooted(rest, i, q, ed, k, j), C.rooted(s2, i, q, ed, k, j),
        rooted_member(s2, y, i, q, ed, k, j, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        rooted_mono(rest, s2, i, q, ed, k, j, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))

def head_pick(+y: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +i: Nat, +q: Nat, +ed: Nat,
  c: Either<{Core.bsrEq(y, z) == True{} : Bool}, {Core.member(y, rest) == True{} : Bool}>,
  later: {Core.member(y, rest) == True{} : Bool} -> {Core.allIn(C.headOne(y, i, q, ed), C.rootedHead(rest, i, q, ed)) == True{} : Bool})
  -> {Core.allIn(C.headOne(y, i, q, ed), List.append(&2, Core.Bsr, C.headOne(z, i, q, ed), C.rootedHead(rest, i, q, ed))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, y, z, G.bsr_eq_sound(y, z, e)) : {Core.allIn(C.headOne(_, i, q, ed), List.append(&2, Core.Bsr, C.headOne(z, i, q, ed), C.rootedHead(rest, i, q, ed))) == True{} : Bool}
      all_in_weaken_left(C.headOne(z, i, q, ed), C.headOne(z, i, q, ed), C.rootedHead(rest, i, q, ed), PL.all_in_refl(C.headOne(z, i, q, ed)))
    case Inr{m}:
      all_in_weaken_right(C.headOne(y, i, q, ed), C.headOne(z, i, q, ed), C.rootedHead(rest, i, q, ed), later(m))

law head_member:
  for set: +List<Core.Bsr>
  for +y: Core.Bsr
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for m: {Core.member(y, set) == True{} : Bool}
  {Core.allIn(C.headOne(y, i, q, ed), C.rootedHead(set, i, q, ed)) == True{} : Bool}

def head_member(set, y, i, q, ed, m):
  match set:
    case Nil{}:
      Empty.absurd({Core.allIn(C.headOne(y, i, q, ed), []) == True{} : Bool}, Lemma.false_is_not_true(m))
    case Con{+z, +rest}:
      head_pick(y, z, rest, i, q, ed, Lemma.or_true_cases(Core.bsrEq(y, z), Core.member(y, rest), m),
        later => head_member(rest, y, i, q, ed, later))

law head_mono:
  for s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +i: Nat
  for +q: Nat
  for +ed: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.rootedHead(s1, i, q, ed), C.rootedHead(s2, i, q, ed)) == True{} : Bool}

def head_mono(s1, s2, i, q, ed, h):
  match s1:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      G.all_in_app(C.headOne(y, i, q, ed), C.rootedHead(rest, i, q, ed), C.rootedHead(s2, i, q, ed),
        head_member(s2, y, i, q, ed, Lemma.and_true_left(Core.member(y, s2), Core.allIn(rest, s2), h)),
        head_mono(rest, s2, i, q, ed, Lemma.and_true_right_side(Core.member(y, s2), Core.allIn(rest, s2), h)))

# Both halves of an append grow.
law all_in_app_both:
  for +a1: +List<Core.Bsr>
  for +b1: +List<Core.Bsr>
  for +a2: +List<Core.Bsr>
  for +b2: +List<Core.Bsr>
  for +ha: {Core.allIn(a1, a2) == True{} : Bool}
  for +hb: {Core.allIn(b1, b2) == True{} : Bool}
  {Core.allIn(List.append(&2, Core.Bsr, a1, b1), List.append(&2, Core.Bsr, a2, b2)) == True{} : Bool}

def all_in_app_both(a1, b1, a2, b2, ha, hb):
  G.all_in_app(a1, b1, List.append(&2, Core.Bsr, a2, b2), all_in_weaken_left(a1, a2, b2, ha), all_in_weaken_right(b1, a2, b2, hb))

# extendAll grows with the roots too.
law ext_one_roots:
  for y: Core.Bsr
  for +lp: Nat
  for +r1: +List<Core.Bsr>
  for +r2: +List<Core.Bsr>
  for +h: {Core.allIn(r1, r2) == True{} : Bool}
  {Core.allIn(C.extendOne(y, lp, r1), C.extendOne(y, lp, r2)) == True{} : Bool}

def ext_one_roots(y, lp, r1, r2, h):
  match y:
    case Core.Bsr{+p, +d, +i, +k, +j}:
      ext_roots_mono(r1, r2, p, d, i, k, j, lp, h)

law ext_all_roots:
  for set: +List<Core.Bsr>
  for +lp: Nat
  for +r1: +List<Core.Bsr>
  for +r2: +List<Core.Bsr>
  for +h: {Core.allIn(r1, r2) == True{} : Bool}
  {Core.allIn(C.extendAll(set, lp, r1), C.extendAll(set, lp, r2)) == True{} : Bool}

def ext_all_roots(set, lp, r1, r2, h):
  match set:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      all_in_app_both(C.extendOne(y, lp, r1), C.extendAll(rest, lp, r1), C.extendOne(y, lp, r2), C.extendAll(rest, lp, r2),
        ext_one_roots(y, lp, r1, r2, h), ext_all_roots(rest, lp, r1, r2, h))

# The roots grow with the set.
law roots_mono:
  for fuel: Nat
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +xp: Nat
  for +lp: Nat
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.rootsAfter(fuel, s1, xp, lp), C.rootsAfter(fuel, s2, xp, lp)) == True{} : Bool}

def roots_mono(fuel, s1, s2, xp, lp, h):
  match fuel:
    case 0n:
      base_mono(s1, s2, xp, h)
    case 1n+(+f):
      +r1 = C.rootsAfter(f, s1, xp, lp)
      +r2 = C.rootsAfter(f, s2, xp, lp)
      all_in_app_both(C.baseRoots(s1, xp), C.extendAll(s1, lp, r1), C.baseRoots(s2, xp), C.extendAll(s2, lp, r2),
        base_mono(s1, s2, xp, h),
        all_in_trans(C.extendAll(s1, lp, r1), C.extendAll(s2, lp, r1), C.extendAll(s2, lp, r2),
          ext_set_mono(s1, s2, lp, r1, h), ext_all_roots(s2, lp, r1, r2, roots_mono(f, s1, s2, xp, lp, h))))

law fire_mono:
  for how: C.How
  for +q: Nat
  for +ed: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.fire(how, q, ed, i, k, j, s1), C.fire(how, q, ed, i, k, j, s2)) == True{} : Bool}

def fire_mono(how, q, ed, i, k, j, s1, s2, h):
  match how:
    case C.Same{}:
      PL.all_in_refl([Core.Bsr{q, ed, i, k, j}])
    case C.AtStart{}:
      PL.all_in_refl([Core.Bsr{q, ed, i, i, i}])
    case C.Through{}:
      PL.all_in_refl([Core.Bsr{q, ed, i, i, j}])
    case C.Joined{+p0, +d0}:
      joins_mono(s1, s2, p0, d0, i, q, ed, k, j, h)
    case C.Rooted{+xp, +lp}:
      rooted_mono(C.rootsAfter(i, s1, xp, lp), C.rootsAfter(i, s2, xp, lp), i, q, ed, k, j, roots_mono(i, s1, s2, xp, lp, h))
    case C.RootedHead{+xp, +lp}:
      head_mono(C.rootsAfter(i, s1, xp, lp), C.rootsAfter(i, s2, xp, lp), i, q, ed, roots_mono(i, s1, s2, xp, lp, h))

law fire_if_mono:
  for applies: Bool
  for how: C.How
  for +q: Nat
  for +ed: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.fireIf(applies, how, q, ed, i, k, j, s1), C.fireIf(applies, how, q, ed, i, k, j, s2)) == True{} : Bool}

def fire_if_mono(applies, how, q, ed, i, k, j, s1, s2, h):
  match applies:
    case True{}:
      fire_mono(how, q, ed, i, k, j, s1, s2, h)
    case False{}:
      {==}

law by_rules_mono:
  for rules: +List<C.Rule>
  for +p: Nat
  for +d: Nat
  for +i: Nat
  for +k: Nat
  for +j: Nat
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.byRules(rules, p, d, i, k, j, s1), C.byRules(rules, p, d, i, k, j, s2)) == True{} : Bool}

def by_rules_mono(rules, p, d, i, k, j, s1, s2, h):
  match rules:
    case Nil{}:
      {==}
    case Con{C.Rule{+rp, +rd, +q, +ed, +how}, +rest}:
      +app = {Bool.and(Nat.is_eq(rp, p), Nat.is_eq(rd, d)) : Bool}
      G.all_in_app(C.fireIf(app, how, q, ed, i, k, j, s1), C.byRules(rest, p, d, i, k, j, s1),
        List.append(&2, Core.Bsr, C.fireIf(app, how, q, ed, i, k, j, s2), C.byRules(rest, p, d, i, k, j, s2)),
        all_in_weaken_left(C.fireIf(app, how, q, ed, i, k, j, s1), C.fireIf(app, how, q, ed, i, k, j, s2), C.byRules(rest, p, d, i, k, j, s2),
          fire_if_mono(app, how, q, ed, i, k, j, s1, s2, h)),
        all_in_weaken_right(C.byRules(rest, p, d, i, k, j, s1), C.fireIf(app, how, q, ed, i, k, j, s2), C.byRules(rest, p, d, i, k, j, s2),
          by_rules_mono(rest, p, d, i, k, j, s1, s2, h)))

law by_age_mono:
  for old: Bool
  for +x: Core.Bsr
  for +rules: +List<C.Rule>
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.stepByAge(old, x, rules, s1), C.stepByAge(old, x, rules, s2)) == True{} : Bool}

def by_age_mono(old, x, rules, s1, s2, h):
  match old x:
    case True{} _:
      PL.all_in_refl([x])
    case False{} Core.Bsr{+p, +d, +i, +k, +j}:
      by_rules_mono(rules, p, d, i, k, j, s1, s2, h)

law lift_step_mono:
  for +m: C.StepMap
  for +x: Core.Bsr
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.liftStep(m, x, s1), C.liftStep(m, x, s2)) == True{} : Bool}

def lift_step_mono(m, x, s1, s2, h):
  match m x:
    case C.StepMap{+size, +rules} Core.Bsr{+p, +d, +i, +k, +j}:
      by_age_mono(C.below(p, size), Core.Bsr{p, d, i, k, j}, rules, s1, s2, h)

# One step's lift is among the lift of any list that has the step.
def lift_pick(+m: C.StepMap, +x: Core.Bsr, +z: Core.Bsr, +rest: +List<Core.Bsr>, +set: +List<Core.Bsr>,
  c: Either<{Core.bsrEq(x, z) == True{} : Bool}, {Core.member(x, rest) == True{} : Bool}>,
  later: {Core.member(x, rest) == True{} : Bool} -> {Core.allIn(C.liftStep(m, x, set), C.liftFrom(rest, m, set)) == True{} : Bool})
  -> {Core.allIn(C.liftStep(m, x, set), List.append(&2, Core.Bsr, C.liftStep(m, z, set), C.liftFrom(rest, m, set))) == True{} : Bool}:
  match c:
    case Inl{e}:
      %Equal.sym(Core.Bsr, x, z, G.bsr_eq_sound(x, z, e)) : {Core.allIn(C.liftStep(m, _, set), List.append(&2, Core.Bsr, C.liftStep(m, z, set), C.liftFrom(rest, m, set))) == True{} : Bool}
      all_in_weaken_left(C.liftStep(m, z, set), C.liftStep(m, z, set), C.liftFrom(rest, m, set), PL.all_in_refl(C.liftStep(m, z, set)))
    case Inr{mr}:
      all_in_weaken_right(C.liftStep(m, x, set), C.liftStep(m, z, set), C.liftFrom(rest, m, set), later(mr))

law lift_member:
  for xs: +List<Core.Bsr>
  for +m: C.StepMap
  for +x: Core.Bsr
  for +set: +List<Core.Bsr>
  for mx: {Core.member(x, xs) == True{} : Bool}
  {Core.allIn(C.liftStep(m, x, set), C.liftFrom(xs, m, set)) == True{} : Bool}

def lift_member(xs, m, x, set, mx):
  match xs:
    case Nil{}:
      Empty.absurd({Core.allIn(C.liftStep(m, x, set), []) == True{} : Bool}, Lemma.false_is_not_true(mx))
    case Con{+z, +rest}:
      lift_pick(m, x, z, rest, set, Lemma.or_true_cases(Core.bsrEq(x, z), Core.member(x, rest), mx),
        later => lift_member(rest, m, x, set, later))

law lift_from_mono:
  for xs: +List<Core.Bsr>
  for +ys: +List<Core.Bsr>
  for +m: C.StepMap
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +hx: {Core.allIn(xs, ys) == True{} : Bool}
  for +hs: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.liftFrom(xs, m, s1), C.liftFrom(ys, m, s2)) == True{} : Bool}

def lift_from_mono(xs, ys, m, s1, s2, hx, hs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      G.all_in_app(C.liftStep(m, x, s1), C.liftFrom(rest, m, s1), C.liftFrom(ys, m, s2),
        all_in_trans(C.liftStep(m, x, s1), C.liftStep(m, x, s2), C.liftFrom(ys, m, s2),
          lift_step_mono(m, x, s1, s2, hs),
          lift_member(ys, m, x, s2, Lemma.and_true_left(Core.member(x, ys), Core.allIn(rest, ys), hx))),
        lift_from_mono(rest, ys, m, s1, s2, Lemma.and_true_right_side(Core.member(x, ys), Core.allIn(rest, ys), hx), hs))

# THE MAP IS MONOTONE: more steps of F, more steps of G.
law lift_mono:
  for +m: C.StepMap
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.lift(m, s1), C.lift(m, s2)) == True{} : Bool}

def lift_mono(m, s1, s2, h):
  lift_from_mono(s1, s2, m, s1, s2, h, h)

law chain_mono:
  for chain: +List<C.StepMap>
  for +s1: +List<Core.Bsr>
  for +s2: +List<Core.Bsr>
  for +h: {Core.allIn(s1, s2) == True{} : Bool}
  {Core.allIn(C.liftChain(chain, s1), C.liftChain(chain, s2)) == True{} : Bool}

def chain_mono(chain, s1, s2, h):
  match chain:
    case Nil{}:
      h
    case Con{+m, +rest}:
      lift_mono(m, C.liftChain(rest, s1), C.liftChain(rest, s2), chain_mono(rest, s1, s2, h))

# A chain of two chains carries back as the first after the second.
law chain_append:
  for c1: +List<C.StepMap>
  for +c2: +List<C.StepMap>
  for +s: +List<Core.Bsr>
  {C.liftChain(List.append(&2, C.StepMap, c1, c2), s) == C.liftChain(c1, C.liftChain(c2, s)) : +List<Core.Bsr>}

def chain_append(c1, c2, s):
  match c1:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      Equal.cong(+List<Core.Bsr>, +List<Core.Bsr>, v => C.lift(m, v), C.liftChain(List.append(&2, C.StepMap, rest, c2), s), C.liftChain(rest, C.liftChain(c2, s)), chain_append(rest, c2, s))

# ======== COVERS COMPOSE ========

def chained_steps(+c1: +List<C.StepMap>, +c2: +List<C.StepMap>, +tree: Core.Tree, +t1: Core.Tree, +t2: Core.Tree,
  +h1: {Core.allIn(Core.steps([tree], 0n), C.liftChain(c1, Core.steps([t1], 0n))) == True{} : Bool},
  +h2: {Core.allIn(Core.steps([t1], 0n), C.liftChain(c2, Core.steps([t2], 0n))) == True{} : Bool})
  -> {Core.allIn(Core.steps([tree], 0n), C.liftChain(List.append(&2, C.StepMap, c1, c2), Core.steps([t2], 0n))) == True{} : Bool}:
  %Equal.sym(+List<Core.Bsr>, C.liftChain(List.append(&2, C.StepMap, c1, c2), Core.steps([t2], 0n)), C.liftChain(c1, C.liftChain(c2, Core.steps([t2], 0n))), chain_append(c1, c2, Core.steps([t2], 0n))) : {Core.allIn(Core.steps([tree], 0n), _) == True{} : Bool}
  all_in_trans(Core.steps([tree], 0n), C.liftChain(c1, Core.steps([t1], 0n)), C.liftChain(c1, C.liftChain(c2, Core.steps([t2], 0n))), h1,
    chain_mono(c1, Core.steps([t1], 0n), C.liftChain(c2, Core.steps([t2], 0n)), h2))

def chain_second(+f2: +List<Core.Production>, +s2: Nat, +c1: +List<C.StepMap>, +c2: +List<C.StepMap>, +input: +List<Nat>, +tree: Core.Tree, +t1: Core.Tree,
  +h1: {Core.allIn(Core.steps([tree], 0n), C.liftChain(c1, Core.steps([t1], 0n))) == True{} : Bool},
  r2: &t2: Core.Tree -> Core.ParseTree(f2, s2, input, t2) & {Core.allIn(Core.steps([t1], 0n), C.liftChain(c2, Core.steps([t2], 0n))) == True{} : Bool})
  -> &t2: Core.Tree -> Core.ParseTree(f2, s2, input, t2) & {Core.allIn(Core.steps([tree], 0n), C.liftChain(List.append(&2, C.StepMap, c1, c2), Core.steps([t2], 0n))) == True{} : Bool}:
  match r2:
    case (+t2, (pt2, +h2)):
      (t2, (pt2, chained_steps(c1, c2, tree, t1, t2, h1, h2)))

def chain_first(+f1: +List<Core.Production>, +s1: Nat, +f2: +List<Core.Production>, +s2: Nat, +c1: +List<C.StepMap>, +c2: +List<C.StepMap>, +input: +List<Nat>, +tree: Core.Tree,
  r1: &t1: Core.Tree -> Core.ParseTree(f1, s1, input, t1) & {Core.allIn(Core.steps([tree], 0n), C.liftChain(c1, Core.steps([t1], 0n))) == True{} : Bool},
  cov2: C.Covers(f1, s1, f2, s2, c2))
  -> &t2: Core.Tree -> Core.ParseTree(f2, s2, input, t2) & {Core.allIn(Core.steps([tree], 0n), C.liftChain(List.append(&2, C.StepMap, c1, c2), Core.steps([t2], 0n))) == True{} : Bool}:
  match r1:
    case (+t1, (pt1, +h1)):
      chain_second(f2, s2, c1, c2, input, tree, t1, h1, cov2(input, t1, pt1))

def chain_tree(+g: +List<Core.Production>, +start: Nat, +f1: +List<Core.Production>, +s1: Nat, +f2: +List<Core.Production>, +s2: Nat, +c1: +List<C.StepMap>, +c2: +List<C.StepMap>,
  +input: +List<Nat>, +tree: Core.Tree, pt: Core.ParseTree(g, start, input, tree), cov1: C.Covers(g, start, f1, s1, c1), cov2: C.Covers(f1, s1, f2, s2, c2))
  -> &t2: Core.Tree -> Core.ParseTree(f2, s2, input, t2) & {Core.allIn(Core.steps([tree], 0n), C.liftChain(List.append(&2, C.StepMap, c1, c2), Core.steps([t2], 0n))) == True{} : Bool}:
  chain_first(f1, s1, f2, s2, c1, c2, input, tree, cov1(input, tree, pt), cov2)

# COVERS COMPOSE: a cover of a cover is a cover, through both chains.
law covers_chain:
  for +g: +List<Core.Production>
  for +start: Nat
  for +f1: +List<Core.Production>
  for +s1: Nat
  for +f2: +List<Core.Production>
  for +s2: Nat
  for +c1: +List<C.StepMap>
  for +c2: +List<C.StepMap>
  for cov1: C.Covers(g, start, f1, s1, c1)
  for cov2: C.Covers(f1, s1, f2, s2, c2)
  C.Covers(g, start, f2, s2, List.append(&2, C.StepMap, c1, c2))

def covers_chain(g, start, f1, s1, f2, s2, c1, c2, cov1, cov2):
  input => tree => pt => chain_tree(g, start, f1, s1, f2, s2, c1, c2, input, tree, pt, cov1, cov2)

# ======== A COVER CARRIES EVERY PARSE STEP BACK ========

def every_step(+g: +List<Core.Production>, +start: Nat, +f: +List<Core.Production>, +startF: Nat, +chain: +List<C.StepMap>, +input: +List<Nat>, +set: +List<Core.Bsr>,
  +tree: Core.Tree, +x: Core.Bsr, +mx: {Core.member(x, Core.steps([tree], 0n)) == True{} : Bool},
  r: &other: Core.Tree -> Core.ParseTree(f, startF, input, other) & {Core.allIn(Core.steps([tree], 0n), C.liftChain(chain, Core.steps([other], 0n))) == True{} : Bool},
  every: C.EveryTreeIn(f, startF, input, set)) -> {Core.member(x, C.liftChain(chain, set)) == True{} : Bool}:
  match r:
    case (+other, (pt2, +h)):
      +inF = every(other, pt2)
      G.all_in_member(Core.steps([tree], 0n), C.liftChain(chain, set), x,
        all_in_trans(Core.steps([tree], 0n), C.liftChain(chain, Core.steps([other], 0n)), C.liftChain(chain, set), h,
          chain_mono(chain, Core.steps([other], 0n), set, inF)), mx)

def every_tree(+g: +List<Core.Production>, +start: Nat, +f: +List<Core.Production>, +startF: Nat, +chain: +List<C.StepMap>, +input: +List<Nat>, +set: +List<Core.Bsr>,
  +tree: Core.Tree, +x: Core.Bsr, pt: Core.ParseTree(g, start, input, tree), +mx: {Core.member(x, Core.steps([tree], 0n)) == True{} : Bool},
  cover: C.Covers(g, start, f, startF, chain), every: C.EveryTreeIn(f, startF, input, set)) -> {Core.member(x, C.liftChain(chain, set)) == True{} : Bool}:
  every_step(g, start, f, startF, chain, input, set, tree, x, mx, cover(input, tree, pt), every)

# A COVER CARRIES EVERY PARSE STEP BACK. When a set has every step of every parse tree of F,
# the set carried back through a cover has every step of every parse tree of G.
law cover_every_parse_step:
  for +g: +List<Core.Production>
  for +start: Nat
  for +f: +List<Core.Production>
  for +startF: Nat
  for +chain: +List<C.StepMap>
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for cover: C.Covers(g, start, f, startF, chain)
  for every: C.EveryTreeIn(f, startF, input, set)
  Core.EveryParseStep(g, start, input, C.liftChain(chain, set))

def cover_every_parse_step(g, start, f, startF, chain, input, set, cover, every):
  tree => x => pt => mx => every_tree(g, start, f, startF, chain, input, set, tree, x, pt, mx, cover, every)

# ======== FROM A CHECKED OR LAZY SET ========

def checked_list(xs: +List<Core.Bsr>, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>, +set: +List<Core.Bsr>,
  +got: {View.checkedSteps(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>},
  +tree: Core.Tree,
  +rr: {Core.reads([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +rl: {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat},
  +sub: {Core.allIn(xs, Core.steps([tree], 0n)) == True{} : Bool}) -> {Core.allIn(xs, set) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(Core.member(x, set), Core.allIn(rest, set),
        PV.steps_every_parse_step(fuel, grammar, start, input, steps, set, got)(tree, x, (rr, rl), Lemma.and_true_left(Core.member(x, Core.steps([tree], 0n)), Core.allIn(rest, Core.steps([tree], 0n)), sub)),
        checked_list(rest, fuel, grammar, start, input, steps, set, got, tree, rr, rl, Lemma.and_true_right_side(Core.member(x, Core.steps([tree], 0n)), Core.allIn(rest, Core.steps([tree], 0n)), sub)))

def checked_tree(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +steps: +List<Core.Bsr>, +set: +List<Core.Bsr>,
  +got: {View.checkedSteps(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>},
  +tree: Core.Tree, pt: Core.ParseTree(grammar, start, input, tree)) -> {Core.allIn(Core.steps([tree], 0n), set) == True{} : Bool}:
  match pt:
    case (+rr, +rl):
      checked_list(Core.steps([tree], 0n), fuel, grammar, start, input, steps, set, got, tree, rr, rl, PL.all_in_refl(Core.steps([tree], 0n)))

# Steps that pass the step check have every step of every parse tree, tree by tree.
law checked_every_tree_in:
  for fuel: Nat
  for +grammar: +List<Core.Production>
  for +start: Nat
  for +input: +List<Nat>
  for +steps: +List<Core.Bsr>
  for +set: +List<Core.Bsr>
  for +got: {View.checkedSteps(fuel, grammar, start, input, steps) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  C.EveryTreeIn(grammar, start, input, set)

def checked_every_tree_in(fuel, grammar, start, input, steps, set, got):
  +f = fuel
  tree => pt => checked_tree(f, grammar, start, input, steps, set, got, tree, pt)

def lazy_list(xs: +List<Core.Bsr>, +fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +set: +List<Core.Bsr>,
  +got: {Lz.lazySteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>},
  +tree: Core.Tree,
  +rr: {Core.reads([tree], grammar, [Core.Nonterminal{start, Core.Anything{}}], input, 0n) == True{} : Bool},
  +rl: {List.length(&2, Nat, Core.leaves([tree])) == List.length(&2, Nat, input) : Nat},
  +sub: {Core.allIn(xs, Core.steps([tree], 0n)) == True{} : Bool}) -> {Core.allIn(xs, set) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Lemma.and_true_intro(Core.member(x, set), Core.allIn(rest, set),
        PLz.lazy_every_parse_step(fuel, grammar, start, input, set, got)(tree, x, (rr, rl), Lemma.and_true_left(Core.member(x, Core.steps([tree], 0n)), Core.allIn(rest, Core.steps([tree], 0n)), sub)),
        lazy_list(rest, fuel, grammar, start, input, set, got, tree, rr, rl, Lemma.and_true_right_side(Core.member(x, Core.steps([tree], 0n)), Core.allIn(rest, Core.steps([tree], 0n)), sub)))

def lazy_tree(+fuel: Nat, +grammar: +List<Core.Production>, +start: Nat, +input: +List<Nat>, +set: +List<Core.Bsr>,
  +got: {Lz.lazySteps(fuel, grammar, start, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>},
  +tree: Core.Tree, pt: Core.ParseTree(grammar, start, input, tree)) -> {Core.allIn(Core.steps([tree], 0n), set) == True{} : Bool}:
  match pt:
    case (+rr, +rl):
      lazy_list(Core.steps([tree], 0n), fuel, grammar, start, input, set, got, tree, rr, rl, PL.all_in_refl(Core.steps([tree], 0n)))

# THE LAZY PARSER ON A COVER MISSES NOTHING OF THE GRAMMAR AS WRITTEN. Run on F, its steps
# carried back through a cover have every step of every parse tree of G.
law lazy_cover_every_parse_step:
  for fuel: Nat
  for +g: +List<Core.Production>
  for +start: Nat
  for +f: +List<Core.Production>
  for +startF: Nat
  for +chain: +List<C.StepMap>
  for +input: +List<Nat>
  for +set: +List<Core.Bsr>
  for cover: C.Covers(g, start, f, startF, chain)
  for +got: {Lz.lazySteps(fuel, f, startF, input) == Some{set} : Maybe<&2, +List<Core.Bsr>>}
  Core.EveryParseStep(g, start, input, C.liftChain(chain, set))

def lazy_cover_every_parse_step(fuel, g, start, f, startF, chain, input, set, cover, got):
  +fu = fuel
  cover_every_parse_step(g, start, f, startF, chain, input, set, cover, tree => pt => lazy_tree(fu, f, startF, input, set, got, tree, pt))
