/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Polynomials in the numbers of a launch

The integers a kernel forms are bounded **once per kernel** by polynomials in the numbers of a launch; a launch
evaluates a polynomial and tests an inequality. This file is the polynomials, and nothing of the kernel language:

* `Bound.Atom`: a number of a launch (the number of groups and the extents of the launch grid, the number of
  indices along its first axis, the sizes and the axis extents of the buffers, the sizes of the outputs, the
  magnitudes of the `int` parameters, the proved magnitudes of the elements of the integer buffers; the product
  of two such numbers and their quotient rounded up, `Atom.mul` and `Atom.cdiv`). The shape of a work-group and
  the sizes of the shared arrays are literals of a kernel, so they are constants of a polynomial and not atoms.
  Two atoms are **symbolic** (`Atom.isSym`) and are not numbers of a launch: the value of a local of the work
  item that is running (`Atom.loc`) and the index of the running group along an axis (`Atom.gix`). The analysis
  of `Machine/InBounds.lean` uses them in the bounds of an integer, never in a condition of a launch; the
  polynomial of `Kernel.bound` has none;
* `Bound.Mono`: a monomial, the sorted list of its atoms;
* `Bound.Poly`: a polynomial with natural coefficients, with `const`, `atom`, `add`, `mul`, the coefficient-wise
  maximum `cmax` (an upper bound of both, since atoms are natural numbers) and the coefficient-wise test `le`;
  `Poly.small`: a polynomial of bounded size (`maxTerms` terms, degree `maxDegree`, coefficients below
  `maxCoeff`), the only polynomials the analyses multiply, so that they always end;
* `Bound.Poly.eval ν p`: the value for the numbers `ν : Atom → Nat` of a launch;
* `InBounds.SPoly`: a polynomial with integer coefficients, the difference of two `Bound.Poly` (the bounds of the
  analysis of `Machine/InBounds.lean`), with `add`, `sub`, `mul`, `eval`, the evident tests `nonneg` and `le`, and
  `quotBound`, a bound of a quotient by a polynomial.

The theorems are in `Machine/PolyLemmas.lean`, in the namespace `Bound.Lemmas.Poly`: the value of a sum, a
product, a maximum, and that `le` implies the order of the values; those of `InBounds.SPoly` are in
`Machine/Internal/SPoly.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Bound

/-- A number of a launch. -/
inductive Atom where
  /-- The number of groups of the launch: the product of the extents of the launch grid. -/
  | groups
  /-- The extent of the axis `k` of the launch grid (`1` for an axis it does not have). -/
  | gdim (k : Nat)
  /-- The number of indices along the first of `r` axes that the groups of the launch have (`Expr.gaxis r 0`):
  the extent of the first axis of the launch grid when the grid has at most `r` axes, and in general one more than
  the greatest position of a group divided by the product of the extents of the axes `1, …, r - 1`. -/
  | gaxis0 (r : Nat)
  /-- The number of elements of the input buffer `b`. -/
  | size (b : Nat)
  /-- The extent of the axis `k` of the input buffer `b`. -/
  | dim (b k : Nat)
  /-- The number of elements of the output `j`. -/
  | osize (j : Nat)
  /-- The magnitude of the `int` parameter `j` of the kernel. -/
  | param (j : Nat)
  /-- A proved bound of the magnitude of every element of the input buffer of integers `b`. -/
  | erange (b : Nat)
  /-- **Symbolic**, not a number of a launch: the value of the `int` local at the level `l` (its position counted
  from the outermost local) in the work item that is running, when that value is not negative. -/
  | loc (l : Nat)
  /-- **Symbolic**, not a number of a launch: the index of the group that is running along the axis `k` of `r`
  axes (the value of `Expr.gaxis r k`). -/
  | gix (r k : Nat)
  /-- The product of two numbers of a launch. -/
  | mul (a b : Atom)
  /-- The quotient of two numbers of a launch, rounded up: `(a - 1) / c + 1` (natural subtraction and division;
  `1` when `c` is zero). A non-negative integer below `a` divided by `c` is below it. -/
  | cdiv (a c : Atom)
  deriving DecidableEq, Ord, Repr

/-- Whether the atom is symbolic: the value of a local or the index of the running group, which change from one
work item to the next. A condition of a launch has no such atom. -/
def Atom.isSym : Atom → Bool
  | .loc _ | .gix _ _ => true
  | _ => false

/-- Whether the atom is the value of a local. -/
def Atom.isLoc : Atom → Bool
  | .loc _ => true
  | _ => false

/-- A monomial: its atoms, sorted, with repetition. -/
abbrev Mono := List Atom

/-- A polynomial with natural coefficients: a list of monomials with coefficients, kept sorted by monomial by the
operations below. Its value (`Poly.eval`) is the sum of the terms whatever the order, so no fact about the value
needs the list to be sorted: sorting only makes equal monomials meet, which makes `cmax` and `le` precise. -/
structure Poly where
  terms : List (Mono × Nat) := []
  deriving Repr, DecidableEq

namespace Poly

/-- Two sorted lists of terms merged; the coefficients of a monomial of both are combined by `f`. -/
def merge (f : Nat → Nat → Nat) : List (Mono × Nat) → List (Mono × Nat) → List (Mono × Nat)
  | [], q => q
  | p, [] => p
  | (m, c) :: p, (m', c') :: q =>
    if m = m' then (m, f c c') :: merge f p q
    else if compare m m' = .lt then (m, c) :: merge f p ((m', c') :: q)
    else (m', c') :: merge f ((m, c) :: p) q

/-- The constant polynomial. -/
def const (c : Nat) : Poly := ⟨if c = 0 then [] else [([], c)]⟩

/-- The polynomial of one atom. -/
def atom (a : Atom) : Poly := ⟨[([a], 1)]⟩

/-- The sum. -/
def add (p q : Poly) : Poly := ⟨merge (· + ·) p.terms q.terms⟩

/-- The coefficient-wise maximum: an upper bound of both for natural values of the atoms. -/
def cmax (p q : Poly) : Poly := ⟨merge max p.terms q.terms⟩

/-- The product of two monomials. -/
def mulMono (m m' : Mono) : Mono := (m ++ m').mergeSort (fun a b => compare a b != .gt)

/-- The polynomial times one term, its terms put in order again. -/
def scale (m : Mono) (c : Nat) (q : List (Mono × Nat)) : List (Mono × Nat) :=
  q.foldl (fun r t => merge (· + ·) r [(mulMono m t.1, c * t.2)]) []

/-- The product. -/
def mul (p q : Poly) : Poly :=
  ⟨p.terms.foldl (fun r t => merge (· + ·) r (scale t.1 t.2 q.terms)) []⟩

/-- Whether `p` is at most `q` coefficient by coefficient, for sorted lists (then also in value, sorted or not:
`Bound.Lemmas.Poly.eval_le_of_le`). -/
def leTerms : List (Mono × Nat) → List (Mono × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (m, c) :: p, (m', c') :: q =>
    if m = m' then decide (c ≤ c') && leTerms p q
    else if compare m' m = .lt then leTerms ((m, c) :: p) q
    else false

/-- Whether `p` is at most `q` coefficient by coefficient. -/
def le (p q : Poly) : Bool := leTerms p.terms q.terms

/-- The greatest number of terms of a polynomial that the analyses compute with (`Poly.small`). -/
def maxTerms : Nat := 64

/-- The greatest degree of a monomial that the analyses compute with (`Poly.small`). -/
def maxDegree : Nat := 16

/-- The bound of the coefficients that the analyses compute with (`Poly.small`): `2 ^ 64`, above every number
that machine integers hold. -/
def maxCoeff : Nat := 2 ^ 64

/-- **A polynomial of bounded size**: at most `maxTerms` terms, monomials of degree at most `maxDegree`,
coefficients below `maxCoeff`. The analyses form a sum or a product only of such polynomials and keep its result
only when it is such a polynomial again, and otherwise know nothing of the integer (which is always sound). A
product doubles the degree and squares the number of terms, so without this a loop that multiplies a variable by
something that depends on it would make the search for an invariant compute with polynomials whose size grows as
a tower, and a straight sequence of squarings with polynomials of exponential size: the analysis would not end. -/
def small (p : Poly) : Bool :=
  decide (p.terms.length ≤ maxTerms) && p.terms.all fun t => decide (t.1.length ≤ maxDegree) && decide (t.2 < maxCoeff)

/-- The value of a monomial for the numbers `ν` of a launch. -/
def mval (ν : Atom → Nat) (m : Mono) : Nat := (m.map ν).prod

/-- The value of a list of terms. -/
def evalTerms (ν : Atom → Nat) (t : List (Mono × Nat)) : Nat := (t.map fun x => x.2 * mval ν x.1).sum

/-- The value for the numbers `ν` of a launch. -/
def eval (ν : Atom → Nat) (p : Poly) : Nat := evalTerms ν p.terms

end Poly

end Bound

namespace InBounds

open NumLean.KernelLang.Bound (Atom Mono Poly)

/-! ### Signed polynomials -/

/-- The terms of two sorted lists with the common part of every monomial removed from both. -/
def cancelTerms : List (Mono × Nat) → List (Mono × Nat) → List (Mono × Nat) × List (Mono × Nat)
  | [], q => ([], q)
  | p, [] => (p, [])
  | (m, c) :: p, (m', c') :: q =>
    if m = m' then
      let r := cancelTerms p q
      (if c' < c then (m, c - c') :: r.1 else r.1, if c < c' then (m, c' - c) :: r.2 else r.2)
    else if compare m m' = .lt then
      let r := cancelTerms p ((m', c') :: q)
      ((m, c) :: r.1, r.2)
    else
      let r := cancelTerms ((m, c) :: p) q
      (r.1, (m', c') :: r.2)

/-- A polynomial with integer coefficients in the numbers of a launch: `pos - neg`, kept with no monomial in
both. -/
structure SPoly where
  pos : Poly := ⟨[]⟩
  neg : Poly := ⟨[]⟩
  deriving Repr, DecidableEq

namespace SPoly

/-- The same polynomial with no monomial in both parts. -/
def norm (p : SPoly) : SPoly :=
  let r := cancelTerms p.pos.terms p.neg.terms
  ⟨⟨r.1⟩, ⟨r.2⟩⟩

/-- The constant polynomial. -/
def const (c : Int) : SPoly := if 0 ≤ c then ⟨.const c.toNat, ⟨[]⟩⟩ else ⟨⟨[]⟩, .const (-c).toNat⟩

/-- The polynomial of one atom. -/
def atom (a : Atom) : SPoly := ⟨.atom a, ⟨[]⟩⟩

/-- The sum. -/
def add (p q : SPoly) : SPoly := norm ⟨p.pos.add q.pos, p.neg.add q.neg⟩

/-- The negation. -/
def neg' (p : SPoly) : SPoly := ⟨p.neg, p.pos⟩

/-- The difference. -/
def sub (p q : SPoly) : SPoly := p.add q.neg'

/-- The product. -/
def mul (p q : SPoly) : SPoly :=
  norm ⟨(p.pos.mul q.pos).add (p.neg.mul q.neg), (p.pos.mul q.neg).add (p.neg.mul q.pos)⟩

/-- The value for the numbers `ν` of a launch. -/
def eval (ν : Atom → Nat) (p : SPoly) : Int := (p.pos.eval ν : Int) - (p.neg.eval ν : Int)

/-- Evidently non-negative: no term is subtracted (the numbers of a launch are natural). -/
def nonneg (p : SPoly) : Bool := p.neg.terms.isEmpty

/-- The same lists of terms. -/
def beq (p q : SPoly) : Bool := p.pos.terms == q.pos.terms && p.neg.terms == q.neg.terms

/-- `p ≤ q` evidently: `q - p` has no subtracted term, tested as `p.pos + q.neg ≤ q.pos + p.neg` term by term, without the
difference (the analysis compares polynomials far more often than it computes with them). -/
def le (p q : SPoly) : Bool := (p.pos.add q.neg).le (q.pos.add p.neg)

/-- Both parts are of bounded size (`Bound.Poly.small`). -/
def small (p : SPoly) : Bool := p.pos.small && p.neg.small

/-- The integer the polynomial is, when it has no atom. -/
def lit? (p : SPoly) : Option Int :=
  match p.pos.terms, p.neg.terms with
  | [], [] => some 0
  | [([], c)], [] => some c
  | [], [([], c)] => some (-(c : Int))
  | _, _ => none

/-- An upper bound of the quotient by the literal `c` of a non-negative integer that is at most `p`: a literal
bound is divided (toward zero), another bound is kept. -/
def divLit (c : Int) (p : SPoly) : SPoly :=
  match p.lit? with
  | some m => if 0 < c then const (m.tdiv c) else p
  | none => p

/-- Whether every atom of the polynomial satisfies `f`. -/
def allAtoms (f : Atom → Bool) (p : SPoly) : Bool :=
  p.pos.terms.all (fun t => t.1.all f) && p.neg.terms.all (fun t => t.1.all f)

/-- **A polynomial in the numbers of a launch**: it has no symbolic atom (the value of a local, the index of the
running group). Only such a polynomial is a condition of a launch. -/
def launch (p : SPoly) : Bool := p.allAtoms fun a => !a.isSym

/-- The atoms `a :: m` when the polynomial is their product, with the coefficient one, and none is symbolic. -/
def mono? (p : SPoly) : Option (Atom × Mono) :=
  match p.pos.terms, p.neg.terms with
  | [(a :: m, 1)], [] => if (a :: m).all (fun a => !a.isSym) then some (a, m) else none
  | _, _ => none

/-- The product of the atoms `a :: m` as one atom. -/
def prodAtom : Atom → Mono → Atom
  | a, [] => a
  | a, b :: m => .mul a (prodAtom b m)

/-- **An upper bound of the quotient by `d` of a non-negative integer that is at most `h`**, when `h + 1` and
`d` are products of numbers of the launch: the quotient of these two numbers rounded up (`Atom.cdiv`), less one.
An index below `rows * cols` divided by `cols` is below `rows`. -/
def quotBound (h d : SPoly) : Option SPoly :=
  match (h.add (const 1)).mono?, d.mono? with
  | some (a, m), some (c, m') => some ((atom (.cdiv (prodAtom a m) (prodAtom c m'))).sub (const 1))
  | _, _ => none

end SPoly

end InBounds

end NumLean.KernelLang
