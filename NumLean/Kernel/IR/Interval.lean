/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval

/-!
# Intervals of integers

The arithmetic of `Range.Itv` (the type is in `IR/Ty.lean`): the interval of a sum, a product, a quotient and
a remainder rounding toward zero, a minimum, a maximum, the greatest magnitude (`Range.Itv.mag`), and `Range.ibin` for the binary integer
operations of the IR. The range rule of an integer primitive (`Prim.range`) is written with them.

`Range.Itv.Mem x i`: `x` lies in the interval `i`. That the intervals contain the values is in
`IR/IntervalLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Range

namespace Itv

/-- The interval of the one integer `n`. -/
def point (n : Int) : Itv := ⟨n, n⟩

/-- The smallest interval that contains both `a` and `b`. -/
def join (a b : Itv) : Itv := ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- The interval of `-x` for `x` in `a`. -/
def neg (a : Itv) : Itv := ⟨-a.hi, -a.lo⟩

/-- The interval of `x + y` for `x` in `a` and `y` in `b`. -/
def add (a b : Itv) : Itv := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- The interval of `x - y` for `x` in `a` and `y` in `b`. -/
def sub (a b : Itv) : Itv := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- The interval of `x * y` for `x` in `a` and `y` in `b`: between the least and the greatest product of the ends. -/
def mul (a b : Itv) : Itv :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

/-- The quotient and the remainder (rounding toward zero) are no larger in magnitude than the dividend; this also
covers a zero divisor (`a / 0 = 0`, `a % 0 = a`). -/
def divMod (a : Itv) : Itv :=
  ⟨-(max a.lo.natAbs a.hi.natAbs : Nat), (max a.lo.natAbs a.hi.natAbs : Nat)⟩

/-- The quotient (rounded toward zero): for a dividend that is not negative and a positive divisor it lies between
the quotients of the ends; otherwise its magnitude is at most the dividend's. -/
def div (a b : Itv) : Itv :=
  if 0 ≤ a.lo ∧ 0 < b.lo then ⟨a.lo / b.hi, a.hi / b.lo⟩ else a.divMod

/-- The remainder: for a dividend that is not negative and a positive divisor it is the remainder itself when
both are known, and otherwise not negative, below the divisor and at most the dividend; in the other cases its
magnitude is at most the dividend's. -/
def mod (a b : Itv) : Itv :=
  if 0 ≤ a.lo ∧ 0 < b.lo then
    if a.lo = a.hi ∧ b.lo = b.hi then .point (a.lo % b.lo) else ⟨0, min a.hi (b.hi - 1)⟩
  else a.divMod

/-- The interval of `min x y` for `x` in `a` and `y` in `b`. -/
def imin (a b : Itv) : Itv := ⟨min a.lo b.lo, min a.hi b.hi⟩

/-- The interval of `max x y` for `x` in `a` and `y` in `b`. -/
def imax (a b : Itv) : Itv := ⟨max a.lo b.lo, max a.hi b.hi⟩

/-- `x` lies in the interval. -/
def Mem (x : Int) (i : Itv) : Prop := i.lo ≤ x ∧ x ≤ i.hi

/-- The greatest magnitude of an integer of the interval. -/
def mag (i : Itv) : Nat := max i.lo.natAbs i.hi.natAbs

end Itv

/-- The interval of a binary integer operation of the IR on two intervals (`Range.Lemmas.mem_ibin`). -/
def ibin : IBin → Itv → Itv → Itv
  | .add, a, b => a.add b
  | .sub, a, b => a.sub b
  | .mul, a, b => a.mul b
  | .div, a, b => a.div b
  | .mod, a, b => a.mod b
  | .min, a, b => a.imin b
  | .max, a, b => a.imax b

/-- A binary operation on ranges that may be unknown. -/
def lift2 (f : Itv → Itv → Itv) : Option Itv → Option Itv → Option Itv
  | some a, some b => some (f a b)
  | _, _ => none

end Range

end NumLean.KernelLang
