module

public import NumLean.Kernel.IR.Eval

/-!
# Intervals of integers

The arithmetic of `Range.Itv` (the type is in `IR/Basic.lean`): the interval of a sum, a product, a quotient and
a remainder rounding toward zero, a minimum, a maximum, the greatest magnitude (`Range.Itv.mag`), and `Range.ibin` for the binary integer operations of
the IR. The range rule of an integer primitive (`Prim.range`) is written with them.

`Range.Itv.Mem x i`: `x` lies in the interval `i`. That the intervals contain the values is in
`IR/IntervalLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Range

namespace Itv

def point (n : Int) : Itv := ⟨n, n⟩

def join (a b : Itv) : Itv := ⟨min a.lo b.lo, max a.hi b.hi⟩

def neg (a : Itv) : Itv := ⟨-a.hi, -a.lo⟩

def add (a b : Itv) : Itv := ⟨a.lo + b.lo, a.hi + b.hi⟩

def sub (a b : Itv) : Itv := ⟨a.lo - b.hi, a.hi - b.lo⟩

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

def imin (a b : Itv) : Itv := ⟨min a.lo b.lo, min a.hi b.hi⟩

def imax (a b : Itv) : Itv := ⟨max a.lo b.lo, max a.hi b.hi⟩

/-- `x` lies in the interval. -/
def Mem (x : Int) (i : Itv) : Prop := i.lo ≤ x ∧ x ≤ i.hi

/-- The greatest magnitude of an integer of the interval. -/
def mag (i : Itv) : Nat := max i.lo.natAbs i.hi.natAbs

end Itv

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
