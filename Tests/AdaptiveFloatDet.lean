module

public import NumLean.Scalar.AdaptiveFloat
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Instances
public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Scalar.Internal.AdaptiveFloat.Check
public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public import NumLean.Data.Scalars.AdaptiveFloat.Det
public import NumLean.Data.Scalars.AdaptiveFloat.SmallTensorOps
public import NumLean.Data.SmallTensor.Notation
public import NumLean.Data.SmallTensor.Det
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Rounding.Instances
public meta import NumLean.Scalar.AdaptiveFloat
public meta import NumLean.Scalar.AdaptiveFloat.InputRange
public meta import NumLean.Scalar.AdaptiveFloat.Instances
public meta import NumLean.Scalar.AdaptiveFloat.Within
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Check
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public meta import NumLean.Data.Scalars.AdaptiveFloat.Det
public meta import NumLean.Data.Scalars.AdaptiveFloat.SmallTensorOps
public meta import NumLean.Data.SmallTensor.Notation
public meta import NumLean.Data.SmallTensor.Det
public meta import NumLean.Rounding.Internal.IEEE.OfBits
public meta import NumLean.Rounding.Instances

/-!
# Exit tests of the exact scalar `AdaptiveFloat Float64`

* `det` at `SmallTensor (AdaptiveFloat Float) h(n, n)`, `n = 2, 3, 4, 5`, against `det` at `SmallTensor ℚ`
  of the `IEEEBinary.toRat` of the entries, through `evalRat`, on random integer, random dyadic and
  wide entries, near-singular matrices (a row equal to another one plus a small perturbation) and
  exactly singular matrices (a repeated row, a zero row, a row that is an integer combination of two
  others). Every input passes `InputRange.isValidInput` and the range supports degree `n`
  (`SupportsDegree`, by `decide`). After each row: `evalRat` equals the `ℚ` value, the result is
  nonoverlapping, `sign` is the sign of the `ℚ` value, `size = 0` iff the `ℚ` value is `0`, and, in
  `ℚ`, the magnitude sum is at most `2 ^ detMagExp` and every component is on the grid `2 ^ (n g)`.
* Counting guards against vacuity: singular rows give the empty value, near-singular rows are
  nonzero, and some wide rows have two or more components.
* Round trips: `ofFloat`, `sum`, `sub`, `mul` against the `ℚ` operations on random values.
-/

@[expose] public section

namespace NumLean.Tests.AdaptiveFloatDet

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor

/-! ### The side conditions, by `decide` -/

example : (InputRange.mk 0 10).SupportsDegree Float64 2 := by decide
example : (InputRange.mk 0 10).SupportsDegree Float64 3 := by decide
example : (InputRange.mk 0 10).SupportsDegree Float64 4 := by decide
example : (InputRange.mk 0 10).SupportsDegree Float64 5 := by decide
example : (InputRange.mk 0 13).SupportsDegree Float64 2 := by decide
example : (InputRange.mk 0 13).SupportsDegree Float64 3 := by decide
example : (InputRange.mk 0 13).SupportsDegree Float64 4 := by decide
example : (InputRange.mk 0 13).SupportsDegree Float64 5 := by decide
example : (InputRange.mk (-30) 3).SupportsDegree Float64 2 := by decide
example : (InputRange.mk (-30) 3).SupportsDegree Float64 3 := by decide
example : (InputRange.mk (-30) 3).SupportsDegree Float64 4 := by decide
example : (InputRange.mk (-30) 3).SupportsDegree Float64 5 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 2 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 3 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 4 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 5 := by decide

/-! ### Generators -/

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- The random bits of entry `(i, j)` of matrix `s`. -/
def bits (s i j : Nat) : UInt64 := sample (1000003 * s + 1009 * i + 7 * j + 1)

/-- An integer entry in `[-1000, 1000]`. -/
def intF (s i j : Nat) : Float :=
  Float.ofInt (((bits s i j >>> 11).toNat % 2001 : Nat) - 1000 : Int)

/-- A dyadic entry `k / 2 ^ 30` with `|k| ≤ 2 ^ 30`: in `[-1, 1]`, on the grid `2 ^ (-30)`. -/
def dyadF (s i j : Nat) : Float :=
  Float.ofInt (((bits s i j >>> 11).toNat % (2 ^ 31 + 1) : Nat) - 2 ^ 30 : Int) / 1073741824.0

/-- A wide entry: a random normal float with exponent in `[-138, 189]`, so `|x| < 2 ^ 190` and it is
a multiple of `2 ^ (-190)`. -/
def wideF (s i j : Nat) : Float :=
  let r := bits s i j
  let e := 885 + (r >>> 52).toNat % 328
  Float.ofBits ((r &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (e.toUInt64 <<< 52))

/-- Row `b` of `g` replaced by row `a`. -/
def repeatRow (g : Nat → Nat → Float) (a b : Nat) : Nat → Nat → Float :=
  fun i j => if i == b then g a j else g i j

/-- Row `2` of `g` replaced by `2 * row 0 - 3 * row 1`. -/
def combRow (g : Nat → Nat → Float) : Nat → Nat → Float :=
  fun i j => if i == 2 then 2.0 * g 0 j - 3.0 * g 1 j else g i j

/-- Row `a` of `g` replaced by zeros. -/
def zeroRow (g : Nat → Nat → Float) (a : Nat) : Nat → Nat → Float :=
  fun i j => if i == a then 0.0 else g i j

/-- Row `1` of `g` replaced by row `0` plus `δ` at column `c`. -/
def nearRow (g : Nat → Nat → Float) (δ : Float) (c : Nat) : Nat → Nat → Float :=
  fun i j => if i == 1 then (if j == c then g 0 j + δ else g 0 j) else g i j

/-- Row `1` of `g` replaced by row `0`, with the entry at column `c` replaced by the next float. -/
def nearUlpRow (g : Nat → Nat → Float) (c : Nat) : Nat → Nat → Float :=
  fun i j => if i == 1 then
    (if j == c then Float.ofBits ((g 0 j).toBits + 1) else g 0 j) else g i j

/-! ### The check of one matrix -/

/-- `ℚ` sign. -/
def ratSign (q : ℚ) : SignType := SignType.sign q

/-- What a row reports. -/
structure RowOut where
  /-- every comparison held -/
  ok : Bool
  /-- the number of components of the exact determinant -/
  size : Nat
  /-- the `ℚ` determinant is zero -/
  zero : Bool

/-- All inputs are valid for `r`. -/
def inputsValid (n : Nat) (r : InputRange) (g : Nat → Nat → Float) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => r.isValidInput (g i j)

/-- `det` of the matrix `g` at `AdaptiveFloat Float` against `det` at `ℚ`: the value, the invariant,
the sign, emptiness iff zero, and the grading of `eval_det`/`within_det` in `ℚ`. -/
def checkDet (n : Nat) (r : InputRange) (g : Nat → Nat → Float) : RowOut :=
  let A : SmallTensor (AdaptiveFloat Float) h(n, n) := ⊞ i j => AdaptiveFloat.ofFloat (g i j)
  let B : SmallTensor ℚ h(n, n) := ⊞ i j => IEEEBinary.toRat (g i j)
  let d := A.det
  let q := B.det
  let comps := d.toList.map IEEEBinary.toRat
  { ok := inputsValid n r g && d.evalRat == q && d.isNonoverlapping &&
      d.sign == ratSign q && ((d.size == 0) == (q == 0)) &&
      decide ((comps.map (|·|)).sum ≤ 2 ^ r.detMagExp n) &&
      comps.all (fun c => (c / 2 ^ ((n : ℤ) * r.gridExp)).den == 1)
    size := d.size
    zero := q == 0 }

/-- Totals over the rows of a family. -/
structure Tally where
  rows : Nat := 0
  bad : Nat := 0
  /-- rows with the empty value and a zero `ℚ` determinant -/
  empty : Nat := 0
  /-- rows with a nonzero `ℚ` determinant -/
  nonzero : Nat := 0
  /-- rows with two or more components -/
  multi : Nat := 0

def Tally.add (t : Tally) (r : RowOut) : Tally :=
  { rows := t.rows + 1
    bad := t.bad + (if r.ok then 0 else 1)
    empty := t.empty + (if r.size == 0 && r.zero then 1 else 0)
    nonzero := t.nonzero + (if r.zero then 0 else 1)
    multi := t.multi + (if 2 ≤ r.size then 1 else 0) }

/-- The totals of `rows` matrices `g s`, `s < rows`, of degree `n`. -/
def tally (rows n : Nat) (r : InputRange) (g : Nat → Nat → Nat → Float) : Tally :=
  (List.range rows).foldl (fun t s => t.add (checkDet n r (g s))) {}

/-- The family holds for `n = 2, 3, 4, 5`: no bad row, and `p` on the totals of each size. -/
def allSizes (rows : Nat) (r : InputRange) (g : Nat → Nat → Nat → Float) (p : Nat → Tally → Bool) :
    Bool :=
  [2, 3, 4, 5].all fun n => let t := tally rows n r g; t.rows == rows && t.bad == 0 && p n t

/-! ### Random matrices -/

#guard allSizes 20 ⟨0, 10⟩ intF fun _ t => 18 ≤ t.nonzero
#guard allSizes 20 ⟨-30, 0⟩ dyadF fun _ t => 18 ≤ t.nonzero
#guard allSizes 8 ⟨-190, 190⟩ wideF fun _ t => 8 ≤ t.nonzero
-- wide determinants have many components: the vacuity guard
#guard [3, 4, 5].all fun n => 4 ≤ (tally 8 n ⟨-190, 190⟩ wideF).multi

-- the check can fail: a range that is too small makes the inputs invalid, and a grid that is too
-- coarse makes the components miss it
#guard (tally 5 3 ⟨0, 5⟩ intF).bad == 5
#guard (tally 5 3 ⟨-30, 10⟩ intF).bad == 0 && (tally 5 3 ⟨2, 10⟩ intF).bad == 5

/-! ### Near-singular matrices: a row equal to another one plus a small perturbation -/

#guard allSizes 20 ⟨0, 10⟩ (fun s => nearRow (intF s) 1.0 (s % 2)) fun _ t => 15 ≤ t.nonzero
#guard allSizes 20 ⟨-30, 1⟩ (fun s => nearRow (dyadF s) (1.0 / 1073741824.0) (s % 2))
  fun _ t => 15 ≤ t.nonzero
#guard allSizes 8 ⟨-190, 190⟩ (fun s => nearUlpRow (wideF s) (s % 2)) fun _ t => 8 ≤ t.nonzero
-- the near-singular wide determinants have many components
#guard [3, 4, 5].all fun n =>
  4 ≤ (tally 8 n ⟨-190, 190⟩ fun s => nearUlpRow (wideF s) (s % 2)).multi

/-! ### Exactly singular matrices give the empty value -/

-- a repeated row
#guard allSizes 12 ⟨0, 10⟩ (fun s => repeatRow (intF s) 0 1) fun _ t => t.empty == 12
#guard allSizes 12 ⟨-30, 0⟩ (fun s => repeatRow (dyadF s) (s % 2) (1 - s % 2)) fun _ t => t.empty == 12
#guard allSizes 8 ⟨-190, 190⟩ (fun s => repeatRow (wideF s) 0 1) fun _ t => t.empty == 8
-- a zero row
#guard allSizes 8 ⟨0, 10⟩ (fun s => zeroRow (intF s) (s % 2)) fun _ t => t.empty == 8
#guard allSizes 8 ⟨-190, 190⟩ (fun s => zeroRow (wideF s) 1) fun _ t => t.empty == 8
-- a row that is an integer combination of two others, `n ≥ 3`
#guard [3, 4, 5].all fun n =>
  let t := tally 12 n ⟨0, 13⟩ fun s => combRow (intF s)
  t.rows == 12 && t.bad == 0 && t.empty == 12
#guard [3, 4, 5].all fun n =>
  let t := tally 12 n ⟨-30, 3⟩ fun s => combRow (dyadF s)
  t.rows == 12 && t.bad == 0 && t.empty == 12

/-! ### Round trips of `ofFloat`, `sum`, `sub`, `mul` -/

/-- A random finite float of any exponent: every tenth is subnormal (field `0`) and every tenth
has the largest exponent (field `2046`). -/
def anyF (i : Nat) : Float :=
  let r := sample (7 * i + 3)
  let e := if i % 10 == 0 then 0 else if i % 10 == 1 then 2046 else (r >>> 52).toNat % 2047
  Float.ofBits ((r &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (e.toUInt64 <<< 52))

/-- A random float of exponent in `[-100, 100]`. -/
def midF (i : Nat) : Float :=
  let r := sample (7 * i + 5)
  Float.ofBits ((r &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| ((923 + (r >>> 52).toNat % 201).toUInt64 <<< 52))

/-- A random expansion of up to three floats of exponent in `[-100, 100]`. -/
def midE (i : Nat) : AdaptiveFloat Float :=
  ((AdaptiveFloat.ofFloat (midF (3 * i))).grow (midF (3 * i + 1))).grow (midF (3 * i + 2))

#guard [0.0, -0.0, Float.ofBits 1, -(Float.ofBits 1), Float.ofBits 0x000FFFFFFFFFFFFF,
    Float.ofBits 0x7FEFFFFFFFFFFFFF, 1.0, -1.5].all fun x =>
  (AdaptiveFloat.ofFloat x).evalRat == IEEEBinary.toRat x
#guard (List.range 200).all fun i =>
  (AdaptiveFloat.ofFloat (anyF i)).evalRat == IEEEBinary.toRat (anyF i) &&
    (AdaptiveFloat.ofFloat (anyF i)).size == (if IEEEBinary.toRat (anyF i) == 0 then 0 else 1)
-- the generator is not stuck: subnormals and large values occur
#guard 15 ≤ ((List.range 200).filter fun i => (anyF i).abs < 2.2250738585072014e-308).length
#guard 15 ≤ ((List.range 200).filter fun i => 1e300 < (anyF i).abs).length

#guard (List.range 40).all fun i =>
  let e := midE (2 * i)
  let f := midE (2 * i + 1)
  (AdaptiveFloat.sum e f).evalRat == e.evalRat + f.evalRat &&
    (AdaptiveFloat.sum e f).isNonoverlapping &&
    (AdaptiveFloat.sub e f).evalRat == e.evalRat - f.evalRat &&
    (AdaptiveFloat.sub e f).isNonoverlapping &&
    (AdaptiveFloat.mul e f).evalRat == e.evalRat * f.evalRat &&
    (AdaptiveFloat.mul e f).isNonoverlapping
-- the operands have several components, and the results too
#guard 30 ≤ ((List.range 40).filter fun i => 2 ≤ (midE (2 * i)).size).length
#guard 30 ≤ ((List.range 40).filter fun i =>
  2 ≤ (AdaptiveFloat.mul (midE (2 * i)) (midE (2 * i + 1))).size).length
#guard (List.range 40).all fun i =>
  let e := midE i
  (AdaptiveFloat.sub e e).size == 0 && (AdaptiveFloat.sum e (AdaptiveFloat.neg e)).size == 0

end NumLean.Tests.AdaptiveFloatDet
