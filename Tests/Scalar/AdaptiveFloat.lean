/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloat
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Ops
public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Scalar.AdaptiveFloat.Spec
public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Scalars
public import NumLean.SmallTensor.Notation
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Rounding.Instances
public meta import NumLean.Scalar.AdaptiveFloat
public meta import NumLean.Scalar.AdaptiveFloat.InputRange
public meta import NumLean.Scalar.AdaptiveFloat.Ops
public meta import NumLean.Scalar.AdaptiveFloat.Within
public meta import NumLean.Scalar.AdaptiveFloat.Spec
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public meta import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public meta import NumLean.SmallTensor.LinAlgLemmas
public meta import NumLean.SmallTensor.Scalars
public meta import NumLean.SmallTensor.Notation
public meta import NumLean.Rounding.Internal.IEEE.OfBits
public meta import NumLean.Rounding.Instances

/-!
# Tests of `NumLean.Scalar.AdaptiveFloat` and `NumLean.Scalar.AdaptiveFloat.Spec` (`grow`, `sign`, `isNonoverlapping`)

`ofFloat a` has one component for a nonzero `a` (a subnormal included) and none for `0.0` and
`-0.0`; `grow` adds a float exactly (`1 + 1e-30` has two components, `x + (-x)` none). The exact value, read through `evalRat`, is the value of `a`. At `Float` and `Float32`.

Property test of `grow` against `ℚ` (last section): rows of `grow` steps on mid-range, wide-exponent
(subnormals up to the margin) and cancelling inputs; after every step `evalRat`, `isNonoverlapping`,
`size = 0 ↔ evalRat = 0` and `sign` are compared with an independent `ℚ` accumulator of `toRat`,
with counting guards against vacuity.
-/

@[expose] public section

namespace NumLean.Tests.AdaptiveFloat

open NumLean

#guard (AdaptiveFloat.ofFloat (1.5 : Float)).size == 1
#guard (AdaptiveFloat.ofFloat (1.5 : Float)).evalRat == 3 / 2
#guard (AdaptiveFloat.ofFloat (0.0 : Float)).size == 0
#guard (AdaptiveFloat.ofFloat (0.0 : Float)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).size == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (Float.ofBits 1)).size == 1
#guard (AdaptiveFloat.ofFloat (Float.ofBits 1)).evalRat == 1 / 2 ^ 1074
#guard (AdaptiveFloat.ofFloat (-(Float.ofBits 1))).evalRat == -(1 / 2 ^ 1074)

#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).size == 1
#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).evalRat == 3 / 2
#guard (AdaptiveFloat.ofFloat (0.0 : Float32)).size == 0
#guard (AdaptiveFloat.ofFloat (0.0 : Float32)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).size == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (Float32.ofBits 1)).size == 1
#guard (AdaptiveFloat.ofFloat (Float32.ofBits 1)).evalRat == 1 / 2 ^ 149
#guard (AdaptiveFloat.ofFloat (-(Float32.ofBits 1))).evalRat == -(1 / 2 ^ 149)

/-! `grow` -/

#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).size == 2
#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).evalRat ==
  1 + IEEEBinary.toRat (1e-30 : Float)
#guard ((AdaptiveFloat.ofFloat (1.5 : Float)).grow (-1.5)).size == 0
#guard ((AdaptiveFloat.ofFloat (1.5 : Float)).grow (-1.5)).evalRat == 0
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).size == 1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).evalRat ==
  IEEEBinary.toRat (1e-30 : Float)

/-! `foldComps` reads the components in order: the rational sum is `evalRat`, and a fold that
conses gives the reversed list. -/

#guard let e := ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow 1e-60
  e.size == 3 &&
  e.foldComps (fun s x => s + IEEEBinary.toRat x) 0 == e.evalRat &&
  e.foldComps (fun l x => IEEEBinary.toRat x :: l) [] == (e.toList.map IEEEBinary.toRat).reverse &&
  e.foldComps (fun k _ => k + 1) 0 == 3
#guard let e := ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-10).grow 1e-20
  e.size == 3 &&
  e.foldComps (fun s x => s + IEEEBinary.toRat x) 0 == e.evalRat &&
  e.foldComps (fun l x => IEEEBinary.toRat x :: l) [] == (e.toList.map IEEEBinary.toRat).reverse &&
  e.foldComps (fun k _ => k + 1) 0 == 3
#guard (AdaptiveFloat.empty : AdaptiveFloat Float).foldComps (fun k _ => k + 1) 0 == 0

#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).size == 2
#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).evalRat ==
  1 + IEEEBinary.toRat (1e-30 : Float32)
#guard ((AdaptiveFloat.ofFloat (1.5 : Float32)).grow (-1.5)).size == 0
#guard ((AdaptiveFloat.ofFloat (1.5 : Float32)).grow (-1.5)).evalRat == 0
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).size == 1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).evalRat ==
  IEEEBinary.toRat (1e-30 : Float32)

/-! `sign` -/

#guard (AdaptiveFloat.ofFloat (2.5 : Float)).sign == 1
#guard (AdaptiveFloat.ofFloat (-2.5 : Float)).sign == -1
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).sign == 0
#guard (AdaptiveFloat.empty : AdaptiveFloat Float).sign == 0
#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).sign == 1
#guard ((AdaptiveFloat.ofFloat (-1.0 : Float)).grow 1e-30).sign == -1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).sign == 1
#guard ((((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).grow (-1e-30)).sign == 0

#guard (AdaptiveFloat.ofFloat (2.5 : Float32)).sign == 1
#guard (AdaptiveFloat.ofFloat (-2.5 : Float32)).sign == -1
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).sign == 0
#guard (AdaptiveFloat.empty : AdaptiveFloat Float32).sign == 0
#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).sign == 1
#guard ((AdaptiveFloat.ofFloat (-1.0 : Float32)).grow 1e-30).sign == -1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).sign == 1
#guard ((((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).grow (-1e-30)).sign == 0

/-! `isNonoverlapping` -/

#guard (AdaptiveFloat.empty : AdaptiveFloat Float).isNonoverlapping
#guard (AdaptiveFloat.ofFloat (1.5 : Float)).isNonoverlapping
#guard (⟨Buffer.ofArray #[(0.5 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard (⟨Buffer.ofArray #[(1e-30 : Float), 1.0, 8.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float), 3.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.0 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.5 : Float), -0.0, 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow 3.0).isNonoverlapping

#guard (AdaptiveFloat.empty : AdaptiveFloat Float32).isNonoverlapping
#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).isNonoverlapping
#guard (⟨Buffer.ofArray #[(0.5 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard (⟨Buffer.ofArray #[(1e-30 : Float32), 1.0, 8.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float32), 3.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.0 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.5 : Float32), -0.0, 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow 3.0).isNonoverlapping

/-! ## Property test of `grow` against `ℚ`

A row folds `grow` over a sequence of inputs from `empty`, next to an independent `ℚ` accumulator
of `toRat` of the inputs. A row stops when `GrowMargin` fails, decided in `ℚ` with the exact
`maxFinite` of the format. After every `grow` the following are compared, all through `evalRat`
and `toRat`, never through float arithmetic: `evalRat (grow e b) = evalRat e + toRat b` and equals
the accumulator; `isNonoverlapping (grow e b)`; `size = 0` iff `evalRat = 0`; `sign` is
`SignType.sign` of `evalRat`.

Families: `mid` (exponents in the middle of the range), `wide` (exponent fields over the whole
finite range, subnormals and exponents up to the margin included), `cancelAll` (random inputs, then
their negations in a rotated order, so that the value collapses to exactly `0` and the result is
empty) and `cancelComps` (random inputs, then negations of current components). Counting guards
check that the test is not vacuous: rows reaching the empty value, rows with at least 8 components,
rows with a subnormal component, steps where an error term was eliminated, and an upper limit on
the rows that the margin stopped.
-/

/-- A float format for the property test. `mkF x f` has the sign and fraction bits of `x` and the
exponent field `f`; `midField` is an exponent field in the middle of the range; fields below
`nExp` are all finite and within the margin of a row of a dozen inputs (up to the margin). -/
structure Kit (F : Type) where
  mx : ℚ
  minNormal : ℚ
  nExp : Nat
  mkF : UInt64 → Nat → F
  midField : UInt64 → Nat

def kit64 : Kit Float where
  mx := (2 ^ 53 - 1) * 2 ^ 971
  minNormal := 1 / 2 ^ 1022
  nExp := 2046
  mkF x f := Float.ofBits ((x &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (f.toUInt64 <<< 52))
  midField r := 1007 + (r >>> 59).toNat

def kit32 : Kit Float32 where
  mx := (2 ^ 24 - 1) * 2 ^ 104
  minNormal := 1 / 2 ^ 126
  nExp := 254
  mkF x f := Float32.ofBits (((x >>> 11).toUInt32 &&& (0x807FFFFF : UInt32)) ||| (f.toUInt32 <<< 23))
  midField r := 115 + (r >>> 60).toNat

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- What a row reports. -/
structure RowOut where
  /-- every comparison held -/
  ok : Bool := true
  /-- the margin stopped the row -/
  stopped : Bool := false
  /-- the value was empty after some step -/
  reachedEmpty : Bool := false
  /-- the largest number of components -/
  maxSize : Nat := 0
  /-- a component was subnormal after some step -/
  subnormal : Bool := false
  /-- steps where `grow` returned fewer than `size + 1` components (an error term or the sum was
  eliminated) -/
  elims : Nat := 0

section Run

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- `ℚ` sign. -/
def ratSign (q : ℚ) : SignType := SignType.sign q

/-- One row: `gen e hist j` is the input at step `j`, given the current value and the inputs so far
(the latest first). -/
def runRow (kit : Kit F) (gen : AdaptiveFloat F → List F → Nat → F) (len : Nat) : RowOut :=
  Id.run do
    let mut e : AdaptiveFloat F := AdaptiveFloat.empty
    let mut v : ℚ := 0
    let mut acc : ℚ := 0
    let mut hist : List F := []
    let mut out : RowOut := {}
    for j in [0:len] do
      let b := gen e hist j
      let comps := e.toList.map IEEEBinary.toRat
      -- `GrowMargin e b`, in `ℚ`
      if !(2 * (|IEEEBinary.toRat b| + 2 * (comps.map (|·|)).sum) ≤ kit.mx) then
        out := { out with stopped := true }
        break
      let e' := e.grow b
      let v' := e'.evalRat
      acc := acc + IEEEBinary.toRat b
      let ok := v' == v + IEEEBinary.toRat b && v' == acc && e'.isNonoverlapping &&
        ((e'.size == 0) == (v' == 0)) && e'.sign == ratSign v'
      let comps' := e'.toList.map IEEEBinary.toRat
      -- `magSum (grow e b) ≤ (1 + 8 / 2 ^ p) (magSum e + |b|)`, in `ℚ`
      let ok := ok && ((comps'.map (|·|)).sum ≤
        (1 + 8 / 2 ^ IEEEBinary.precision F) * ((comps.map (|·|)).sum + |IEEEBinary.toRat b|))
      out := { out with
        ok := out.ok && ok
        reachedEmpty := out.reachedEmpty || e'.size == 0
        maxSize := max out.maxSize e'.size
        subnormal := out.subnormal || comps'.any (fun c => |c| < kit.minNormal)
        elims := out.elims + (if e'.size < e.size + 1 then 1 else 0) }
      e := e'
      v := v'
      hist := b :: hist
    return out

end Run

/-- Totals over the rows of a family. -/
structure Tally where
  rows : Nat := 0
  bad : Nat := 0
  stopped : Nat := 0
  empty : Nat := 0
  big : Nat := 0
  subnormal : Nat := 0
  elims : Nat := 0

def Tally.add (t : Tally) (r : RowOut) : Tally :=
  { rows := t.rows + 1
    bad := t.bad + (if r.ok then 0 else 1)
    stopped := t.stopped + (if r.stopped then 1 else 0)
    empty := t.empty + (if r.reachedEmpty then 1 else 0)
    big := t.big + (if 8 ≤ r.maxSize then 1 else 0)
    subnormal := t.subnormal + (if r.subnormal then 1 else 0)
    elims := t.elims + r.elims }

section Families

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- Inputs of row `i`: the random bits of step `j`. -/
def bits (i j k : Nat) : UInt64 := sample (3 * (i * 64 + j) + k)

def midIn (kit : Kit F) (i j : Nat) : F := kit.mkF (bits i j 0) (kit.midField (bits i j 1))

def wideIn (kit : Kit F) (i j : Nat) : F := kit.mkF (bits i j 0) ((bits i j 1 >>> 8).toNat % kit.nExp)

def midRow (kit : Kit F) (i : Nat) : RowOut := runRow kit (fun _ _ j => midIn kit i j) 12

def wideRow (kit : Kit F) (i : Nat) : RowOut := runRow kit (fun _ _ j => wideIn kit i j) 12

/-- Random inputs (mid or wide), then their negations in an order rotated by `i`. -/
def cancelAllRow (kit : Kit F) (i : Nat) : RowOut :=
  let K := 4 + i % 4
  runRow kit (fun _ hist j =>
    if j < K then (if i % 2 == 0 then midIn kit i j else wideIn kit i j)
    else -(hist.reverse.getD ((j - K + i) % K) (midIn kit i j))) (2 * K)

/-- Random inputs, then negations of random current components. -/
def cancelCompsRow (kit : Kit F) (i : Nat) : RowOut :=
  let K := 3 + i % 4
  runRow kit (fun e _ j =>
    if j < K || e.size == 0 then midIn kit i j
    else -(e.toList.getD ((bits i j 2).toNat % e.size) (midIn kit i j))) (K + 8)

def tally (rows : Nat) (row : Nat → RowOut) : Tally :=
  (List.range rows).foldl (fun t i => t.add (row i)) {}

end Families

#guard let t := tally 300 (midRow kit64)
  t.bad == 0 && t.stopped == 0 && 200 ≤ t.elims
#guard let t := tally 300 (midRow kit32)
  t.bad == 0 && t.stopped == 0 && 200 ≤ t.elims
#guard let t := tally 600 (wideRow kit64)
  t.bad == 0 && 1 ≤ t.stopped && t.stopped * 4 ≤ t.rows && t.rows ≤ 2 * t.big &&
    10 ≤ t.subnormal && 50 ≤ t.elims
#guard let t := tally 600 (wideRow kit32)
  t.bad == 0 && 1 ≤ t.stopped && t.stopped * 4 ≤ t.rows && t.rows ≤ 2 * t.big &&
    10 ≤ t.subnormal && 50 ≤ t.elims
#guard let t := tally 300 (cancelAllRow kit64)
  t.bad == 0 && t.stopped * 4 ≤ t.rows && t.rows ≤ 2 * t.empty && 100 ≤ t.elims
#guard let t := tally 300 (cancelAllRow kit32)
  t.bad == 0 && t.stopped * 4 ≤ t.rows && t.rows ≤ 2 * t.empty && 100 ≤ t.elims
#guard let t := tally 300 (cancelCompsRow kit64)
  t.bad == 0 && t.stopped == 0 && 20 ≤ t.empty && 100 ≤ t.elims
#guard let t := tally 300 (cancelCompsRow kit32)
  t.bad == 0 && t.stopped == 0 && 20 ≤ t.empty && 100 ≤ t.elims

/-! `sum`, `neg`, `sub`: the exact value, the invariant, cancellation, empty operands. -/

section SumNegSubFloat

private def eF64 : AdaptiveFloat Float := ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30)
private def fF64 : AdaptiveFloat Float := ((AdaptiveFloat.ofFloat (1.5 : Float)).grow 1e-20).grow 1e-45
/-- overlapping with `eF64`: the components of `fF64` are in between those of `eF64` -/
private def gF64 : AdaptiveFloat Float := (AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30

#guard eF64.size == 2 && fF64.size == 3 && gF64.size == 2
#guard (AdaptiveFloat.sum eF64 fF64).evalRat == eF64.evalRat + fF64.evalRat
#guard (AdaptiveFloat.sum eF64 fF64).isNonoverlapping
#guard (AdaptiveFloat.sum eF64 gF64).evalRat == eF64.evalRat + gF64.evalRat
#guard (AdaptiveFloat.sum eF64 gF64).isNonoverlapping
#guard (AdaptiveFloat.neg fF64).evalRat == -fF64.evalRat
#guard (AdaptiveFloat.neg fF64).size == fF64.size && (AdaptiveFloat.neg fF64).isNonoverlapping
#guard (AdaptiveFloat.neg (AdaptiveFloat.neg fF64)).toList.map IEEEBinary.toRat ==
  fF64.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.neg (AdaptiveFloat.empty : AdaptiveFloat Float)).size == 0
#guard (AdaptiveFloat.sub eF64 fF64).evalRat == eF64.evalRat - fF64.evalRat
#guard (AdaptiveFloat.sub eF64 fF64).isNonoverlapping
-- cancelling
#guard (AdaptiveFloat.sum eF64 (AdaptiveFloat.neg eF64)).size == 0
#guard (AdaptiveFloat.sum fF64 (AdaptiveFloat.neg fF64)).size == 0
#guard (AdaptiveFloat.sub fF64 fF64).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.sum eF64 fF64) fF64).evalRat == eF64.evalRat
#guard (AdaptiveFloat.sub (AdaptiveFloat.sum eF64 fF64) fF64).isNonoverlapping
-- empty operands
#guard (AdaptiveFloat.sum (AdaptiveFloat.empty : AdaptiveFloat Float) fF64).toList.map
    IEEEBinary.toRat == fF64.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.sum eF64 (AdaptiveFloat.empty : AdaptiveFloat Float)).toList.map
    IEEEBinary.toRat == eF64.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.sum (AdaptiveFloat.empty : AdaptiveFloat Float) AdaptiveFloat.empty).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.empty : AdaptiveFloat Float) fF64).evalRat == -fF64.evalRat


-- `scale`: exact value and invariant; the products with `0.1` are inexact (`twoProd` has a nonzero second part)
#guard (AdaptiveFloat.scale eF64 (0.1 : Float)).evalRat == eF64.evalRat * IEEEBinary.toRat (0.1 : Float)
#guard (AdaptiveFloat.scale eF64 (0.1 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale fF64 (0.1 : Float)).evalRat == fF64.evalRat * IEEEBinary.toRat (0.1 : Float)
#guard (AdaptiveFloat.scale fF64 (0.1 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale gF64 (0.1 : Float)).evalRat == gF64.evalRat * IEEEBinary.toRat (0.1 : Float)
#guard (AdaptiveFloat.scale gF64 (0.1 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale eF64 (-3.0 : Float)).evalRat == eF64.evalRat * IEEEBinary.toRat (-3.0 : Float)
#guard (AdaptiveFloat.scale eF64 (-3.0 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale fF64 (-3.0 : Float)).evalRat == fF64.evalRat * IEEEBinary.toRat (-3.0 : Float)
#guard (AdaptiveFloat.scale fF64 (-3.0 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale gF64 (-3.0 : Float)).evalRat == gF64.evalRat * IEEEBinary.toRat (-3.0 : Float)
#guard (AdaptiveFloat.scale gF64 (-3.0 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale eF64 (1234.5678 : Float)).evalRat == eF64.evalRat * IEEEBinary.toRat (1234.5678 : Float)
#guard (AdaptiveFloat.scale eF64 (1234.5678 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale fF64 (1234.5678 : Float)).evalRat == fF64.evalRat * IEEEBinary.toRat (1234.5678 : Float)
#guard (AdaptiveFloat.scale fF64 (1234.5678 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale gF64 (1234.5678 : Float)).evalRat == gF64.evalRat * IEEEBinary.toRat (1234.5678 : Float)
#guard (AdaptiveFloat.scale gF64 (1234.5678 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale eF64 (1e-3 : Float)).evalRat == eF64.evalRat * IEEEBinary.toRat (1e-3 : Float)
#guard (AdaptiveFloat.scale eF64 (1e-3 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale fF64 (1e-3 : Float)).evalRat == fF64.evalRat * IEEEBinary.toRat (1e-3 : Float)
#guard (AdaptiveFloat.scale fF64 (1e-3 : Float)).isNonoverlapping
#guard (AdaptiveFloat.scale gF64 (1e-3 : Float)).evalRat == gF64.evalRat * IEEEBinary.toRat (1e-3 : Float)
#guard (AdaptiveFloat.scale gF64 (1e-3 : Float)).isNonoverlapping
#guard (IEEEBinary.twoProd (1.0000001 : Float) (0.1 : Float)).2 != 0
#guard (AdaptiveFloat.scale fF64 (0.0 : Float)).size == 0
#guard (AdaptiveFloat.scale (AdaptiveFloat.empty : AdaptiveFloat Float) (0.1 : Float)).size == 0
#guard (AdaptiveFloat.scale fF64 (1.0 : Float)).toList.map IEEEBinary.toRat == fF64.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.scale fF64 (3.0 : Float)).size ≤ 2 * fF64.size
#guard (AdaptiveFloat.sum (AdaptiveFloat.scale eF64 (0.1 : Float)) (AdaptiveFloat.scale eF64 (-0.1 : Float))).size == 0

-- `mul`: exact value and invariant on multi-component operands
#guard (AdaptiveFloat.mul eF64 fF64).evalRat == eF64.evalRat * fF64.evalRat
#guard (AdaptiveFloat.mul eF64 fF64).isNonoverlapping
#guard (AdaptiveFloat.mul eF64 fF64).size ≤ 2 * eF64.size * fF64.size
#guard (AdaptiveFloat.mul fF64 eF64).evalRat == fF64.evalRat * eF64.evalRat
#guard (AdaptiveFloat.mul fF64 eF64).isNonoverlapping
#guard (AdaptiveFloat.mul fF64 eF64).size ≤ 2 * fF64.size * eF64.size
#guard (AdaptiveFloat.mul eF64 gF64).evalRat == eF64.evalRat * gF64.evalRat
#guard (AdaptiveFloat.mul eF64 gF64).isNonoverlapping
#guard (AdaptiveFloat.mul eF64 gF64).size ≤ 2 * eF64.size * gF64.size
#guard (AdaptiveFloat.mul fF64 fF64).evalRat == fF64.evalRat * fF64.evalRat
#guard (AdaptiveFloat.mul fF64 fF64).isNonoverlapping
#guard (AdaptiveFloat.mul fF64 fF64).size ≤ 2 * fF64.size * fF64.size
#guard (AdaptiveFloat.mul fF64 gF64).evalRat == fF64.evalRat * gF64.evalRat
#guard (AdaptiveFloat.mul fF64 gF64).isNonoverlapping
#guard (AdaptiveFloat.mul fF64 gF64).size ≤ 2 * fF64.size * gF64.size
-- empty operands
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float) fF64).size == 0
#guard (AdaptiveFloat.mul fF64 (AdaptiveFloat.empty : AdaptiveFloat Float)).size == 0
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float) (AdaptiveFloat.empty : AdaptiveFloat Float)).size == 0
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float) fF64).evalRat == 0
#guard (AdaptiveFloat.mul fF64 (AdaptiveFloat.empty : AdaptiveFloat Float)).isNonoverlapping
-- unit and cancellation
#guard (AdaptiveFloat.mul fF64 (AdaptiveFloat.ofFloat (1.0 : Float))).toList.map IEEEBinary.toRat == fF64.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.mul fF64 (AdaptiveFloat.sub eF64 eF64)).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.mul eF64 fF64) (AdaptiveFloat.mul fF64 eF64)).size == 0
-- a product that cancels nothing: four partial products, four components
#guard let a := (AdaptiveFloat.ofFloat (1.0 : Float)).grow (Float.scaleB 1.0 (-60))
  let b := (AdaptiveFloat.ofFloat (1.0 : Float)).grow (Float.scaleB 1.0 (-200))
  let m := AdaptiveFloat.mul a b
  m.size == 4 && m.isNonoverlapping && m.evalRat == a.evalRat * b.evalRat
end SumNegSubFloat

section SumNegSubFloat32

private def eF32 : AdaptiveFloat Float32 := ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-10)
private def fF32 : AdaptiveFloat Float32 := ((AdaptiveFloat.ofFloat (1.5 : Float32)).grow 1e-6).grow 1e-15
/-- overlapping with `eF32`: the components of `fF32` are in between those of `eF32` -/
private def gF32 : AdaptiveFloat Float32 := (AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-10

#guard eF32.size == 2 && fF32.size == 3 && gF32.size == 2
#guard (AdaptiveFloat.sum eF32 fF32).evalRat == eF32.evalRat + fF32.evalRat
#guard (AdaptiveFloat.sum eF32 fF32).isNonoverlapping
#guard (AdaptiveFloat.sum eF32 gF32).evalRat == eF32.evalRat + gF32.evalRat
#guard (AdaptiveFloat.sum eF32 gF32).isNonoverlapping
#guard (AdaptiveFloat.neg fF32).evalRat == -fF32.evalRat
#guard (AdaptiveFloat.neg fF32).size == fF32.size && (AdaptiveFloat.neg fF32).isNonoverlapping
#guard (AdaptiveFloat.neg (AdaptiveFloat.neg fF32)).toList.map IEEEBinary.toRat ==
  fF32.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.neg (AdaptiveFloat.empty : AdaptiveFloat Float32)).size == 0
#guard (AdaptiveFloat.sub eF32 fF32).evalRat == eF32.evalRat - fF32.evalRat
#guard (AdaptiveFloat.sub eF32 fF32).isNonoverlapping
-- cancelling
#guard (AdaptiveFloat.sum eF32 (AdaptiveFloat.neg eF32)).size == 0
#guard (AdaptiveFloat.sum fF32 (AdaptiveFloat.neg fF32)).size == 0
#guard (AdaptiveFloat.sub fF32 fF32).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.sum eF32 fF32) fF32).evalRat == eF32.evalRat
#guard (AdaptiveFloat.sub (AdaptiveFloat.sum eF32 fF32) fF32).isNonoverlapping
-- empty operands
#guard (AdaptiveFloat.sum (AdaptiveFloat.empty : AdaptiveFloat Float32) fF32).toList.map
    IEEEBinary.toRat == fF32.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.sum eF32 (AdaptiveFloat.empty : AdaptiveFloat Float32)).toList.map
    IEEEBinary.toRat == eF32.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.sum (AdaptiveFloat.empty : AdaptiveFloat Float32) AdaptiveFloat.empty).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.empty : AdaptiveFloat Float32) fF32).evalRat == -fF32.evalRat


-- `scale`: exact value and invariant; the products with `0.1` are inexact (`twoProd` has a nonzero second part)
#guard (AdaptiveFloat.scale eF32 (0.1 : Float32)).evalRat == eF32.evalRat * IEEEBinary.toRat (0.1 : Float32)
#guard (AdaptiveFloat.scale eF32 (0.1 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale fF32 (0.1 : Float32)).evalRat == fF32.evalRat * IEEEBinary.toRat (0.1 : Float32)
#guard (AdaptiveFloat.scale fF32 (0.1 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale gF32 (0.1 : Float32)).evalRat == gF32.evalRat * IEEEBinary.toRat (0.1 : Float32)
#guard (AdaptiveFloat.scale gF32 (0.1 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale eF32 (-3.0 : Float32)).evalRat == eF32.evalRat * IEEEBinary.toRat (-3.0 : Float32)
#guard (AdaptiveFloat.scale eF32 (-3.0 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale fF32 (-3.0 : Float32)).evalRat == fF32.evalRat * IEEEBinary.toRat (-3.0 : Float32)
#guard (AdaptiveFloat.scale fF32 (-3.0 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale gF32 (-3.0 : Float32)).evalRat == gF32.evalRat * IEEEBinary.toRat (-3.0 : Float32)
#guard (AdaptiveFloat.scale gF32 (-3.0 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale eF32 (1234.5678 : Float32)).evalRat == eF32.evalRat * IEEEBinary.toRat (1234.5678 : Float32)
#guard (AdaptiveFloat.scale eF32 (1234.5678 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale fF32 (1234.5678 : Float32)).evalRat == fF32.evalRat * IEEEBinary.toRat (1234.5678 : Float32)
#guard (AdaptiveFloat.scale fF32 (1234.5678 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale gF32 (1234.5678 : Float32)).evalRat == gF32.evalRat * IEEEBinary.toRat (1234.5678 : Float32)
#guard (AdaptiveFloat.scale gF32 (1234.5678 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale eF32 (1e-3 : Float32)).evalRat == eF32.evalRat * IEEEBinary.toRat (1e-3 : Float32)
#guard (AdaptiveFloat.scale eF32 (1e-3 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale fF32 (1e-3 : Float32)).evalRat == fF32.evalRat * IEEEBinary.toRat (1e-3 : Float32)
#guard (AdaptiveFloat.scale fF32 (1e-3 : Float32)).isNonoverlapping
#guard (AdaptiveFloat.scale gF32 (1e-3 : Float32)).evalRat == gF32.evalRat * IEEEBinary.toRat (1e-3 : Float32)
#guard (AdaptiveFloat.scale gF32 (1e-3 : Float32)).isNonoverlapping
#guard (IEEEBinary.twoProd (1.0000001 : Float32) (0.1 : Float32)).2 != 0
#guard (AdaptiveFloat.scale fF32 (0.0 : Float32)).size == 0
#guard (AdaptiveFloat.scale (AdaptiveFloat.empty : AdaptiveFloat Float32) (0.1 : Float32)).size == 0
#guard (AdaptiveFloat.scale fF32 (1.0 : Float32)).toList.map IEEEBinary.toRat == fF32.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.scale fF32 (3.0 : Float32)).size ≤ 2 * fF32.size
#guard (AdaptiveFloat.sum (AdaptiveFloat.scale eF32 (0.1 : Float32)) (AdaptiveFloat.scale eF32 (-0.1 : Float32))).size == 0

-- `mul`: exact value and invariant on multi-component operands
#guard (AdaptiveFloat.mul eF32 fF32).evalRat == eF32.evalRat * fF32.evalRat
#guard (AdaptiveFloat.mul eF32 fF32).isNonoverlapping
#guard (AdaptiveFloat.mul eF32 fF32).size ≤ 2 * eF32.size * fF32.size
#guard (AdaptiveFloat.mul fF32 eF32).evalRat == fF32.evalRat * eF32.evalRat
#guard (AdaptiveFloat.mul fF32 eF32).isNonoverlapping
#guard (AdaptiveFloat.mul fF32 eF32).size ≤ 2 * fF32.size * eF32.size
#guard (AdaptiveFloat.mul eF32 gF32).evalRat == eF32.evalRat * gF32.evalRat
#guard (AdaptiveFloat.mul eF32 gF32).isNonoverlapping
#guard (AdaptiveFloat.mul eF32 gF32).size ≤ 2 * eF32.size * gF32.size
#guard (AdaptiveFloat.mul fF32 fF32).evalRat == fF32.evalRat * fF32.evalRat
#guard (AdaptiveFloat.mul fF32 fF32).isNonoverlapping
#guard (AdaptiveFloat.mul fF32 fF32).size ≤ 2 * fF32.size * fF32.size
#guard (AdaptiveFloat.mul fF32 gF32).evalRat == fF32.evalRat * gF32.evalRat
#guard (AdaptiveFloat.mul fF32 gF32).isNonoverlapping
#guard (AdaptiveFloat.mul fF32 gF32).size ≤ 2 * fF32.size * gF32.size
-- empty operands
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float32) fF32).size == 0
#guard (AdaptiveFloat.mul fF32 (AdaptiveFloat.empty : AdaptiveFloat Float32)).size == 0
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float32) (AdaptiveFloat.empty : AdaptiveFloat Float32)).size == 0
#guard (AdaptiveFloat.mul (AdaptiveFloat.empty : AdaptiveFloat Float32) fF32).evalRat == 0
#guard (AdaptiveFloat.mul fF32 (AdaptiveFloat.empty : AdaptiveFloat Float32)).isNonoverlapping
-- unit and cancellation
#guard (AdaptiveFloat.mul fF32 (AdaptiveFloat.ofFloat (1.0 : Float32))).toList.map IEEEBinary.toRat == fF32.toList.map IEEEBinary.toRat
#guard (AdaptiveFloat.mul fF32 (AdaptiveFloat.sub eF32 eF32)).size == 0
#guard (AdaptiveFloat.sub (AdaptiveFloat.mul eF32 fF32) (AdaptiveFloat.mul fF32 eF32)).size == 0
-- a product that cancels nothing: four partial products, four components
#guard let a := (AdaptiveFloat.ofFloat (1.0 : Float32)).grow (Float32.scaleB 1.0 (-30))
  let b := (AdaptiveFloat.ofFloat (1.0 : Float32)).grow (Float32.scaleB 1.0 (-60))
  let m := AdaptiveFloat.mul a b
  m.size == 4 && m.isNonoverlapping && m.evalRat == a.evalRat * b.evalRat
end SumNegSubFloat32

/-! `InputRange.isValidInput`: finite, magnitude at most `2 ^ 190`, a multiple of `2 ^ (-190)`. The
floats `2 ^ 190 = 0x4BD0000000000000`, `2 ^ (-138) = 0x3750000000000000`,
`2 ^ (-191) = 0x3400000000000000`. -/

private def r190 : InputRange := ⟨-190, 190⟩

#guard r190.isValidInput (0.0 : Float)
#guard r190.isValidInput (-0.0 : Float)
#guard r190.isValidInput (1.0 : Float)
#guard r190.isValidInput (-1.5 : Float)
#guard r190.isValidInput (Float.ofBits 0x4BD0000000000000)
#guard !r190.isValidInput (Float.ofBits 0x4BD0000000000001)
#guard !r190.isValidInput (Float.ofBits 0xCBD0000000000001)
#guard !r190.isValidInput ((0.0 : Float) / 0.0)
#guard !r190.isValidInput ((1.0 : Float) / 0.0)
#guard !r190.isValidInput ((-1.0 : Float) / 0.0)
-- off the grid: `2 ^ (-191)` and the least subnormal are below it (while `0.1 = M * 2 ^ (-56)` is on it)
#guard r190.isValidInput (0.1 : Float)
#guard !r190.isValidInput (Float.ofBits 0x3400000000000000)
#guard !r190.isValidInput (Float.ofBits 1)
-- the boundary `2 ^ (-138)` of the normal floats that are always valid
#guard r190.isValidInput (Float.ofBits 0x3750000000000000)
#guard r190.isValidInput (Float.ofBits 0x3750000000000001)
#guard r190.isValidInput (Float.ofBits 0x3760000000000001)
#guard !r190.isValidInput (Float.ofBits 0x374FFFFFFFFFFFFF)
-- `Float32`: multiples of `2 ^ (-20)` up to `2 ^ 20`
#guard (InputRange.mk (-20) 20).isValidInput (1.0 : Float32)
#guard (InputRange.mk (-20) 20).isValidInput (0.0 : Float32)
#guard !(InputRange.mk (-20) 20).isValidInput (0.1 : Float32)
#guard !(InputRange.mk (-20) 20).isValidInput (3000000.0 : Float32)
#guard !(InputRange.mk (-20) 20).isValidInput ((1.0 : Float32) / 0.0)

/-! `InputRange.SupportsDegree`: at `Float64`, `g = -190`, `U = 190` supports the determinants up to
degree `5` (`detMagExp 5 = 974`, `974 + 2 < maxExponent + p = 971 + 53 = 1024`) and not degree `6` (`detMagExp 6 = 1175`). -/

example : (InputRange.mk (-190) 190).SupportsDegree Float64 5 := by decide
example : ¬ (InputRange.mk (-190) 190).SupportsDegree Float64 6 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 1 := by decide
example : (InputRange.mk (-190) 190).detMagExp 5 = 974 := by decide
example : (InputRange.mk (-190) 190).detSize 5 = 1925 := by decide
-- the sign conditions of the structure
example : ¬ (InputRange.mk 1 190).SupportsDegree Float64 2 := by decide
example : ¬ (InputRange.mk (-190) (-1)).SupportsDegree Float64 2 := by decide

/-! `magSum (grow e b)` can exceed `magSum e + |b|` (a tie rounds up and leaves a negative error):
`1 + (1 - 2^-53)` is `[-2^-53, 2]` with magnitude sum `2 + 2^-53`, while both operands have
magnitude sum at most `1`. -/

#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow (Float.ofBits 0x3FEFFFFFFFFFFFFF)).toList.map
    IEEEBinary.toRat == [-(1 / 2 ^ 53), 2]

-- `magSum_grow_le` on that example: `2 + 2^-53 ≤ (1 + 8 / 2^53) (1 + 1)`.
#guard let e := (AdaptiveFloat.ofFloat (1.0 : Float)).grow (Float.ofBits 0x3FEFFFFFFFFFFFFF)
  (e.toList.map IEEEBinary.toRat |>.map (|·|) |>.sum) ≤
    (1 + 8 / 2 ^ IEEEBinary.precision Float64) *
      (1 + |IEEEBinary.toRat (Float.ofBits 0x3FEFFFFFFFFFFFFF)|)

/-! The two examples of the docstring of `NumLean/Scalar/AdaptiveFloat/Ops.lean` (why `AdaptiveFloat`
has no lawful ring).

*The representation is not unique.* `[-2^-53, 2]` (above) and `[2^-53, 2 - 2^-52]` are both
nonoverlapping and both have the value `2 - 2^-53`, with different components: equality of the
type is not equality of the value. -/

#guard let e : AdaptiveFloat Float := ⟨Buffer.ofArray #[Float.ofBits 0xBCA0000000000000, 2.0]⟩
  let f : AdaptiveFloat Float :=
    ⟨Buffer.ofArray #[Float.ofBits 0x3CA0000000000000, Float.ofBits 0x3FFFFFFFFFFFFFFF]⟩
  e.isNonoverlapping && f.isNonoverlapping && e.evalRat == f.evalRat &&
    e.evalRat == 2 - 1 / 2 ^ 53 && e.toList.map IEEEBinary.toRat != f.toList.map IEEEBinary.toRat

/-! *The operations are exact only on `Within` values.* `2^-600 * 2^-600 = 2^-1200` is below the
smallest subnormal `2^-1074`: the entries are valid, but `ProductExact` fails for them
(`g₁ + g₂ = -1200`), so `mul` returns the empty value and `evalRat` of the product is not the product
of the `evalRat`s. -/

#guard let a := AdaptiveFloat.ofFloat (Float.ofBits 0x1A70000000000000)
  a.evalRat == 1 / 2 ^ 600 && (AdaptiveFloat.mul a a).evalRat != a.evalRat * a.evalRat

/-! ### Small powers: `x ^ 2 = x * x`, `x ^ 3 = x * x * x` with the same components

Where the products are exact, the value is that of `npowRec`, which starts at `1 * x`. Where a partial product
underflows (`ProductExact` fails) the values can differ: `1 * x` has other components than `x`. -/

example (x : AdaptiveFloat Float) : x ^ 2 = x * x := AdaptiveFloat.Lemmas.npow_two x
example (x : AdaptiveFloat Float32) : x ^ 3 = x * x * x := AdaptiveFloat.Lemmas.npow_three x

#guard (eF64 ^ 2).evalRat == eF64.evalRat ^ 2 && (eF64 ^ 2).isNonoverlapping
#guard (fF64 ^ 3).evalRat == fF64.evalRat ^ 3 && (fF64 ^ 3).isNonoverlapping
#guard (fF64 ^ 0).evalRat == 1 && (fF64 ^ 1).toList.map Float.toBits == fF64.toList.map Float.toBits
#guard (List.range 6).all fun n => (fF64 ^ n).evalRat == (npowRec n fF64).evalRat

-- the components `2^-53 s`, `(2 - 2^-52) s` with `s = 2^-485`: another value than `npowRec`'s, neither is exact
#guard
  let s : Float := Float.ofBits 0x21A0000000000000
  let x : AdaptiveFloat Float :=
    ⟨Buffer.ofArray #[Float.ofBits 0x3CA0000000000000 * s, Float.ofBits 0x3FFFFFFFFFFFFFFF * s]⟩
  IEEEBinary.toRat s == 1 / 2 ^ 485 && x.isNonoverlapping && (x ^ 2).evalRat != (npowRec 2 x).evalRat &&
    (x ^ 2).evalRat != x.evalRat ^ 2 && (npowRec 2 x).evalRat != x.evalRat ^ 2

/-! ### `det` at `(AdaptiveFloat Float)^⟦n, n⟧` (`Scalar/AdaptiveFloat/Ops.lean`, `SmallTensor/Internal/Scalars/AdaptiveFloat.lean`)

Integer matrices, compared through `evalRat` with the determinant at `ℚ`. -/

section DetTests

open NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor

private def entry (i j : ℕ) : ℤ := ((i * 3 + j * 5 + i * j) % 7 : ℕ) - 2 + if i == j then 3 else 0

#guard
  let A : (AdaptiveFloat Float)^⟦2, 2⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float)
  let B : ℚ^⟦2, 2⟧ := ⊞ i j => (entry i j : ℚ)
  A.det.evalRat == B.det && A.det.isNonoverlapping

#guard
  let A : (AdaptiveFloat Float)^⟦3, 3⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float)
  let B : ℚ^⟦3, 3⟧ := ⊞ i j => (entry i j : ℚ)
  A.det.evalRat == B.det && A.det.isNonoverlapping

#guard
  let A : (AdaptiveFloat Float)^⟦3, 3⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float)
  let B : ℚ^⟦3, 3⟧ := ⊞ i j => (entry i j : ℚ)
  A.perm.evalRat == B.perm

-- `perm` at `h(2, 2)`, `h(4, 4)`, `Float32`, and dyadic entries with a nonzero error term
#guard
  let A : (AdaptiveFloat Float)^⟦2, 2⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float)
  let B : ℚ^⟦2, 2⟧ := ⊞ i j => (entry i j : ℚ)
  A.perm.evalRat == B.perm && A.perm.isNonoverlapping

#guard
  let A : (AdaptiveFloat Float)^⟦4, 4⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float)
  let B : ℚ^⟦4, 4⟧ := ⊞ i j => (entry i j : ℚ)
  A.perm.evalRat == B.perm && A.perm.isNonoverlapping

#guard
  let A : (AdaptiveFloat Float32)^⟦3, 3⟧ := ⊞ i j => AdaptiveFloat.ofFloat (entry i j : Float32)
  let B : ℚ^⟦3, 3⟧ := ⊞ i j => (entry i j : ℚ)
  A.perm.evalRat == B.perm && A.perm.isNonoverlapping

#guard
  let A : (AdaptiveFloat Float)^⟦3, 3⟧ :=
    ⊞ i j => AdaptiveFloat.ofFloat ((entry i j : Float) / 1024 + 0.1)
  let B : ℚ^⟦3, 3⟧ :=
    ⊞ i j => IEEEBinary.toRat ((entry i j : Float) / 1024 + 0.1)
  A.perm.evalRat == B.perm && A.perm.isNonoverlapping && 1 < A.perm.size

end DetTests

end NumLean.Tests.AdaptiveFloat
