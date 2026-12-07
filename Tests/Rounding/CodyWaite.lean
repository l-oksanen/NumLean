/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.ErrorFree
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Rounding.Instances
public meta import NumLean.Rounding.ErrorFree
public meta import NumLean.Rounding.Internal.IEEE.OfBits
public meta import NumLean.Rounding.Instances

/-!
# Worked example: Cody–Waite reduction `x - k·L` with TwoProduct

The first step of `exp x`: write `x = k ln 2 + r` with `k` an integer and `|r| ≤ ln 2 / 2`. With
`L` the float nearest `ln 2`, the product `k L` has up to 53 + 11 significant bits, so `x - k * L`
loses the low bits of the product (it is not exact), and this error is of the size of the whole
approximation error of `exp`. The classical remedy splits `ln 2` in several pieces with trailing
zeros; with an FMA it is enough to take the error of the product as a second term.

This file shows how a kernel uses the exactness toolkit:

* `reduce` is generic in `[ROps F] [IEEEBinary F]` and uses `IEEEBinary.twoProd`. It is `@[inline]`
  because it returns a pair (a pair of floats returned from a
  non-inlined generic function is boxed).
* `reduce_spec` is proved by composing the `_spec` theorems of the layer: `twoProd_spec` for the
  product, `sterbenz` (or its grid lemma, for a negative product) for the subtraction. Its
  hypotheses are on `toReal` values and finiteness (no lemmas about float arithmetic): no overflow and no underflow of
  `k L`, and `x` within a factor `4/3` of `k L` in the sense of `hclose`.
* The `#guard`s instantiate it at `Float` and check, in exact rational arithmetic read off the
  bits (`NumLean.bitsValue64`; its meaning is `Float64.Lemmas.toReal_ofBits`), the hypotheses and the
  conclusion on pseudo-random rows and on rows next to the ties `(m + 1/2) ln 2`, and that the naive
  `x - k * L` is not exact.
-/

@[expose] public section

namespace NumLean.Tests.CodyWaite

open NumLean NumLean.IEEEBinary

section Generic

variable {F : Type} [ROps F] [IEEEBinary F]

/-- Cody–Waite reduction, high part. `L` is the float nearest `ln 2` and `k` an integer-valued float
near `x / ln 2` (in practice `roundToIntMagic (x * invLn2)`). The pair is the reduced argument
`x - k·L` exactly, as an unevaluated sum. The low part of `ln 2`, `k·L_lo`, is subtracted afterwards,
with an error, e.g. by an `fma`. -/
@[inline] def reduce (x k L : F) : F × F :=
  let pe := IEEEBinary.twoProd k L
  (x - pe.1, -pe.2)

/-- The rounded product is within a quarter of the exact one: `u ≤ 1/4`. -/
theorem unitRoundoff_le_quarter : unitRoundoff F ≤ 1 / 4 := by
  have h2 := two_le_precision F
  rw [unitRoundoff_eq_zpow]
  calc (2 : ℝ) ^ (-(precision F : ℤ)) ≤ 2 ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- The subtraction `x - p` is exact when `p / 2 ≤ x ≤ 2 p` (Sterbenz) or when the same holds for
`-x`, `-p`: the case `p < 0`, from the grid lemma. -/
theorem sub_exact_of_half_le {x p : F} (hx : ROps.IsFinite x) (hp : ROps.IsFinite p)
    (h1 : toReal p / 2 ≤ toReal x ∧ toReal x ≤ 2 * toReal p ∨
      2 * toReal p ≤ toReal x ∧ toReal x ≤ toReal p / 2) :
    ROps.IsFinite (x - p) ∧ toReal (x - p) = toReal x - toReal p := by
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sterbenz hx hp h1 h2
  · have hg := (isBinaryFloat_toReal x).neg.sub_of_sterbenz (isBinaryFloat_toReal p).neg
      (by linarith) (by linarith)
    have hg' : Rounding.IsBinaryFloat (precision F) (emin F) (toReal x - toReal p) := by
      have := hg.neg
      convert this using 1; ring
    have hxm := abs_toReal_le_maxFinite x
    have hpm := abs_toReal_le_maxFinite p
    refine toReal_sub_of_isBinaryFloat hx hp hg' ?_
    have hp0 : toReal p ≤ 0 := by linarith
    have hx0 : toReal x ≤ 0 := by linarith
    rw [abs_of_nonpos hp0] at hpm
    rw [abs_of_nonpos hx0] at hxm
    rw [abs_le]; constructor <;> linarith

/-- **`reduce` is exact.** For finite `x`, `k`, `L` with no overflow and no underflow of the product
`k L` and `x` close to it (`|x - k L| ≤ |k L| / 3`, which is the case when `|k| ≥ 2`, `k` is the
nearest integer to `x / L` and `L` is `ln 2` up to rounding), the pair `(r, ρ) = reduce x k L` is
finite and `r + ρ = x - k L` exactly. -/
theorem reduce_spec {x k L : F} (hx : ROps.IsFinite x) (hk : ROps.IsFinite k)
    (hL : ROps.IsFinite L) (hover : |toReal k * toReal L| ≤ maxFinite F)
    (hunder : toReal k * toReal L = 0 ∨ exactProductBound F ≤ |toReal k * toReal L|)
    (hclose : |toReal x - toReal k * toReal L| ≤ |toReal k * toReal L| / 3) :
    let r := (reduce x k L).1
    let ρ := (reduce x k L).2
    ROps.IsFinite r ∧ ROps.IsFinite ρ ∧ toReal r + toReal ρ = toReal x - toReal k * toReal L := by
  intro r ρ
  obtain ⟨hpf, hef, hsum, herr⟩ := twoProd_spec hk hL hover hunder
  have hu := unitRoundoff_le_quarter (F := F)
  have hu0 : 0 ≤ unitRoundoff F := by rw [unitRoundoff_eq_zpow]; positivity
  set q := toReal k * toReal L with hq
  set p := toReal (twoProd k L).1 with hpdef
  set e := toReal (twoProd k L).2 with hedef
  have hab : |e| ≤ |p| / 4 := herr.trans (by nlinarith [abs_nonneg p])
  have hr : ROps.IsFinite (x - (twoProd k L).1) ∧
      toReal (x - (twoProd k L).1) = toReal x - p := by
    apply sub_exact_of_half_le hx hpf
    rw [abs_le] at hab
    rcases le_total 0 p with hp | hp
    · have hq0 : 0 ≤ q := by rw [abs_of_nonneg hp] at hab; linarith [hab.1, hab.2]
      rw [abs_of_nonneg hq0, abs_le] at hclose
      rw [abs_of_nonneg hp] at hab
      left; constructor <;> linarith [hclose.1, hclose.2, hab.1, hab.2]
    · have hq0 : q ≤ 0 := by rw [abs_of_nonpos hp] at hab; linarith [hab.1, hab.2]
      rw [abs_of_nonpos hq0, abs_le] at hclose
      rw [abs_of_nonpos hp] at hab
      right; constructor <;> linarith [hclose.1, hclose.2, hab.1, hab.2]
  obtain ⟨hrf, hrv⟩ := hr
  refine ⟨hrf, isFinite_neg.2 hef, ?_⟩
  show toReal (x - (twoProd k L).1) + toReal (-(twoProd k L).2) = _
  rw [hrv, toReal_neg hef]
  linarith

end Generic

/-! ### The instance at `Float` -/

/-- The `Float` nearest `ln 2`, `0x3FE62E42FEFA39EF`. -/
def ln2Hi : Float := Float.ofBits 0x3FE62E42FEFA39EF

/-- The `Float` nearest `1 / ln 2`, `0x3FF71547652B82FE`. -/
def invLn2 : Float := Float.ofBits 0x3FF71547652B82FE

/-- The integer `k` (as a float) and the reduced argument `x - k·ln2Hi` as a pair. -/
def reduceF (x : Float) : Float × Float × Float :=
  let k := IEEEBinary.roundToIntMagic (x * invLn2)
  (k, reduce x k ln2Hi)

/-! ### Checks in exact rational arithmetic, read off the bits -/

def rat (x : Float) : Rat := bitsValue64 x.toBits

def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

/-- `maxFinite` of `Float`, `(2^53 - 1) · 2^971`. -/
def maxFiniteQ : Rat := (2 ^ 53 - 1) * 2 ^ 971

/-- `exactProductBound` of `Float`, `2^(emin + 2p - 1) = 2⁻⁹⁶⁹`. -/
def exactProductBoundQ : Rat := 1 / 2 ^ 969

/-- The hypotheses of `reduce_spec` for `x`, `k`, `L = ln2Hi`, on the exact values. -/
def hypsOk (x k : Float) : Bool :=
  let q := rat k * rat ln2Hi
  x.isFinite && k.isFinite && ln2Hi.isFinite && ratAbs q ≤ maxFiniteQ &&
    (q == 0 || exactProductBoundQ ≤ ratAbs q) && ratAbs (rat x - q) ≤ ratAbs q / 3

/-- The conclusion of `reduce_spec`: `r`, `ρ` finite and `r + ρ = x - k L`. -/
def identityOk (x k : Float) : Bool :=
  let (r, ρ) := reduce x k ln2Hi
  r.isFinite && ρ.isFinite && rat r + rat ρ == rat x - rat k * rat ln2Hi

/-- `|k| ≥ 2`, where the margin of `hclose` covers the rounding of `k`. -/
def bigK (k : Float) : Bool := 2 ≤ ratAbs (rat k)

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- `1024` pseudo-random arguments in `[-700, 700]`. -/
def randomRows : List Float :=
  (List.range 1024).map fun i =>
    ((sample i >>> 11).toFloat / 9007199254740992.0 * 2.0 - 1.0) * 700.0

/-- Arguments next to the ties `(m + 1/2) ln 2` (where `k` changes), for `|x| < 700`: the nearest
float and its two neighbours in each direction. -/
def edgeRows : List Float :=
  (List.range 2018).flatMap fun j =>
    let x := (Float.ofInt ((j : Int) - 1009) + 0.5) * ln2Hi
    [x, Float.ofBits (x.toBits + 1), Float.ofBits (x.toBits - 1), Float.ofBits (x.toBits + 2),
      Float.ofBits (x.toBits - 2)]

def rows : List Float := randomRows ++ edgeRows

/-- Rows with `|k| ≥ 2`. -/
def bigRows : List Float := rows.filter fun x => bigK (reduceF x).1

-- The identity holds on every row, also when `|k| ≤ 1`, where `reduce_spec` does not apply (but
-- the product `k L` is exact).
#guard rows.all fun x => let (k, _) := reduceF x; identityOk x k

-- The hypotheses of `reduce_spec` hold on every row with `|k| ≥ 2`, and there are many.
#guard bigRows.all fun x => hypsOk x (reduceF x).1
#guard bigRows.length ≥ 10000
#guard randomRows.length = 1024 && edgeRows.length = 10090

/-- The naive `x - k * L` is not exact: the product is rounded. -/
def naiveOk (x : Float) : Bool :=
  let k := (reduceF x).1
  rat (x - k * ln2Hi) == rat x - rat k * rat ln2Hi

#guard bigRows.any fun x => !naiveOk x
#guard (bigRows.filter fun x => !naiveOk x).length ≥ 1000

end NumLean.Tests.CodyWaite
