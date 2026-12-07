/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Scalar.ROpsLemmas
/-!
# Valid inputs of the exact scalar

Tier 2: statements about the type `AdaptiveFloat F` of `NumLean/Scalar/AdaptiveFloat.lean`.

An `InputRange` is a grid exponent `g` and a magnitude exponent `U`. An input float `x` is valid for
it (`ValidInput`) when it is finite, `|x| ≤ 2 ^ U` and `x` is a multiple of `2 ^ g`. A valid input
is `AdaptiveFloat.Within U g` as an adaptive float (`within_ofFloat_of_validInput`), which is the
hypothesis of the graded exactness theorems.

* `InputRange.isValidInput r x`: the check in exact rational arithmetic (`isValidInput_iff`). Slow
  (`IEEEBinary.toRat`, a rational division): for validation and cold paths, like
  `AdaptiveFloat.isNonoverlapping`.
* `SupportsDegree r F k`: the side conditions of the exact determinant of an `k × k` matrix of
  valid inputs, decidable (`supportsDegree_iff`); `detMagExp` and `detSize` and the lemmas the
  determinant proof uses. The magnitude exponent of the result is `detMagExp k = k U + k² - 1`, the grid
  is `k g`, and there are at most `detSize k = k (U - g) + k²` components. This grading is for
  determinant shapes only. At `Float64`, `g = -190`, `U = 190` supports `k ≤ 5` and not `k = 6`
  (`Tests/Scalar/AdaptiveFloat.lean`).
* `validInput_zero`, `validInput_of_two_zpow_le_abs`: every normal float with
  `2 ^ (g + p - 1) ≤ |x| ≤ 2 ^ U`, and zero, is valid (at `Float64`, `g = -190`, `U = 190`: every
  float with `2 ^ (-138) ≤ |x| ≤ 2 ^ 190`).
-/

@[expose] public section

namespace NumLean

open IEEEBinary

/-- The range of the inputs of the exact scalar: they are multiples of `2 ^ gridExp` of magnitude
at most `2 ^ magExp`. -/
structure InputRange where
  /-- the inputs are multiples of `2 ^ gridExp` -/
  gridExp : ℤ
  /-- the inputs have magnitude at most `2 ^ magExp` -/
  magExp : ℤ
  deriving DecidableEq, Repr

namespace InputRange

variable {F : Type} [ROps F] [IEEEBinary F]

/-- `x` is a valid input for `r`: finite, of magnitude at most `2 ^ r.magExp`, and a multiple of
`2 ^ r.gridExp`. -/
def ValidInput (r : InputRange) (x : F) : Prop :=
  ROps.IsFinite x ∧ |toReal x| ≤ 2 ^ r.magExp ∧ Rounding.OnGrid r.gridExp (toReal x)

/-- The check of `ValidInput` on the exact rational value of `x`. Slow (`IEEEBinary.toRat` and a
rational division): for validation and cold paths, never for a hot loop. -/
def isValidInput (r : InputRange) (x : F) : Bool :=
  ROps.isFinite x && decide (|IEEEBinary.toRat x| ≤ 2 ^ r.magExp) &&
    decide ((IEEEBinary.toRat x / 2 ^ r.gridExp).den = 1)

theorem Lemmas.isValidInput_iff {r : InputRange} {x : F} : r.isValidInput x = true ↔ r.ValidInput x := by
  unfold isValidInput ValidInput
  simp only [Bool.and_eq_true, decide_eq_true_eq, ROps.isFinite_eq_true_iff, and_assoc]
  refine and_congr_right fun hfin => ?_
  have hx : toReal x = ((IEEEBinary.toRat x : ℚ) : ℝ) := (IEEEBinary.cast_toRat x).symm
  rw [hx, Rounding.onGrid_cast_iff]
  refine and_congr_left fun _ => ?_
  rw [← Rat.cast_abs, ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

open NumLean.InputRange.Lemmas

theorem Lemmas.validInput_zero {r : InputRange} : r.ValidInput (0 : F) :=
  ⟨isFinite_zero, by rw [toReal_zero, abs_zero]; positivity, by
    rw [toReal_zero]; exact Rounding.OnGrid.zero⟩

/-- A float of magnitude between `2 ^ (g + p - 1)` and `2 ^ U` is valid: a float of magnitude at
least `2 ^ E` is a multiple of `2 ^ (E + 1 - p)`. At `Float64` with `g = -190`, `U = 190` these are
the floats with `2 ^ (-138) ≤ |x| ≤ 2 ^ 190`. -/
theorem Lemmas.validInput_of_two_zpow_le_abs {r : InputRange} {x : F} (hx : ROps.IsFinite x)
    (hlo : (2 : ℝ) ^ (r.gridExp + precision F - 1) ≤ |toReal x|) (hhi : |toReal x| ≤ 2 ^ r.magExp) :
    r.ValidInput x := by
  refine ⟨hx, hhi, ?_⟩
  obtain ⟨K, hK⟩ := (isBinaryFloat_toReal x).exists_eq_int_mul_of_le_abs hlo
  refine ⟨K, ?_⟩
  rw [hK]
  congr 2
  ring

/-- The magnitude exponent of a determinant of degree `k` of valid inputs: `k U + k² - 1`, with
`U = r.magExp`. It is the grading of the Laplace expansion of a `k × k` determinant under the
left-folded alternating sum: the minor of degree `k - 1` has exponent `U_{k-1}`, the product with an
entry has `U + U_{k-1} + 1`, and the sum of `k` terms adds `2 (k - 1)` (`detMagExp_succ`).

This formula holds for determinant shapes only. Another expression tree (an `orient3` predicate on
constructed points, say) grades itself: the exponents of `sum` and `mul` (`sum_spec`, `mul_spec`)
compose along its own shape. -/
def detMagExp (r : InputRange) (k : ℕ) : ℤ := k * r.magExp + k ^ 2 - 1

/-- The bound on the number of components of a determinant of degree `k` of valid inputs: a value
`Within (r.detMagExp k) (k * r.gridExp)` has at most `k (U - g) + k²` components
(`size_le_detSize`). -/
def detSize (r : InputRange) (k : ℕ) : ℕ := (k * (r.magExp - r.gridExp) + k ^ 2).toNat

/-- **The determinant of degree `k` of valid inputs is exact** under these conditions: the inputs
have a nonnegative magnitude exponent and a nonpositive grid exponent, every product of `k` entries
is above the exact range (`ProductExact`), the magnitude `2 ^ (k U + k² - 1)` fits (`FitsMargin`),
and every operation of the Laplace recursion stays within the budget of `grow` calls
(`GrowBudget`, for the largest value, of `detSize` components).

The exponent `k U + k² - 1` (`detMagExp`) is the grading of the Laplace expansion of a `k × k`
determinant under the left-folded alternating sum. It holds for determinant shapes only: another
expression tree grades itself, with the exponents of `sum_spec` and `mul_spec` along its shape. -/
structure SupportsDegree (r : InputRange) (F : Type) [ROps F] [IEEEBinary F] (k : ℕ) : Prop where
  /-- the inputs may be large -/
  mag_nonneg : 0 ≤ r.magExp
  /-- the inputs may be small: the grid is at most `1` -/
  grid_nonpos : r.gridExp ≤ 0
  /-- a product of `k` entries on the grid `2 ^ (k g)` is above `exactProductBound F` -/
  productExact : AdaptiveFloat.ProductExact F (k * r.gridExp)
  /-- the magnitude exponent of the determinant fits -/
  fitsMargin : AdaptiveFloat.FitsMargin F (r.detMagExp k)
  /-- the largest value of the recursion is within the budget of `grow` calls -/
  growBudget : AdaptiveFloat.GrowBudget F (4 * r.detSize k ^ 2 + 1)

theorem Lemmas.supportsDegree_iff {r : InputRange} {k : ℕ} :
    r.SupportsDegree F k ↔
      0 ≤ r.magExp ∧ r.gridExp ≤ 0 ∧ AdaptiveFloat.ProductExact F (k * r.gridExp) ∧
        AdaptiveFloat.FitsMargin F (r.detMagExp k) ∧
        AdaptiveFloat.GrowBudget F (4 * r.detSize k ^ 2 + 1) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance {r : InputRange} {k : ℕ} : Decidable (r.SupportsDegree F k) :=
  decidable_of_iff _ supportsDegree_iff.symm

theorem Lemmas.detMagExp_one (r : InputRange) : r.detMagExp 1 = r.magExp := by
  simp [detMagExp]

theorem Lemmas.detMagExp_succ (r : InputRange) (k : ℕ) :
    r.detMagExp (k + 1) = r.magExp + r.detMagExp k + 1 + 2 * k := by
  unfold detMagExp
  push_cast
  ring

theorem Lemmas.detMagExp_mono {r : InputRange} {k k' : ℕ} (hU : 0 ≤ r.magExp) (h : k ≤ k') :
    r.detMagExp k ≤ r.detMagExp k' := by
  unfold detMagExp
  have h' : (k : ℤ) ≤ k' := by exact_mod_cast h
  have hk : (0 : ℤ) ≤ k := by positivity
  nlinarith

theorem Lemmas.detSize_mono {r : InputRange} {k k' : ℕ} (hU : 0 ≤ r.magExp) (hg : r.gridExp ≤ 0)
    (h : k ≤ k') : r.detSize k ≤ r.detSize k' := by
  unfold detSize
  have h' : (k : ℤ) ≤ k' := by exact_mod_cast h
  have hk : (0 : ℤ) ≤ k := by positivity
  have hd : 0 ≤ r.magExp - r.gridExp := by linarith
  apply Int.toNat_le_toNat
  nlinarith

theorem SupportsDegree.pred {r : InputRange} {k : ℕ} (h : r.SupportsDegree F (k + 1)) :
    r.SupportsDegree F k := by
  have hsz : r.detSize k ≤ r.detSize (k + 1) :=
    detSize_mono h.mag_nonneg h.grid_nonpos (Nat.le_succ k)
  refine ⟨h.mag_nonneg, h.grid_nonpos, ?_, ?_, ?_⟩
  · refine h.productExact.mono ?_
    have := h.grid_nonpos
    push_cast
    nlinarith
  · exact h.fitsMargin.mono (detMagExp_mono h.mag_nonneg (Nat.le_succ k))
  · refine h.growBudget.mono ?_
    have := Nat.pow_le_pow_left hsz 2
    omega

/-- A value `Within (detMagExp k) (k g)` has at most `detSize k` components. -/
theorem Lemmas.size_le_detSize {n : ℕ} [ByteRepr F n] [NeZero n] {r : InputRange} {k : ℕ}
    {e : AdaptiveFloat F}
    (h : AdaptiveFloat.Within (r.detMagExp k) (k * r.gridExp) e) : e.size ≤ r.detSize k := by
  have hs := h.size_le
  have h1 : r.detMagExp k - (k : ℤ) * r.gridExp + 1 = k * (r.magExp - r.gridExp) + k ^ 2 := by
    unfold detMagExp; ring
  rw [h1] at hs
  exact hs

end InputRange

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- A valid input is `Within r.magExp r.gridExp` as an adaptive float. -/
theorem Lemmas.within_ofFloat_of_validInput {r : InputRange} {x : F} (h : r.ValidInput x) :
    Within r.magExp r.gridExp (ofFloat x) :=
  within_ofFloat h.1 h.2.1 h.2.2

open NumLean.AdaptiveFloat.Lemmas

end AdaptiveFloat

end NumLean
