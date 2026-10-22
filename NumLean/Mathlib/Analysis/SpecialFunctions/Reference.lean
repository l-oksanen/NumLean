module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
@[expose] public section

/-!
# Reference real functions

Total real (or complex) functions that Mathlib does not provide and that the laws of
`LawfulROps`/`LawfulRCOps` prescribe: `realAtan2` (the angle of `(x, y)` in `(-π, π]`), `realCbrt`
(the odd cube root), `realRound` (halves away from zero, unlike Mathlib's `round`) and
`complexSqrt` (the principal square root `z ^ (1/2)`).
-/

namespace NumLean

/-- The principal complex square root `z ^ (1/2)` (`Complex.cpow`, branch cut along the negative
real axis, `re ≥ 0`). It is the value that `LawfulRCOps.csqrt_eq_ofComplex` prescribes; Mathlib has
no `Complex.sqrt`. -/
noncomputable def complexSqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

/-- The angle of the point `(x, y)` in `(-π, π]` by case analysis (`atan2 y x`, `y` first), with
`realAtan2 0 0 = 0`. It is the value that `LawfulROps.atan2_eq_ofReal` prescribes; there are no
signed zeros in `ℝ`, so the `atan2 (±0) (-0)` corner cases of C do not exist at the model level. -/
noncomputable def realAtan2 (y x : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then (if 0 ≤ y then Real.arctan (y / x) + Real.pi else Real.arctan (y / x) - Real.pi)
  else if 0 < y then Real.pi / 2
  else if y < 0 then -(Real.pi / 2)
  else 0

/-- The real cube root, odd and total: `realCbrt x = sign x * |x| ^ (1/3)` (`Real.rpow` alone is
not the cube root for negative arguments). It is the value that `LawfulROps.cbrt_eq_ofReal`
prescribes; Mathlib has no `Real.cbrt`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if x < 0 then -((-x) ^ (1 / 3 : ℝ)) else x ^ (1 / 3 : ℝ)

/-- Round to the nearest integer, halves away from zero (C's `round`): `⌊x + 1/2⌋` for `x ≥ 0` and
`-⌊-x + 1/2⌋` for `x < 0`. It is the value that `LawfulROps.toReal_round` prescribes. Mathlib's
`round` rounds halves up instead (`round (-5/2 : ℝ) = -2`, while `realRound (-5/2) = -3`). -/
noncomputable def realRound (x : ℝ) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋

theorem realRound_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realRound x = ⌊x + 1 / 2⌋ := by
  simp [realRound, hx]

theorem realRound_of_neg {x : ℝ} (hx : x < 0) : realRound x = -⌊-x + 1 / 2⌋ := by
  simp [realRound, hx.not_ge]

/-- Rounding halves away from zero is odd. -/
theorem realRound_neg (x : ℝ) : realRound (-x) = -realRound x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [realRound_of_nonneg (by linarith : 0 ≤ -x), realRound_of_neg h]; simp
  · subst h
    have : ⌊(2⁻¹ : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    simp [realRound, this]
  · rw [realRound_of_neg (by linarith : -x < 0), realRound_of_nonneg h.le, neg_neg]

namespace realAtan2

theorem of_pos {y x : ℝ} (hx : 0 < x) : realAtan2 y x = Real.arctan (y / x) := by
  simp [realAtan2, hx]

theorem of_neg_of_nonneg {y x : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    realAtan2 y x = Real.arctan (y / x) + Real.pi := by
  simp [realAtan2, hx, hx.not_gt, hy]

theorem of_neg_of_neg {y x : ℝ} (hx : x < 0) (hy : y < 0) :
    realAtan2 y x = Real.arctan (y / x) - Real.pi := by
  simp [realAtan2, hx, hx.not_gt, hy.not_ge]

end realAtan2

namespace complexSqrt

theorem zero : complexSqrt 0 = 0 := by
  simp [complexSqrt]

theorem mul_self (z : ℂ) : complexSqrt z * complexSqrt z = z := by
  by_cases hz : z = 0
  · simp [hz, zero]
  · rw [complexSqrt, ← Complex.cpow_add _ _ hz]
    norm_num

theorem ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : complexSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [complexSqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

end complexSqrt

namespace realCbrt

theorem of_nonneg {x : ℝ} (hx : 0 ≤ x) : realCbrt x = x ^ (1 / 3 : ℝ) := by
  simp [realCbrt, hx.not_gt]

theorem of_neg {x : ℝ} (hx : x < 0) : realCbrt x = -((-x) ^ (1 / 3 : ℝ)) := by
  simp [realCbrt, hx]

theorem pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  have h : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := fun y hy => by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  by_cases hx : x < 0
  · rw [of_neg hx, neg_pow, h _ (by linarith)]
    ring
  · exact (of_nonneg (not_lt.mp hx)).symm ▸ h x (not_lt.mp hx)

theorem pow_three_cbrt (x : ℝ) : realCbrt (x ^ 3) = x := by
  have h : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (1 / 3 : ℝ) = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  by_cases hx : x < 0
  · have : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
    rw [of_neg this, ← Odd.neg_pow (by decide), h (-x) (by linarith), neg_neg]
  · have hx' := not_lt.mp hx
    rw [of_nonneg (pow_nonneg hx' 3), h x hx']

end realCbrt

end NumLean
