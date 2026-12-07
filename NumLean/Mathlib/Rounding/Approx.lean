/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.SumOrders
@[expose] public section

/-!
# Composing error bounds

Error propagation through one more rounded operation when an operand is already approximate,
and the two roundings of a complex product part.
-/

namespace NumLean.Rounding


variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- **One rounded operation on approximate operands.** If the computed result `c` is within the
relative error `u` (plus `η`) of the exact result `w` of the operation on the computed operands,
and `w` is within `D` of the exact result `y` on the approximated operands, then
`|c - y| ≤ (1 + u) D + u |y| + η`. -/
theorem abs_sub_le_of_rounded {u η c w y D : ℝ} (hu : 0 ≤ u) (hc : |c - w| ≤ u * |w| + η)
    (hw : |w - y| ≤ D) : |c - y| ≤ (1 + u) * D + u * |y| + η := by
  have h1 : |w| ≤ |y| + D := by
    have := abs_add_le (w - y) y
    rw [sub_add_cancel] at this
    linarith
  have h2 : |c - y| ≤ |c - w| + |w - y| := abs_sub_le _ _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hu]

/-- `â + b` with `|â - x| ≤ E`. -/
theorem add_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (a + b)) :
    |toReal (a + b) - (x + toReal b)| ≤ (1 + u) * E + u * |x + toReal b| := by
  have := abs_sub_le_of_rounded (η := 0) hR.u_nonneg (by simpa using hR.add_error_le h)
    (D := E) (y := x + toReal b) (by rwa [add_sub_add_right_eq_sub])
  linarith

/-- `â + b̂` with `|â - x| ≤ E` and `|b̂ - y| ≤ F`. -/
theorem add_error_le_of_approx_both (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x y E F : ℝ} (ha : |toReal a - x| ≤ E) (hb : |toReal b - y| ≤ F)
    (h : IsFinite (a + b)) :
    |toReal (a + b) - (x + y)| ≤ (1 + u) * (E + F) + u * |x + y| := by
  have := abs_sub_le_of_rounded (η := 0) hR.u_nonneg (by simpa using hR.add_error_le h)
    (D := E + F) (y := x + y) (by
      refine (by rw [show toReal a + toReal b - (x + y) = (toReal a - x) + (toReal b - y) by ring]
                 exact abs_add_le _ _ : _ ≤ |toReal a - x| + |toReal b - y|).trans (add_le_add ha hb))
  linarith

/-- `b + â` with `|â - x| ≤ E`. -/
theorem add_error_le_of_approx_right (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (b + a)) :
    |toReal (b + a) - (toReal b + x)| ≤ (1 + u) * E + u * |toReal b + x| := by
  have := abs_sub_le_of_rounded (η := 0) hR.u_nonneg (by simpa using hR.add_error_le h)
    (D := E) (y := toReal b + x) (by rwa [add_sub_add_left_eq_sub])
  linarith

/-- `â * b` with `|â - x| ≤ E`. -/
theorem mul_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (a * b)) :
    |toReal (a * b) - x * toReal b| ≤ (1 + u) * |toReal b| * E + u * |x * toReal b| + η := by
  have := abs_sub_le_of_rounded hR.u_nonneg (hR.mul_error_le h) (D := |toReal b| * E)
    (y := x * toReal b)
    (by rw [← sub_mul, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  linarith

/-- `b * â` with `|â - x| ≤ E`. -/
theorem mul_error_le_of_approx_right (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (b * a)) :
    |toReal (b * a) - toReal b * x| ≤ (1 + u) * |toReal b| * E + u * |toReal b * x| + η := by
  have := abs_sub_le_of_rounded hR.u_nonneg (hR.mul_error_le h) (D := |toReal b| * E)
    (y := toReal b * x)
    (by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  linarith

/-- One more `α * â + β * y` step on an approximate `â`. -/
theorem affine_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {α β a y : R} {x E : ℝ} (ha : |toReal a - x| ≤ E)
    (hfin : IsFinite (α * a + β * y)) :
    |toReal (α * a + β * y) - (toReal α * x + toReal β * toReal y)|
      ≤ (1 + u) ^ 2 * |toReal α| * E
        + ((1 + u) ^ 2 - 1) * (|toReal α * x| + |toReal β * toReal y|) + 2 * (1 + u) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  obtain ⟨hp, hq⟩ := hR.isFinite_add hfin
  have ep := mul_error_le_of_approx_right hR ha hp
  have eq := hR.mul_error_le hq
  -- p + q with both approximate
  have hr := hR.add_error_le hfin
  set p := toReal (α * a); set q := toReal (β * y)
  set A := toReal α * x; set B := toReal β * toReal y
  have hpq : |p + q| ≤ |A| + |B| + ((1 + u) * |toReal α| * E + u * |A| + η)
      + (u * |B| + η) := by
    have := abs_add_le (p - A) (q - B); have := abs_add_le (p - A + (q - B)) (A + B)
    have := abs_add_le A B
    rw [show p - A + (q - B) + (A + B) = p + q by ring] at *
    linarith
  have htot : |toReal (α * a + β * y) - (A + B)|
      ≤ |toReal (α * a + β * y) - (p + q)| + |p - A| + |q - B| := by
    have := abs_add_le (toReal (α * a + β * y) - (p + q)) ((p - A) + (q - B))
    have := abs_add_le (p - A) (q - B)
    rw [show toReal (α * a + β * y) - (p + q) + (p - A + (q - B))
      = toReal (α * a + β * y) - (A + B) by ring] at *
    linarith
  have hA : |A| ≤ |A| := le_rfl
  have : u * |p + q| ≤ u * (|A| + |B| + ((1 + u) * |toReal α| * E + u * |A| + η)
      + (u * |B| + η)) := mul_le_mul_of_nonneg_left hpq hu
  nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg (toReal α), mul_nonneg (abs_nonneg (toReal α)) hE]

/-- **Two rounded products, then a rounded sum or difference** (`σ = -1` or `1`): if `F` and `G`
approximate `A` and `B` as rounded products, and `c` approximates `F + σ G` with relative error
`u`, then `|c - (A + σ B)| ≤ γ₂ (|A| + |B|) + 2 (1 + u) η`. -/
theorem abs_sub_le_of_rounded_products {u η c F G A B σ : ℝ} (hu : 0 ≤ u) (hσ : |σ| = 1)
    (hu2 : GammaValid u 2) (hF : |F - A| ≤ u * |A| + η) (hG : |G - B| ≤ u * |B| + η)
    (hc : |c - (F + σ * G)| ≤ u * |F + σ * G|) :
    |c - (A + σ * B)| ≤ gamma u 2 * (|A| + |B|) + 2 * (1 + u) * η := by
  have hγ := one_add_pow_sub_one_le_gamma hu hu2
  have hG' : |σ * (G - B)| ≤ u * |B| + η := by rw [abs_mul, hσ, one_mul]; exact hG
  have hσB : |σ * B| = |B| := by rw [abs_mul, hσ, one_mul]
  have t1 : |F + σ * G| ≤ |A| + |B| + (u * |A| + η) + (u * |B| + η) := by
    have e : F + σ * G = (F - A) + σ * (G - B) + (A + σ * B) := by ring
    have h1 := abs_add_le ((F - A) + σ * (G - B)) (A + σ * B)
    have h2 := abs_add_le (F - A) (σ * (G - B))
    have h3 := abs_add_le A (σ * B)
    rw [← e] at h1
    linarith
  have t2 : |c - (A + σ * B)| ≤ u * |F + σ * G| + (u * |A| + η) + (u * |B| + η) := by
    have e : c - (A + σ * B) = (c - (F + σ * G)) + ((F - A) + σ * (G - B)) := by ring
    have h1 := abs_add_le (c - (F + σ * G)) ((F - A) + σ * (G - B))
    have h2 := abs_add_le (F - A) (σ * (G - B))
    rw [← e] at h1
    linarith
  have t3 : u * |F + σ * G| ≤ u * (|A| + |B| + (u * |A| + η) + (u * |B| + η)) :=
    mul_le_mul_of_nonneg_left t1 hu
  have c1 : ((1 + u) ^ 2 - 1) * (|A| + |B|) ≤ gamma u 2 * (|A| + |B|) :=
    mul_le_mul_of_nonneg_right hγ (by positivity)
  nlinarith [abs_nonneg A, abs_nonneg B]

/-- `fl(fl(pq) - fl(rs))` (the real part of a complex product): error at most
`γ₂ (|pq| + |rs|) + 2 (1 + u) η`. -/
theorem IsRoundingModel.mul_sub_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {p q r s : R} (h : IsFinite (p * q - r * s)) (hu2 : GammaValid u 2) :
    |toReal (p * q - r * s) - (toReal p * toReal q - toReal r * toReal s)|
      ≤ gamma u 2 * (|toReal p * toReal q| + |toReal r * toReal s|) + 2 * (1 + u) * η := by
  obtain ⟨h1, h2⟩ := hR.isFinite_sub h
  have := abs_sub_le_of_rounded_products (σ := -1) hR.u_nonneg (by simp) hu2
    (hR.mul_error_le h1) (hR.mul_error_le h2)
    (by simpa [sub_eq_add_neg] using hR.sub_error_le h)
  simpa [sub_eq_add_neg] using this

/-- `fl(fl(pq) + fl(rs))` (the imaginary part of a complex product): error at most
`γ₂ (|pq| + |rs|) + 2 (1 + u) η`. -/
theorem IsRoundingModel.mul_add_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {p q r s : R} (h : IsFinite (p * q + r * s)) (hu2 : GammaValid u 2) :
    |toReal (p * q + r * s) - (toReal p * toReal q + toReal r * toReal s)|
      ≤ gamma u 2 * (|toReal p * toReal q| + |toReal r * toReal s|) + 2 * (1 + u) * η := by
  obtain ⟨h1, h2⟩ := hR.isFinite_add h
  have := abs_sub_le_of_rounded_products (σ := 1) hR.u_nonneg (by simp) hu2
    (hR.mul_error_le h1) (hR.mul_error_le h2) (by simpa using hR.add_error_le h)
  simpa using this

end NumLean.Rounding
