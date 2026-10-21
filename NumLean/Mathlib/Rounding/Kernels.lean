module

public import NumLean.Mathlib.Rounding.Loop
@[expose] public section

/-!
# Step bounds of the BLAS-like kernels

The elementwise steps of the `TensorRingOps` reference bodies as statements about the rounding
model, ported from the prototype `LeanRounding/BLAS.lean`:

* `IsRoundingModel.add_mul_error_le`: `axpy`, `y + a * x`, error `γ₂ (|a x| + |y|) + (1 + u) η`;
* `IsRoundingModel.add_mul_mul_error_le`: `ger`, `A + α * x * y`, error `γ₃ (…) + …`;
* `affine_foldl_mul_error_le`: the entry `α * (Σ pₐ qₐ) + β * y` of `gemv`/`gemm`, error
  `γ_{N+2} (|α| Σ |pₐ qₐ| + |β y|) + …`.

Pure real analysis, against `IsRoundingModel`.
-/

namespace NumLean.Rounding

variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

theorem abs_sum_map_le_sum_map_abs {β : Type*} (l : List β) (f : β → ℝ) :
    |(l.map f).sum| ≤ (l.map fun a => |f a|).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- `axpy`: `y + a * x` with two roundings. -/
theorem IsRoundingModel.add_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {a x y : R} (hfin : IsFinite (y + a * x)) (hu2 : (2 : ℝ) * u < 1) :
    |toReal (y + a * x) - (toReal y + toReal a * toReal x)|
      ≤ gamma u 2 * (|toReal a * toReal x| + |toReal y|) + (1 + u) * η := by
  have hu := hR.u_nonneg
  have hm := hR.mul_error_le (hR.isFinite_add hfin).2
  have := add_error_le_of_approx_right hR hm hfin
  have hγ := gamma_add_two (k := 0) hu (by simpa using hu2)
  simp only [gamma_zero, add_zero, mul_one, zero_add] at hγ
  set P := |toReal a * toReal x|
  set Q := |toReal y|
  have hP : 0 ≤ P := abs_nonneg _
  have hQ : 0 ≤ Q := abs_nonneg _
  have h1 : |toReal y + toReal a * toReal x| ≤ Q + P := abs_add_le _ _
  have hu' : u ≤ (1 + u) ^ 2 - 1 := by nlinarith
  have c1 : ((1 + u) ^ 2 - 1) * P ≤ gamma u 2 * P := mul_le_mul_of_nonneg_right hγ hP
  have c2 : u * Q ≤ gamma u 2 * Q := mul_le_mul_of_nonneg_right (hu'.trans hγ) hQ
  have c3 : u * |toReal y + toReal a * toReal x| ≤ u * (Q + P) :=
    mul_le_mul_of_nonneg_left h1 hu
  have e : (1 + u) * (u * P + η) + u * (Q + P)
      = ((1 + u) ^ 2 - 1) * P + u * Q + (1 + u) * η := by ring
  refine this.trans ?_
  linarith

/-- `ger`: `A + α * x * y` (that is `A + ((α * x) * y)`) with three roundings. -/
theorem IsRoundingModel.add_mul_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {α x y A : R} (hfin : IsFinite (A + α * x * y)) (hu3 : (3 : ℝ) * u < 1) :
    |toReal (A + α * x * y) - (toReal A + toReal α * toReal x * toReal y)|
      ≤ gamma u 3 * (|toReal α * toReal x * toReal y| + |toReal A|)
        + (1 + u) * ((1 + u) * |toReal y| + 1) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have h2 := (hR.isFinite_add hfin).2
  have e1 := hR.mul_error_le (hR.isFinite_mul h2).1
  have e2 := mul_error_le_of_approx hR e1 h2
  have e3 := add_error_le_of_approx_right hR e2 hfin
  have hγ := gamma_add_two (k := 1) hu (by simpa using hu3)
  have hγ1 : gamma u 1 = u / (1 - u) := by simp [gamma]
  have hu1 : u < 1 / 3 := by linarith
  have hγ1' : u ≤ gamma u 1 := by
    rw [hγ1, le_div_iff₀ (by linarith)]; nlinarith
  set X := toReal α * toReal x
  set Y := toReal y
  set Z := toReal A
  set P := |X * Y|
  have hP : 0 ≤ P := abs_nonneg _
  have hZ : 0 ≤ |Z| := abs_nonneg _
  have hYX : |Y| * |X| = P := by rw [← abs_mul, mul_comm]
  have h3 : |Z + X * Y| ≤ |Z| + P := abs_add_le _ _
  have hc3 : (1 + u) ^ 3 - 1 ≤ gamma u 3 := by
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 2 * (1 + gamma u 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simp only [show (1 : ℕ) + 2 = 3 from rfl] at hγ; linarith
  have hu3' : u ≤ gamma u 3 :=
    hγ1'.trans (gamma_mono hu (by omega) (by simpa using hu3))
  have c1 : ((1 + u) ^ 3 - 1) * P ≤ gamma u 3 * P := mul_le_mul_of_nonneg_right hc3 hP
  have c2 : u * |Z| ≤ gamma u 3 * |Z| := mul_le_mul_of_nonneg_right hu3' hZ
  have c3 : u * |Z + X * Y| ≤ u * (|Z| + P) := mul_le_mul_of_nonneg_left h3 hu
  have e : (1 + u) * ((1 + u) * |Y| * (u * |X| + η) + u * P + η) + u * (|Z| + P)
      = ((1 + u) ^ 3 - 1) * P + u * |Z| + (1 + u) * ((1 + u) * |Y| + 1) * η := by
    rw [← hYX]; ring
  refine e3.trans ?_
  show _ ≤ gamma u 3 * (P + |Z|) + _
  nlinarith

variable {α : Type*} [Zero R]

/-- **`gemv`/`gemm` entry**: `α * (Σ pₐ qₐ) + β * y`, the sum a left-to-right loop from `0`. -/
theorem affine_foldl_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (hzero : toReal (0 : R) = 0)
    (hzero_add : ∀ {a : R}, IsFinite (0 + a) → toReal (0 + a) = toReal a)
    (l : List α) (p q : α → R) (al be y : R)
    (hfin : IsFinite (al * l.foldl (fun acc a => acc + p a * q a) 0 + be * y))
    (hn : ((l.length + 2 : ℕ) : ℝ) * u < 1) :
    |toReal (al * l.foldl (fun acc a => acc + p a * q a) 0 + be * y)
        - (toReal al * (l.map fun a => toReal (p a) * toReal (q a)).sum
          + toReal be * toReal y)|
      ≤ gamma u (l.length + 2) * (|toReal al| * (l.map fun a => |toReal (p a) * toReal (q a)|).sum
          + |toReal be * toReal y|)
        + ((1 + u) ^ 2 * (1 + gamma u (l.length - 1)) * |toReal al| * l.length
          + 2 * (1 + u)) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn0 : (l.length : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
  obtain ⟨hp, -⟩ := hR.isFinite_add hfin
  have hd := foldl_zero_add_mul_error_le hR hzero hzero_add l p q (hR.isFinite_mul hp).2 hn0
  have := affine_error_le_of_approx hR hd hfin
  set S := (l.map fun a => |toReal (p a) * toReal (q a)|).sum with hSdef
  set a := (l.map fun a => toReal (p a) * toReal (q a)).sum with hadef
  have haS : |a| ≤ S := by
    rw [hadef, hSdef]
    exact abs_sum_map_le_sum_map_abs l _
  have hS : 0 ≤ S := le_trans (abs_nonneg _) haS
  have hg2 := gamma_add_two (k := l.length) hu hn
  have hg0 := gamma_nonneg hu hn0
  have hg2' : (1 + u) ^ 2 - 1 ≤ gamma u (l.length + 2) := by nlinarith
  have hαa : |toReal al * a| ≤ |toReal al| * S := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left haS (abs_nonneg _)
  refine this.trans ?_
  set c := |toReal al|
  have hc : 0 ≤ c := abs_nonneg _
  have hB := abs_nonneg (toReal be * toReal y)
  have key : (1 + u) ^ 2 * c * (gamma u l.length * S)
      + ((1 + u) ^ 2 - 1) * (c * S) ≤ gamma u (l.length + 2) * (c * S) := by
    have : (1 + u) ^ 2 * gamma u l.length + ((1 + u) ^ 2 - 1)
        = (1 + u) ^ 2 * (1 + gamma u l.length) - 1 := by ring
    nlinarith [mul_nonneg hc hS]
  nlinarith [mul_nonneg hc hS, mul_le_mul_of_nonneg_left hαa (sub_nonneg.mpr
    (by nlinarith : (1 : ℝ) ≤ (1 + u) ^ 2)), mul_nonneg (sub_nonneg.mpr hg2') hB]

end NumLean.Rounding
