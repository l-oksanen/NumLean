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
  `γ_{N+2} (|α| Σ |pₐ qₐ| + |β y|) + …`;
* `scaled_foldl_mul_error_le`: the entry `α * (Σ pₐ qₐ)` without the `β y` term, the same bound
  without `|β y|`.

Pure real analysis, against `IsRoundingModel`.
-/

namespace NumLean.Rounding

variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- `axpy`: `y + a * x` with two roundings. -/
theorem IsRoundingModel.add_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {a x y : R} (hfin : IsFinite (y + a * x)) (hu2 : GammaValid u 2) :
    |toReal (y + a * x) - (toReal y + toReal a * toReal x)|
      ≤ gamma u 2 * (|toReal a * toReal x| + |toReal y|) + (1 + u) * η := by
  have hu := hR.u_nonneg
  have hm := hR.mul_error_le (hR.isFinite_add hfin).2
  have := add_error_le_of_approx_right hR hm hfin
  have hγ := one_add_pow_sub_one_le_gamma hu hu2
  set P := |toReal a * toReal x|
  set Q := |toReal y|
  have hP : 0 ≤ P := abs_nonneg _
  have hQ : 0 ≤ Q := abs_nonneg _
  have h1 : |toReal y + toReal a * toReal x| ≤ Q + P := abs_add_le _ _
  have c1 : ((1 + u) ^ 2 - 1) * P ≤ gamma u 2 * P := mul_le_mul_of_nonneg_right hγ hP
  have c2 : u * Q ≤ gamma u 2 * Q :=
    mul_le_mul_of_nonneg_right (le_gamma hu (by norm_num) hu2) hQ
  have c3 : u * |toReal y + toReal a * toReal x| ≤ u * (Q + P) :=
    mul_le_mul_of_nonneg_left h1 hu
  have e : (1 + u) * (u * P + η) + u * (Q + P)
      = ((1 + u) ^ 2 - 1) * P + u * Q + (1 + u) * η := by ring
  refine this.trans ?_
  linarith

/-- `ger`: `A + α * x * y` (that is `A + ((α * x) * y)`) with three roundings. -/
theorem IsRoundingModel.add_mul_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {α x y A : R} (hfin : IsFinite (A + α * x * y)) (hu3 : GammaValid u 3) :
    |toReal (A + α * x * y) - (toReal A + toReal α * toReal x * toReal y)|
      ≤ gamma u 3 * (|toReal α * toReal x * toReal y| + |toReal A|)
        + (1 + u) * ((1 + u) * |toReal y| + 1) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have h2 := (hR.isFinite_add hfin).2
  have e1 := hR.mul_error_le (hR.isFinite_mul h2).1
  have e2 := mul_error_le_of_approx hR e1 h2
  have e3 := add_error_le_of_approx_right hR e2 hfin
  set X := toReal α * toReal x
  set Y := toReal y
  set Z := toReal A
  set P := |X * Y|
  have hP : 0 ≤ P := abs_nonneg _
  have hZ : 0 ≤ |Z| := abs_nonneg _
  have hYX : |Y| * |X| = P := by rw [← abs_mul, mul_comm]
  have h3 : |Z + X * Y| ≤ |Z| + P := abs_add_le _ _
  have hc3 : (1 + u) ^ 3 - 1 ≤ gamma u 3 := one_add_pow_sub_one_le_gamma hu hu3
  have hu3' : u ≤ gamma u 3 := le_gamma hu (by norm_num) hu3
  have c1 : ((1 + u) ^ 3 - 1) * P ≤ gamma u 3 * P := mul_le_mul_of_nonneg_right hc3 hP
  have c2 : u * |Z| ≤ gamma u 3 * |Z| := mul_le_mul_of_nonneg_right hu3' hZ
  have c3 : u * |Z + X * Y| ≤ u * (|Z| + P) := mul_le_mul_of_nonneg_left h3 hu
  have e : (1 + u) * ((1 + u) * |Y| * (u * |X| + η) + u * P + η) + u * (|Z| + P)
      = ((1 + u) ^ 3 - 1) * P + u * |Z| + (1 + u) * ((1 + u) * |Y| + 1) * η := by
    rw [← hYX]; ring
  refine e3.trans ?_
  show _ ≤ gamma u 3 * (P + |Z|) + _
  nlinarith

variable {α : Type*}

/-- The underflow term of one `gemv`/`gemm` entry `α * (Σ pₐ qₐ) + β * y` over `N` terms, with
`a = |α|`: `((1 + u)² (1 + γ_{N-1}) a N + 2 (1 + u)) η`. -/
noncomputable def gemvUnderflow (u η : ℝ) (N : ℕ) (a : ℝ) : ℝ :=
  ((1 + u) ^ 2 * (1 + gamma u (N - 1)) * a * N + 2 * (1 + u)) * η

theorem gemvUnderflow_nonneg {u η a : ℝ} {N : ℕ} (hu : 0 ≤ u) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hn : GammaValid u (N - 1)) : 0 ≤ gemvUnderflow u η N a := by
  have := gamma_nonneg hu hn
  unfold gemvUnderflow
  positivity

/-- **`gemv`/`gemm` entry**: `α * (Σ pₐ qₐ) + β * y`, the sum a left-to-right loop from `0`. -/
theorem affine_foldl_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (p q : α → R) (al be y : R)
    (hfin : IsFinite (al * dotLoop l p q + be * y))
    (hn : GammaValid u (l.length + 2)) :
    let N := l.length
    let γ := gamma u (N + 2)
    let S := (l.map fun a => toReal (p a) * toReal (q a)).sum
    let T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum
    |toReal (al * dotLoop l p q + be * y) - (toReal al * S + toReal be * toReal y)|
      ≤ γ * (|toReal al| * T + |toReal be * toReal y|) + gemvUnderflow u η N |toReal al| := by
  dsimp only
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn0 : GammaValid u l.length := GammaValid.mono hu (by omega) hn
  obtain ⟨hp, -⟩ := hR.isFinite_add hfin
  have hd := dotLoop_error_le hR l p q (hR.isFinite_mul hp).2 hn0
  have := affine_error_le_of_approx hR hd hfin
  set S := (l.map fun a => |toReal (p a) * toReal (q a)|).sum with hSdef
  set a := (l.map fun a => toReal (p a) * toReal (q a)).sum with hadef
  have haS : |a| ≤ S := by
    rw [hadef, hSdef]
    simpa [List.map_map, Function.comp_def] using
      List.le_sum_of_subadditive (abs : ℝ → ℝ) abs_zero.le abs_add_le
        (l.map fun a => toReal (p a) * toReal (q a))
  have hS : 0 ≤ S := le_trans (abs_nonneg _) haS
  have hg2 := gamma_add_two (k := l.length) hu hn
  have hg0 := gamma_nonneg hu hn0
  have hg2' : (1 + u) ^ 2 - 1 ≤ gamma u (l.length + 2) := by nlinarith
  have hαa : |toReal al * a| ≤ |toReal al| * S := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left haS (abs_nonneg _)
  unfold gemvUnderflow
  unfold loopUnderflow at this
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

/-- **`gemv`/`gemm` entry without `β`**: `α * (Σ pₐ qₐ)`, the sum a left-to-right loop from `0`.
It is `affine_foldl_mul_error_le` with the `β y` term dropped. -/
theorem scaled_foldl_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (p q : α → R) (al : R)
    (hfin : IsFinite (al * dotLoop l p q))
    (hn : GammaValid u (l.length + 2)) :
    let N := l.length
    let γ := gamma u (N + 2)
    let S := (l.map fun a => toReal (p a) * toReal (q a)).sum
    let T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum
    |toReal (al * dotLoop l p q) - toReal al * S|
      ≤ γ * (|toReal al| * T) + gemvUnderflow u η N |toReal al| := by
  dsimp only
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn0 : GammaValid u l.length := GammaValid.mono hu (by omega) hn
  have hd := dotLoop_error_le hR l p q (hR.isFinite_mul hfin).2 hn0
  have := mul_error_le_of_approx_right hR hd hfin
  set T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum with hTdef
  set a := (l.map fun a => toReal (p a) * toReal (q a)).sum with hadef
  have haT : |a| ≤ T := by
    rw [hadef, hTdef]
    simpa [List.map_map, Function.comp_def] using
      List.le_sum_of_subadditive (abs : ℝ → ℝ) abs_zero.le abs_add_le
        (l.map fun a => toReal (p a) * toReal (q a))
  have hT : 0 ≤ T := le_trans (abs_nonneg _) haT
  have hg2 := gamma_add_two (k := l.length) hu hn
  have hg0 := gamma_nonneg hu hn0
  have hαa : |toReal al * a| ≤ |toReal al| * T := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left haT (abs_nonneg _)
  unfold gemvUnderflow
  unfold loopUnderflow at this
  refine this.trans ?_
  set c := |toReal al|
  have hc : 0 ≤ c := abs_nonneg _
  set g := gamma u (l.length - 1)
  set G := gamma u l.length
  have hg : 0 ≤ g := gamma_nonneg hu (GammaValid.mono hu (by omega) hn)
  have hN : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hη2 : 0 ≤ (1 + u) * c * (1 + g) * l.length * η := by positivity
  have h1 : (1 + u) * c * (G * T) + u * (c * T) ≤ gamma u (l.length + 2) * (c * T) := by
    have : (1 + u) * G + u ≤ gamma u (l.length + 2) := by nlinarith [mul_nonneg hu hg0]
    nlinarith [mul_nonneg hc hT]
  have h2 : (1 + u) * c * ((1 + g) * l.length * η) + η
      ≤ ((1 + u) ^ 2 * (1 + g) * c * l.length + 2 * (1 + u)) * η := by
    nlinarith [mul_nonneg hη2 hu, mul_nonneg hu hη]
  nlinarith [mul_le_mul_of_nonneg_left hαa hu]

end NumLean.Rounding
