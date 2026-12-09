/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Normed
@[expose] public section

/-!
# Norm bounds from entrywise bounds

* `EuclideanSpace.norm_le_of_abs_le`: entrywise bounds give a bound on the Euclidean norm.
* `Matrix.frobenius_norm_le_of_abs_le`: the same for the Frobenius norm of a matrix, the case
  `ι = m × n` (`Matrix.frobenius_norm_eq_norm_toLp_prod`).
* `Complex.norm_le_norm_add_norm_of_abs_le`, `Complex.norm_mk_self`,
  `Complex.norm_mk_mul_le_sqrt_two_mul`, `Complex.abs_mul_add_abs_mul_le_norm_mul_norm`: real
  lemmas on complex moduli, with `‖(⟨a, b⟩ : ℂ)‖` for the modulus of the pair `(a, b)`.
* `Complex.norm_mk_list_sum_le`, `Complex.norm_le_mul_list_sum_norm_of_abs_le`: Minkowski over a
  list sum.
-/

namespace EuclideanSpace

/-- Entrywise bounds `|eᵢ| ≤ c wᵢ + d` give `‖e‖₂ ≤ c ‖w‖₂ + √|ι| d`. -/
theorem norm_le_of_abs_le {ι : Type*} [Fintype ι] (e w : ι → ℝ) (c d : ℝ) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |e i| ≤ c * w i + d) :
    ‖(WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖
      ≤ c * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ + Real.sqrt (Fintype.card ι) * d := by
  have hmono : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖
      ≤ ‖(WithLp.toLp 2 (fun i => c * w i + d) : EuclideanSpace ℝ ι)‖ := by
    simp only [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro i _
    simp only [Real.norm_eq_abs, sq_abs]
    have := h i
    have h0 : 0 ≤ c * w i + d := by have := hw i; positivity
    nlinarith [abs_nonneg (e i), sq_abs (e i)]
  refine hmono.trans ?_
  have hsplit : (WithLp.toLp 2 (fun i => c * w i + d) : EuclideanSpace ℝ ι)
      = c • (WithLp.toLp 2 w : EuclideanSpace ℝ ι)
        + d • (WithLp.toLp 2 (fun _ => (1 : ℝ)) : EuclideanSpace ℝ ι) := by
    ext i; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg hd]
  have h1 : ‖(WithLp.toLp 2 (fun _ => (1 : ℝ)) : EuclideanSpace ℝ ι)‖
      = Real.sqrt (Fintype.card ι) := by
    simp [EuclideanSpace.norm_eq]
  rw [h1, mul_comm d]

end EuclideanSpace

namespace Matrix

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of a matrix is the Euclidean norm of its entries. -/
theorem frobenius_norm_eq_norm_toLp_prod {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ = ‖(WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℝ (m × n))‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
  simp only [Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
/-- Entrywise bounds `|Eᵢⱼ| ≤ c Wᵢⱼ + d` give `‖E‖_F ≤ c ‖W‖_F + √(|m| |n|) d`: the case
`ι = m × n` of `EuclideanSpace.norm_le_of_abs_le`. -/
theorem frobenius_norm_le_of_abs_le {m n : Type*} [Fintype m] [Fintype n]
    (E W : Matrix m n ℝ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : ∀ i j, 0 ≤ W i j)
    (h : ∀ i j, |E i j| ≤ c * W i j + d) :
    ‖E‖ ≤ c * ‖W‖ + Real.sqrt (Fintype.card m * Fintype.card n) * d := by
  rw [frobenius_norm_eq_norm_toLp_prod, frobenius_norm_eq_norm_toLp_prod]
  simpa using EuclideanSpace.norm_le_of_abs_le (ι := m × n) (fun p => E p.1 p.2)
    (fun p => W p.1 p.2) c d hc hd (fun p => hw p.1 p.2) (fun p => h p.1 p.2)

end Matrix

namespace Complex

/-- **Minkowski for componentwise bounds.** If `|e.re| ≤ a₁ + b₁` and `|e.im| ≤ a₂ + b₂` with
nonnegative `aᵢ`, `bᵢ`, then `‖e‖ ≤ ‖a₁ + a₂ i‖ + ‖b₁ + b₂ i‖`. -/
theorem norm_le_norm_add_norm_of_abs_le (e : ℂ) (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hre : |e.re| ≤ a₁ + b₁) (him : |e.im| ≤ a₂ + b₂) :
    ‖e‖ ≤ ‖(⟨a₁, a₂⟩ : ℂ)‖ + ‖(⟨b₁, b₂⟩ : ℂ)‖ := by
  have h1 : ‖e‖ ≤ ‖(⟨a₁ + b₁, a₂ + b₂⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply]
    have := abs_nonneg e.re; have := abs_nonneg e.im
    nlinarith [sq_abs e.re, sq_abs e.im, abs_mul_abs_self e.re, abs_mul_abs_self e.im]
  have h2 : (⟨a₁ + b₁, a₂ + b₂⟩ : ℂ) = ⟨a₁, a₂⟩ + ⟨b₁, b₂⟩ := by apply Complex.ext <;> simp
  rw [h2] at h1
  exact h1.trans (norm_add_le _ _)

/-- The modulus of `K + K i` is `√2 K`. -/
theorem norm_mk_self {K : ℝ} (hK : 0 ≤ K) : ‖(⟨K, K⟩ : ℂ)‖ = Real.sqrt 2 * K := by
  rw [Complex.norm_def, Complex.normSq_apply,
    show K * K + K * K = 2 * K ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hK]

/-- If both parts of `γ (A + B i)` are below `γ T` then its modulus is below `√2 γ T`. -/
theorem norm_mk_mul_le_sqrt_two_mul {γ A B T : ℝ} (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAT : A ≤ T) (hBT : B ≤ T) : ‖(⟨γ * A, γ * B⟩ : ℂ)‖ ≤ Real.sqrt 2 * γ * T := by
  have hT : 0 ≤ T := hA.trans hAT
  have : (γ * A) ^ 2 + (γ * B) ^ 2 ≤ (Real.sqrt 2 * γ * T) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have := pow_le_pow_left₀ hA hAT 2
    have := pow_le_pow_left₀ hB hBT 2
    nlinarith [sq_nonneg γ]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  calc Real.sqrt _ ≤ Real.sqrt ((Real.sqrt 2 * γ * T) ^ 2) := Real.sqrt_le_sqrt this
    _ = _ := Real.sqrt_sq (by positivity)

/-- The norm of the vector of scaled absolute values of the parts of `e` is `t ‖e‖`. -/
theorem norm_mk_mul_abs (t : ℝ) (ht : 0 ≤ t) (e : ℂ) :
    ‖(⟨t * |e.re|, t * |e.im|⟩ : ℂ)‖ = t * ‖e‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  have : t * |e.re| * (t * |e.re|) + t * |e.im| * (t * |e.im|)
      = t ^ 2 * (e.re * e.re + e.im * e.im) := by
    have h1 := abs_mul_abs_self e.re
    have h2 := abs_mul_abs_self e.im
    nlinarith [h1, h2]
  simp only [this]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht]

/-- `|ac| + |bd| ≤ |a + bi| |c + di|` (Cauchy–Schwarz). -/
theorem abs_mul_add_abs_mul_le_norm_mul_norm (a b c d : ℝ) :
    |a * c| + |b * d| ≤ ‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul, abs_mul]
  nlinarith [sq_nonneg (|a| * |d| - |b| * |c|), sq_abs a, sq_abs b, sq_abs c, sq_abs d,
    abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

/-- **Minkowski for a list sum**: `‖Σ fₐ + i Σ gₐ‖ ≤ Σ ‖fₐ + i gₐ‖`. -/
theorem norm_mk_list_sum_le {α : Type*} (l : List α) (f g : α → ℝ) :
    ‖(⟨(l.map f).sum, (l.map g).sum⟩ : ℂ)‖ ≤ (l.map fun a => ‖(⟨f a, g a⟩ : ℂ)‖).sum := by
  induction l with
  | nil => simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : (⟨f a + (as.map f).sum, g a + (as.map g).sum⟩ : ℂ)
        = ⟨f a, g a⟩ + ⟨(as.map f).sum, (as.map g).sum⟩ := by apply Complex.ext <;> simp
    rw [h]
    exact (norm_add_le _ _).trans (by linarith)

/-- **Componentwise sum bounds give a norm bound.** If `|e.re| ≤ c Σ |re zₐ|` and
`|e.im| ≤ c Σ |im zₐ|` with `0 ≤ c`, then `‖e‖ ≤ c Σ ‖zₐ‖`. -/
theorem norm_le_mul_list_sum_norm_of_abs_le {α : Type*} (e : ℂ) {c : ℝ} (hc : 0 ≤ c)
    (l : List α) (z : α → ℂ) (hre : |e.re| ≤ c * (l.map fun a => |(z a).re|).sum)
    (him : |e.im| ≤ c * (l.map fun a => |(z a).im|).sum) :
    ‖e‖ ≤ c * (l.map fun a => ‖z a‖).sum := by
  have hs : ∀ g : α → ℝ, 0 ≤ (l.map fun a => |g a|).sum := fun g =>
    List.sum_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
  have h1 := norm_le_norm_add_norm_of_abs_le e
    (c * (l.map fun a => |(z a).re|).sum) (c * (l.map fun a => |(z a).im|).sum) 0 0
    (mul_nonneg hc (hs _)) (mul_nonneg hc (hs _)) le_rfl le_rfl (by simpa using hre)
    (by simpa using him)
  have h2 : ‖(⟨c * (l.map fun a => |(z a).re|).sum, c * (l.map fun a => |(z a).im|).sum⟩ : ℂ)‖
      = c * ‖(⟨(l.map fun a => |(z a).re|).sum, (l.map fun a => |(z a).im|).sum⟩ : ℂ)‖ := by
    have := norm_mk_mul_abs c hc ⟨(l.map fun a => |(z a).re|).sum, (l.map fun a => |(z a).im|).sum⟩
    simpa [abs_of_nonneg (hs _)] using this
  have h3 := norm_mk_list_sum_le l (fun a => |(z a).re|) (fun a => |(z a).im|)
  have h4 : (l.map fun a => ‖(⟨|(z a).re|, |(z a).im|⟩ : ℂ)‖).sum = (l.map fun a => ‖z a‖).sum := by
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simpa using norm_mk_mul_abs 1 zero_le_one (z a)
  have h0 : ‖(⟨0, 0⟩ : ℂ)‖ = 0 := by simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  rw [h0, add_zero, h2] at h1
  rw [h4] at h3
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hc)

end Complex
