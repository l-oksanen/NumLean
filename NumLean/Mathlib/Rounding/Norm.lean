module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Norm
@[expose] public section

/-!
# Norm bounds from entrywise bounds

* `euclid_norm_le_of_abs_le`: entrywise bounds give a bound on the Euclidean norm.
* `cnorm_le`, `abs_add_abs_le_cnorm`: real lemmas on complex moduli.
-/

namespace NumLean.Rounding

/-- Entrywise bounds `|eᵢ| ≤ c wᵢ + d` give `‖e‖₂ ≤ c ‖w‖₂ + √m d`. -/
theorem euclid_norm_le_of_abs_le {m : ℕ} (e w : Fin m → ℝ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |e i| ≤ c * w i + d) :
    ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin m))‖
      ≤ c * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ + Real.sqrt m * d := by
  have hmono : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin m))‖
      ≤ ‖(WithLp.toLp 2 (fun i => c * w i + d) : EuclideanSpace ℝ (Fin m))‖ := by
    simp only [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro i _
    simp only [Real.norm_eq_abs, sq_abs]
    have := h i
    have h0 : 0 ≤ c * w i + d := by have := hw i; positivity
    nlinarith [abs_nonneg (e i), sq_abs (e i)]
  refine hmono.trans ?_
  have hsplit : (WithLp.toLp 2 (fun i => c * w i + d) : EuclideanSpace ℝ (Fin m))
      = c • (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))
        + d • (WithLp.toLp 2 (fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin m)) := by
    ext i; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg hd]
  have h1 : ‖(WithLp.toLp 2 (fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ = Real.sqrt m := by
    simp [EuclideanSpace.norm_eq]
  rw [h1, mul_comm d]


/-- A complex error with `|re| ≤ P + K`, `|im| ≤ Q + K` has modulus `≤ √(P² + Q²) + √2 K`. -/
theorem cnorm_le (e : ℂ) (P Q K : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hre : |e.re| ≤ P + K) (him : |e.im| ≤ Q + K) :
    ‖e‖ ≤ Real.sqrt (P ^ 2 + Q ^ 2) + Real.sqrt 2 * K := by
  have h1 : ‖e‖ ≤ ‖(⟨P + K, Q + K⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply]
    have := abs_nonneg e.re; have := abs_nonneg e.im
    nlinarith [sq_abs e.re, sq_abs e.im, abs_mul_abs_self e.re, abs_mul_abs_self e.im]
  have h2 : (⟨P + K, Q + K⟩ : ℂ) = ⟨P, Q⟩ + ⟨K, K⟩ := by apply Complex.ext <;> simp
  have h3 : ‖(⟨P, Q⟩ : ℂ)‖ = Real.sqrt (P ^ 2 + Q ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have h4 : ‖(⟨K, K⟩ : ℂ)‖ = Real.sqrt 2 * K := by
    rw [Complex.norm_def, Complex.normSq_apply,
      show K * K + K * K = 2 * K ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hK]
  rw [h2] at h1
  exact h1.trans ((norm_add_le _ _).trans (by rw [h3, h4]))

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
theorem abs_add_abs_le_cnorm (a b c d : ℝ) :
    |a * c| + |b * d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul, abs_mul]
  nlinarith [sq_nonneg (|a| * |d| - |b| * |c|), sq_abs a, sq_abs b, sq_abs c, sq_abs d,
    abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

end NumLean.Rounding
