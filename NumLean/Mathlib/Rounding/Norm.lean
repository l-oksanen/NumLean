module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Normed
@[expose] public section

/-!
# Norm bounds from entrywise bounds

* `euclid_norm_le_of_abs_le`: entrywise bounds give a bound on the Euclidean norm.
* `frobenius_norm_le_of_abs_le`: the same for the Frobenius norm of a matrix.
* `cnorm_le`, `abs_add_abs_le_cnorm`: real lemmas on complex moduli.
* `norm_list_sum_map_le`, `norm_mk_list_sum_le`, `norm_le_mul_list_sum_norm_of_abs_le`: Minkowski over a list sum.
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

open scoped Matrix.Norms.Frobenius in
/-- Entrywise bounds `|Eᵢⱼ| ≤ c Wᵢⱼ + d` give `‖E‖_F ≤ c ‖W‖_F + √(m p) d`: the matrix analogue of
`euclid_norm_le_of_abs_le`. -/
theorem frobenius_norm_le_of_abs_le {m p : ℕ} (E W : Matrix (Fin m) (Fin p) ℝ) (c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : ∀ i j, 0 ≤ W i j) (h : ∀ i j, |E i j| ≤ c * W i j + d) :
    ‖E‖ ≤ c * ‖W‖ + Real.sqrt (m * p) * d := by
  have hmono : ‖E‖ ≤ ‖(Matrix.of fun i j => c * W i j + d : Matrix (Fin m) (Fin p) ℝ)‖ := by
    simp only [Matrix.frobenius_norm_def, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    simp only [Real.norm_eq_abs, sq_abs, Matrix.of_apply]
    have := h i j
    have h0 : 0 ≤ c * W i j + d := by have := hw i j; positivity
    nlinarith [abs_nonneg (E i j), sq_abs (E i j)]
  refine hmono.trans ?_
  have hsplit : (Matrix.of fun i j => c * W i j + d : Matrix (Fin m) (Fin p) ℝ)
      = c • W + d • (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin m) (Fin p) ℝ) := by
    ext i j; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg hd]
  have h1 : ‖(Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin m) (Fin p) ℝ)‖ = Real.sqrt (m * p) := by
    simp only [Matrix.frobenius_norm_def, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
    simp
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

/-- The real (imaginary) part of a list sum is the list sum of the real (imaginary) parts. -/
theorem re_list_sum_map {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).sum.re = (l.map fun a => (f a).re).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

theorem im_list_sum_map {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).sum.im = (l.map fun a => (f a).im).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Triangle inequality for a list sum. -/
theorem norm_list_sum_map_le {α E : Type*} [SeminormedAddCommGroup E] (l : List α) (f : α → E) :
    ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (by linarith)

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

end NumLean.Rounding
