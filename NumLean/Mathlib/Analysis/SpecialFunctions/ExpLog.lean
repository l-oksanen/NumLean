module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Perturbation of `exp` and `log`

Real lemmas used to propagate rounding errors through log-sum-exp and softmax:

* `abs_log_sub_log_le`: `log` is `1/min`-Lipschitz on the positive reals.
* `exp_sub_exp_le_of_perturb`, `exp_sub_exp_le_mul_of_perturb`: absolute and relative bounds on
  `exp` of a perturbed non-positive argument.
* `log_sum_exp_shift`: shifting the arguments of log-sum-exp.

The elementary bounds on `a e^{-a/2}` and `e^x - 1` come from Mathlib (`Real.two_mul_le_exp`,
`Real.one_sub_le_exp_neg`).
-/

namespace Real

theorem abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  have hm : 0 < min a b := lt_min ha hb
  rw [abs_le]; constructor
  · -- log b - log a ≤ (b - a)/a
    have := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at this
    have h1 : b / a - 1 = (b - a) / a := by field_simp
    have h2 : (b - a) / a ≤ |a - b| / min a b := by
      rw [abs_sub_comm]
      calc (b - a) / a ≤ |b - a| / a := by gcongr; exact le_abs_self _
        _ ≤ |b - a| / min a b := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left _ _)
    linarith
  · have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at this
    have h1 : a / b - 1 = (a - b) / b := by field_simp
    have h2 : (a - b) / b ≤ |a - b| / min a b :=
      calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
        _ ≤ |a - b| / min a b := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_right _ _)
    linarith

/-- **`exp` of a perturbed non-positive argument.** If `t ≤ 0` and `|d - t| ≤ u |t|` with
`u ≤ 1/2`, then `d ≤ 0` and `|exp d - exp t| ≤ u`. -/
theorem exp_sub_exp_le_of_perturb {t d u : ℝ} (ht : t ≤ 0) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    (h : |d - t| ≤ u * |t|) : d ≤ 0 ∧ |Real.exp d - Real.exp t| ≤ u := by
  set a := -t with ha
  have ha0 : 0 ≤ a := by linarith
  -- `a exp(-a/2) ≤ 1`, from `2 (a/2) ≤ exp(a/2)`
  have hhalf : a * Real.exp (-(a / 2)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.two_mul_le_exp (x := a / 2))
      (Real.exp_pos (-(a / 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  rw [abs_of_nonpos ht, abs_le] at h
  have hd1 : d ≤ -a + u * a := by linarith
  have hd2 : -a - u * a ≤ d := by linarith
  refine ⟨by nlinarith, ?_⟩
  have hta : t = -a := by linarith
  rw [hta, abs_le]
  constructor
  · -- `exp(-a) - exp d ≤ exp(-a) (1 - exp(-ua)) ≤ a u exp(-a) ≤ u`
    have e1 : Real.exp (-a - u * a) ≤ Real.exp d := Real.exp_le_exp.mpr hd2
    have e2 : Real.exp (-a - u * a) = Real.exp (-a) * Real.exp (-(u * a)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 := Real.add_one_le_exp (-(u * a))
    have e4 : a * Real.exp (-a) ≤ 1 := by
      have := hhalf
      have : Real.exp (-a) ≤ Real.exp (-(a / 2)) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have := Real.exp_pos (-a)
    nlinarith
  · -- `exp d - exp(-a) ≤ exp(-a)(exp(ua) - 1) ≤ u a exp(-(1-u)a) ≤ u a exp(-a/2) ≤ u`
    have e1 : Real.exp d ≤ Real.exp (-a + u * a) := Real.exp_le_exp.mpr hd1
    have e2 : Real.exp (-a + u * a) = Real.exp (-a) * Real.exp (u * a) := by
      rw [← Real.exp_add]
    have e3 : Real.exp (u * a) - 1 ≤ u * a * Real.exp (u * a) := by
      have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (u * a))
        (Real.exp_pos (u * a)).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    have e4 : Real.exp (-a) * Real.exp (u * a) ≤ Real.exp (-(a / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have e5 := hhalf
    have := Real.exp_pos (-a)
    have : Real.exp (-a) * (u * a * Real.exp (u * a)) ≤ u * (a * Real.exp (-(a / 2))) := by
      have := mul_le_mul_of_nonneg_left e4 (mul_nonneg hu ha0)
      nlinarith
    nlinarith


/-- `log Σ exp xᵢ = m + log Σ exp(xᵢ - m)`. -/
theorem log_sum_exp_shift {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) (m : ℝ) :
    Real.log (∑ i, Real.exp (y i)) = m + Real.log (∑ i, Real.exp (y i - m)) := by
  have : ∑ i, Real.exp (y i) = Real.exp m * ∑ i, Real.exp (y i - m) := by
    rw [Finset.mul_sum]; congr 1; funext i; rw [← Real.exp_add]; ring_nf
  have hpos : 0 < ∑ i, Real.exp (y i - m) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  rw [this, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]


/-- Relative form: `|exp d - exp t| ≤ u|t| e^{u|t|} exp t` for `t ≤ 0`, `|d - t| ≤ u|t|`. -/
theorem exp_sub_exp_le_mul_of_perturb {t d u : ℝ} (ht : t ≤ 0) (hu : 0 ≤ u) (h : |d - t| ≤ u * |t|) :
    |Real.exp d - Real.exp t| ≤ u * |t| * Real.exp (u * |t|) * Real.exp t := by
  set a := |t|
  have ha : t = -a := by simp [a, abs_of_nonpos ht]
  have ha0 : 0 ≤ a := abs_nonneg t
  rw [abs_le] at h
  have hd1 : d ≤ t + u * a := by linarith
  have hd2 : t - u * a ≤ d := by linarith
  have hE := Real.exp_pos t
  have hua := mul_nonneg hu ha0
  have hexp1 : 1 ≤ Real.exp (u * a) := Real.one_le_exp hua
  rw [abs_le]; constructor
  · have e1 : Real.exp (t - u * a) ≤ Real.exp d := Real.exp_le_exp.mpr hd2
    have e2 : Real.exp (t - u * a) = Real.exp t * Real.exp (-(u * a)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 := Real.add_one_le_exp (-(u * a))
    have : Real.exp t * (u * a) ≤ Real.exp t * (u * a * Real.exp (u * a)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hua hexp1) hE.le
    nlinarith
  · have e1 : Real.exp d ≤ Real.exp (t + u * a) := Real.exp_le_exp.mpr hd1
    have e2 : Real.exp (t + u * a) = Real.exp t * Real.exp (u * a) := by rw [Real.exp_add]
    have e3 : Real.exp (u * a) - 1 ≤ u * a * Real.exp (u * a) := by
      have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (u * a))
        (Real.exp_pos (u * a)).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    nlinarith


end Real
