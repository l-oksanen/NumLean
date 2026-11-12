module

public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Loop
public import NumLean.Mathlib.Algebra.Star.StarIf

@[expose] public section

/-!
# Complex scalars through `re`/`im`

`LawfulRoundingRCOps K` states the facts about a complex scalar type `K` over the real scalar `R`
that hold for every IEEE evaluation. Addition, conjugation and `0` act componentwise, exactly
(`re_add`, `im_add`, `re_star`, `im_star`, `re_zero`, `im_zero`, with default proofs
`by intros; rfl`). The class has no instance at a real scalar, where `im` is the constant `+0` and
`-(+0) = -0` would break `im_star`. Multiplication is stated as **bounds only**: the exact formula `re (z * w) = re z * re w - im z * im w` would fix an
evaluation without FMA.
The bounds `Rounding.gamma u 2 * (|ac| + |bd|) + 2 (1 + u) η` hold with or without FMA: an FMA
evaluation errs by at most `u|ac| + (2u + u²)|bd| + (2 + u) η`.

The norm-form constants of the complex kernels are named here: a complex product errs by at most
`cmulRelErr R * ‖z̃‖ ‖w̃‖ + cmulAbsErr R` (`LawfulRoundingRCOps.norm_mul_error_le`), and a loop of
`N` complex products by the underflow term `cdotAbsErr R N`.
-/

namespace NumLean

universe u v

/-- The rounding laws of complex multiplication on a complex scalar `K` over `R`, componentwise
through `re`/`im`: finiteness of the parts and the error bounds of `re (z * w)` and `im (z * w)`,
with `z = a + b i`, `w = c + d i`. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingRCOps {R : outParam (Type u)} (K : Type v) [ROps R] [ToReal R]
    [RCOps R K] : Prop where
  re_zero : RCOps.re (0 : K) = 0 := by intros; rfl
  im_zero : RCOps.im (0 : K) = 0 := by intros; rfl
  re_add : ∀ z w : K, RCOps.re (z + w) = RCOps.re z + RCOps.re w := by intros; rfl
  im_add : ∀ z w : K, RCOps.im (z + w) = RCOps.im z + RCOps.im w := by intros; rfl
  re_star : ∀ z : K, RCOps.re (star z) = RCOps.re z := by intros; rfl
  im_star : ∀ z : K, RCOps.im (star z) = -RCOps.im z := by intros; rfl
  isFinite_of_isFinite_re_mul : ∀ z w : K, ROps.IsFinite (RCOps.re (z * w)) →
    RCOps.IsFinite z ∧ RCOps.IsFinite w
  isFinite_of_isFinite_im_mul : ∀ z w : K, ROps.IsFinite (RCOps.im (z * w)) →
    RCOps.IsFinite z ∧ RCOps.IsFinite w
  /-- `|fl(ac - bd) - (ac - bd)| ≤ γ 2 (|ac| + |bd|) + 2 (1 + u) η`. -/
  re_mul_error_le : ∀ z w : K,
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let c := toReal (RCOps.re w)
    let d := toReal (RCOps.im w)
    let u := unitRoundoff R
    let η := underflowBound R
    ROps.IsFinite (RCOps.re (z * w)) →
    |toReal (RCOps.re (z * w)) - (a * c - b * d)| ≤
      Rounding.gamma u 2 * (|a * c| + |b * d|) + 2 * (1 + u) * η
  /-- `|fl(ad + bc) - (ad + bc)| ≤ γ 2 (|ad| + |bc|) + 2 (1 + u) η`. -/
  im_mul_error_le : ∀ z w : K,
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let c := toReal (RCOps.re w)
    let d := toReal (RCOps.im w)
    let u := unitRoundoff R
    let η := underflowBound R
    ROps.IsFinite (RCOps.im (z * w)) →
    |toReal (RCOps.im (z * w)) - (a * d + b * c)| ≤
      Rounding.gamma u 2 * (|a * d| + |b * c|) + 2 * (1 + u) * η

section Constants

variable (R : Type u) [ROps R] [ToReal R]

/-- `μ = √2 γ 2`: the relative error of a complex product in norm. -/
noncomputable def cmulRelErr : ℝ := Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2

/-- `κ = √2 (2 (1 + u) η)`: the absolute (underflow) error of a complex product in norm. -/
noncomputable def cmulAbsErr : ℝ := Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)

/-- `√2 (1 + γ(N-1)) N (2 (1 + u) η)`: the underflow term of a loop of `N` complex products, the
real `loopUnderflow` with the componentwise product error `2 (1 + u) η`, in norm. -/
noncomputable def cdotAbsErr (N : ℕ) : ℝ :=
  Real.sqrt 2 *
    Rounding.loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) N

variable {R} [LawfulRoundingROps R]

theorem cmulRelErr_nonneg (hu2 : Rounding.GammaValid (unitRoundoff R) 2) : 0 ≤ cmulRelErr R :=
  mul_nonneg (Real.sqrt_nonneg _)
    (LawfulRoundingROps.gamma_nonneg hu2)

theorem cmulAbsErr_nonneg : 0 ≤ cmulAbsErr R := by
  have := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := LawfulRoundingROps.underflowBound_nonneg (R := R)
  unfold cmulAbsErr
  positivity

theorem cdotAbsErr_nonneg {N : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) (N - 1)) :
    0 ≤ cdotAbsErr R N := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := LawfulRoundingROps.underflowBound_nonneg (R := R)
  exact mul_nonneg (Real.sqrt_nonneg _) (Rounding.loopUnderflow_nonneg hu (by positivity) hn)

end Constants

namespace LawfulRoundingRCOps

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingRCOps K]

/-- The real part of a loop from `0` is the loop of the real parts. -/
theorem re_foldl_add {α : Type*} (l : List α) (t : α → K) :
    RCOps.re (l.foldl (fun acc a => acc + t a) 0) =
      l.foldl (fun acc a => acc + RCOps.re (t a)) 0 := by
  have h := List.foldl_hom (RCOps.re : K → R) (g₁ := fun acc a => acc + t a)
    (g₂ := fun acc a => acc + RCOps.re (t a)) (l := l) (init := 0) fun x y => (re_add x (t y)).symm
  rw [re_zero] at h
  exact h.symm

/-- The imaginary part of a loop from `0` is the loop of the imaginary parts. -/
theorem im_foldl_add {α : Type*} (l : List α) (t : α → K) :
    RCOps.im (l.foldl (fun acc a => acc + t a) 0) =
      l.foldl (fun acc a => acc + RCOps.im (t a)) 0 := by
  have h := List.foldl_hom (RCOps.im : K → R) (g₁ := fun acc a => acc + t a)
    (g₂ := fun acc a => acc + RCOps.im (t a)) (l := l) (init := 0) fun x y => (im_add x (t y)).symm
  rw [im_zero] at h
  exact h.symm

variable [LawfulRoundingROps R]

/-- A value with finite imaginary part represents its conjugate after `star`:
`(star z)~ = conj z̃` (`re_star`, `im_star`, exact negation). -/
theorem toComplex_star (z : K) (h : ROps.IsFinite (RCOps.im z)) :
    RCOps.toComplex (star z) = (starRingEnd ℂ) (RCOps.toComplex z) := by
  apply Complex.ext
  · simp [re_star]
  · simp [im_star, LawfulRoundingROps.toReal_neg h]

/-- A value with finite imaginary part represents its conditional conjugate: the operand of a
GEMM with conjugation flag `c` represents `starIf c z̃` (on `ℂ`, `star` is `conj`). -/
theorem toComplex_starIf (c : Bool) (z : K) (h : ROps.IsFinite (RCOps.im z)) :
    RCOps.toComplex (starIf c z) = starIf c (RCOps.toComplex z) := by
  cases c
  · rfl
  · simp only [starIf_true, toComplex_star z h, starRingEnd_apply]

end LawfulRoundingRCOps

end NumLean
