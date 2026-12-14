/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Bridge.RCLike
public import NumLean.Scalar.Real

/-!
# Lemmas on the real and complex scalar instances

Tier 2. The complex functions of the `ℝ` instance are Mathlib's real functions
(`RCOps.cexp_real`, …, `RCOps.carg_real`), through `complexToRCLike_real` and
`rclikeToComplex_real`; on `ℂ` over `ℝ` the translations `RCOps.toComplex` and `RCOps.ofComplex` are
the identity (`RCOps.toComplex_eq_self`, `RCOps.ofComplex_eq_self`). The norms of the scalars:
`‖a‖₂ = |a|`, `‖a‖₂² = a ^ 2` at `ℝ` and `‖z‖₂ = ‖z‖`, `‖z‖₂² = ‖z‖ ^ 2` at `ℂ` (`@[simp]`). The instances are in
`NumLean/Scalar/Real.lean`, the bridge in `NumLean/Scalar/Bridge/RCLike.lean`.
-/

@[expose] public section

namespace NumLean

/-! The complex functions of the `ℝ` instance are the real parts of Mathlib's complex functions on
the real line, which are the real functions (also for negative arguments: `Real.log x = log |x|`
and `Real.sqrt x = 0` are the real parts of the principal branches). The float instances use the
real functions directly, NaN where those are. -/

theorem complexToRCLike_real (z : ℂ) : complexToRCLike (K := ℝ) z = z.re := by
  simp [complexToRCLike, RCLike.I_to_real]

theorem rclikeToComplex_real (x : ℝ) : rclikeToComplex x = (x : ℂ) := by
  apply Complex.ext <;> simp [rclikeToComplex]

namespace RCOps
theorem cexp_real (x : ℝ) : RCOps.cexp (R := ℝ) x = Real.exp x := by
  change complexToRCLike (Complex.exp (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem csin_real (x : ℝ) : RCOps.csin (R := ℝ) x = Real.sin x := by
  change complexToRCLike (Complex.sin (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_sin, Complex.ofReal_re]

theorem ccos_real (x : ℝ) : RCOps.ccos (R := ℝ) x = Real.cos x := by
  change complexToRCLike (Complex.cos (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_cos, Complex.ofReal_re]

theorem cpow_real (x y : ℝ) : RCOps.cpow (R := ℝ) x y = x ^ y := by
  change complexToRCLike (Complex.cpow (rclikeToComplex x) (rclikeToComplex y)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, rclikeToComplex_real, Real.rpow_def]
  rfl

theorem clog_real (x : ℝ) : RCOps.clog (R := ℝ) x = Real.log x := by
  change complexToRCLike (Complex.log (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, Complex.log_ofReal_re]

theorem csqrt_real (x : ℝ) : RCOps.csqrt (R := ℝ) x = Real.sqrt x := by
  change complexToRCLike (complexSqrt (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, complexSqrt,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.cpow_ofReal_re]
  rcases lt_or_ge x 0 with hx | hx
  · rw [Complex.arg_ofReal_of_neg hx, Real.sqrt_eq_zero'.mpr hx.le]
    simp [show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
  · rw [Complex.arg_ofReal_of_nonneg hx, Real.sqrt_eq_rpow]
    simp [abs_of_nonneg hx]

theorem ctan_real (x : ℝ) : RCOps.ctan (R := ℝ) x = Real.tan x := by
  change complexToRCLike (Complex.tan (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_tan, Complex.ofReal_re]

theorem csinh_real (x : ℝ) : RCOps.csinh (R := ℝ) x = Real.sinh x := by
  change complexToRCLike (Complex.sinh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_sinh, Complex.ofReal_re]

theorem ccosh_real (x : ℝ) : RCOps.ccosh (R := ℝ) x = Real.cosh x := by
  change complexToRCLike (Complex.cosh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_cosh, Complex.ofReal_re]

theorem ctanh_real (x : ℝ) : RCOps.ctanh (R := ℝ) x = Real.tanh x := by
  change complexToRCLike (Complex.tanh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_tanh, Complex.ofReal_re]

theorem cabs_real (x : ℝ) : RCOps.cabs (R := ℝ) x = |x| := by
  change ‖rclikeToComplex x‖ = _
  rw [rclikeToComplex_real, Complex.norm_real, Real.norm_eq_abs]

theorem carg_real (x : ℝ) : RCOps.carg (R := ℝ) x = if x < 0 then Real.pi else 0 := by
  change Complex.arg (rclikeToComplex x) = _
  rw [rclikeToComplex_real]
  split_ifs with hx
  · exact Complex.arg_ofReal_of_neg hx
  · exact Complex.arg_ofReal_of_nonneg (not_lt.mp hx)
end RCOps

/-- On `ℂ` over `ℝ`, `toComplex` is the identity. -/
@[simp] theorem RCOps.toComplex_eq_self (z : ℂ) : RCOps.toComplex z = z := rfl

/-- On `ℂ` over `ℝ`, `ofComplex` is the identity (`make` is `Complex.mk`, so this is eta). -/
@[simp] theorem RCOps.ofComplex_eq_self (z : ℂ) : (RCOps.ofComplex z : ℂ) = z := rfl

/-- The norm of a real scalar is its absolute value. -/
@[simp] theorem RNorm.rnorm_real_eq_abs (a : ℝ) : ‖a‖₂ = |a| := Real.norm_eq_abs a

/-- The squared norm of a real scalar is its square. -/
@[simp] theorem RNorm.rnormSq_real_eq_sq (a : ℝ) : ‖a‖₂² = a ^ 2 := by
  show ‖a‖ ^ 2 = a ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- The norm of a complex scalar is Mathlib's norm. -/
@[simp] theorem RNorm.rnorm_complex_eq_norm (z : ℂ) : ‖z‖₂ = ‖z‖ := rfl

/-- The squared norm of a complex scalar is Mathlib's squared norm. -/
@[simp] theorem RNorm.rnormSq_complex_eq_norm_sq (z : ℂ) : ‖z‖₂² = ‖z‖ ^ 2 := rfl

end NumLean
