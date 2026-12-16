/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import NumLean.Algebra.Module
public import NumLean.Scalar.Bridge.RCLike

/-!
# The scalars `ℝ` and `ℂ`

Tier 1. The operations classes of the scalars of the exact model: `ROps ℝ` and `LawfulROps ℝ`
(`instROpsReal`, `instLawfulROpsReal`), whose functions are Mathlib's real functions and which are
the reference semantics of the rounded scalars; `RCOps ℝ ℂ` with `ComplexPairOps ℝ ℂ` and
`ComplexOf ℝ ℂ`; `Axpy` and `LawfulAxpy` at `ℝ` and `ℂ`; `LawfulRCOps ℂ`; and `LawfulRNorm` at `ℝ` and `ℂ`. The `ROps ℝ` instance
is built from the `RCLike` bridge (`instRCOpsOfRCLike`, `Scalar/Bridge/RCLike.lean`), so it comes
first.

`RCOps ℝ ℂ` is `instRCOpsRealComplex` (`make = Complex.mk`, `re = Complex.re`, …; downstream code
relies on these). Instance search always takes it for `RCOps ?R ℂ` (it is tried before the generic
`instRCOpsOfRCLike`, and an answer of the same type is never revisited), so its laws are stated
here: with them `ℂ^[I]` gets the tensor norm, `NormedAddCommGroup`, `CompleteSpace` and, with
Mathlib's `RCLike ℂ`, `InnerProductSpace ℂ` (`Tensor/Algebra/Normed.lean`, `NormedRCLike.lean`).
The map `toReal` and all laws not mentioning the order, `make`, `algebraMap` or the complex
functions are those of
`instRCOpsOfRCLike`.

Other modules that complete the scalar `ℝ`:
* `NumLean/Scalar/Real/Storage.lean`: the storage `Array ℝ` and `Array ℂ` of tensors
  (`HasDefaultFlatRepr`). It imports `Storage/HasFlatRepr.lean`, which `Real.lean` cannot.
* `NumLean/Kernel/Host/Model.lean`: `RealModelOps ℝ (Array ℝ)` and `ComplexModelOps ℝ ℂ (Array ℂ)`.
* `NumLean/Rounding/ScalarInstances.lean`, `NumLean/Rounding/Instances.lean`: the rounding instances of `ℝ`.
* `NumLean/Scalar/RealLemmas.lean`: the lemmas, among them `RCOps.cexp_real … RCOps.carg_real`
  (the complex functions of `ℝ` are the real ones) and `RCOps.toComplex_eq_self`.
-/

@[expose] public section

namespace NumLean

noncomputable instance (priority := 50) instROpsReal : ROps ℝ where
  toRCOps := instRCOpsOfRCLike (K := ℝ)
  exp := Real.exp
  sin := Real.sin
  cos := Real.cos
  pow x y := x ^ y
  log := Real.log
  sqrt := Real.sqrt
  fma x y z := x * y + z
  floor x := (⌊x⌋ : ℝ)
  ceil x := (⌈x⌉ : ℝ)
  round x := (realRound x : ℝ)
  floorInt := Int.floor
  cellIndex x n := ⟨(max 0 (min ⌊x⌋ (n : ℤ))).toNat, by omega⟩
  minSubnormal := 0
  acos := Real.arccos
  asin := Real.arcsin
  atan := Real.arctan
  atan2 := realAtan2
  pi := Real.pi
  tan := Real.tan
  sinh := Real.sinh
  cosh := Real.cosh
  tanh := Real.tanh
  asinh := Real.arsinh
  acosh := Real.arcosh
  atanh := Real.artanh
  exp2 x := (2 : ℝ) ^ x
  log2 := Real.logb 2
  log10 := Real.logb 10
  cbrt := realCbrt
  abs x := |x|
  max := Max.max
  min := Min.min
  isNaN _ := false
  isFinite _ := true
  isInf _ := false
  machinePrec := 0
  im_eq_zero _ := rfl
  make_eq x y := by
    change (algebraMap ℝ ℝ) x + (algebraMap ℝ ℝ) y * RCLike.I = x
    simp [RCLike.I_to_real]
  I_eq_zero := by
    change RCLike.I = 0
    exact RCLike.I_to_real

noncomputable instance (priority := 50) instLawfulROpsReal :
    LawfulROps ℝ where
  toLawfulRCOps := instLawfulRCOpsOfRCLike (K := ℝ)
  algebraMap_eq _ := rfl
  smul_eq_mul _ _ := rfl
  star_eq _ := rfl
  toReal_bijective := Function.bijective_id
  rnorm_ofReal x := rfl
  toReal_mul _ _ := rfl
  toReal_machinePrec := rfl
  exp_eq_ofReal _ := rfl
  sin_eq_ofReal _ := rfl
  cos_eq_ofReal _ := rfl
  pow_eq_ofReal _ _ := rfl
  log_eq_ofReal _ := rfl
  sqrt_eq_ofReal _ := rfl
  toReal_fma _ _ _ := rfl
  toReal_floor _ := rfl
  toReal_ceil _ := rfl
  toReal_round _ := rfl
  floorInt_eq _ := rfl
  cellIndex_eq x n := by
    change (((max 0 (min ⌊x⌋ (n : ℤ))).toNat : ℕ) : ℤ) = max 0 (min ⌊x⌋ (n : ℤ))
    omega
  toReal_minSubnormal := rfl
  acos_eq_ofReal _ := rfl
  asin_eq_ofReal _ := rfl
  atan_eq_ofReal _ := rfl
  atan2_eq_ofReal _ _ := rfl
  pi_eq_ofReal := rfl
  tan_eq_ofReal _ := rfl
  sinh_eq_ofReal _ := rfl
  cosh_eq_ofReal _ := rfl
  tanh_eq_ofReal _ := rfl
  asinh_eq_ofReal _ := rfl
  acosh_eq_ofReal _ := rfl
  atanh_eq_ofReal _ := rfl
  exp2_eq_ofReal _ := rfl
  log2_eq_ofReal _ := rfl
  log10_eq_ofReal _ := rfl
  cbrt_eq_ofReal _ := rfl
  toReal_abs _ := rfl
  toReal_max _ _ := rfl
  toReal_min _ _ := rfl
  isNaN_eq_false _ := rfl
  isFinite _ := rfl
  isInf_eq_false _ := rfl


noncomputable instance : RCOps Real Complex where
  le z w := z.re ≤ w.re ∧ z.im = w.im
  lt z w := z.re < w.re ∧ z.im = w.im
  decLe := inferInstance
  decLt := inferInstance
  smul r z := r • z
  algebraMap r := r
  make := Complex.mk
  re := Complex.re
  im := Complex.im
  I := Complex.I
  cexp := Complex.exp
  csin := Complex.sin
  ccos := Complex.cos
  cpow x y := x ^ y
  clog := Complex.log
  csqrt := complexSqrt
  ctan := Complex.tan
  csinh := Complex.sinh
  ccosh := Complex.cosh
  ctanh := Complex.tanh
  cabs z := ‖z‖
  carg := Complex.arg

instance : ComplexPairOps Real Complex where

instance : ComplexOf ℝ ℂ where

noncomputable instance : Axpy ℝ ℝ := Axpy.ofSMulAdd ℝ ℝ

instance : LawfulAxpy ℝ ℝ := Axpy.lawfulAxpy_ofSMulAdd ℝ ℝ

noncomputable instance : Axpy ℂ ℂ := Axpy.ofSMulAdd ℂ ℂ

instance : LawfulAxpy ℂ ℂ := Axpy.lawfulAxpy_ofSMulAdd ℂ ℂ

noncomputable instance instLawfulRCOpsRealComplex : LawfulRCOps (R := ℝ) ℂ :=
  { instLawfulRCOpsOfRCLike (K := ℂ) with
    le_refl z := ⟨le_refl _, rfl⟩
    le_trans z w u hzw hwu := ⟨hzw.1.trans hwu.1, hzw.2.trans hwu.2⟩
    lt_iff_le_not_ge z w := by
      change (z.re < w.re ∧ z.im = w.im) ↔
        (z.re ≤ w.re ∧ z.im = w.im) ∧ ¬(w.re ≤ z.re ∧ w.im = z.im)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.le, h2⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨lt_of_le_of_ne h1 fun h => h3 ⟨h.ge, h2.symm⟩, h2⟩
    le_antisymm z w hzw hwz := Complex.ext (le_antisymm hzw.1 hwz.1) hzw.2
    re_add_im_algebraMap z := Complex.re_add_im z
    re_zero := rfl
    re_add _ _ := rfl
    im_zero := rfl
    im_add _ _ := rfl
    ofReal_re_algebraMap _ := rfl
    ofReal_im_algebraMap _ := rfl
    conj_re _ := rfl
    le_iff_re_im := Iff.rfl
    cexp_eq_ofComplex _ := rfl
    csin_eq_ofComplex _ := rfl
    ccos_eq_ofComplex _ := rfl
    cpow_eq_ofComplex _ _ := rfl
    clog_eq_ofComplex _ := rfl
    csqrt_eq_ofComplex _ := rfl
    ctan_eq_ofComplex _ := rfl
    csinh_eq_ofComplex _ := rfl
    ccosh_eq_ofComplex _ := rfl
    ctanh_eq_ofComplex _ := rfl
    cabs_eq _ := rfl
    carg_eq _ := rfl }

/-- `ℝ` as a normed space over itself: `‖x‖₂ = ‖x‖` and `‖x‖₂² = ‖x‖ ^ 2` by definition
(`= |x|` and `= x ^ 2` by the simp lemmas `RNorm.rnorm_real_eq_abs`, `RNorm.rnormSq_real_eq_sq`). -/
instance instLawfulRNormReal : LawfulRNorm ℝ where
  rnorm_sq _ := rfl
  rnorm_add_le := norm_add_le
  rnorm_smul c v := by
    change ‖c * v‖ = |c| * ‖v‖
    rw [norm_mul, Real.norm_eq_abs]
  continuous_rnorm := continuous_norm

/-- `ℂ` as a normed space over `ℝ`: `‖z‖₂ = ‖z‖`, `‖z‖₂² = ‖z‖ ^ 2`. -/
instance instLawfulRNormComplex : LawfulRNorm ℂ where
  rnorm_sq _ := rfl
  rnorm_add_le := norm_add_le
  rnorm_smul c v := by
    change ‖c • v‖ = |c| * ‖v‖
    rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := continuous_norm

end NumLean
