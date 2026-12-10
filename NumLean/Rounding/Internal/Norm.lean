/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.Products
public import NumLean.Rounding.Internal.ComplexScalarBounds
public import NumLean.Tensor.Algebra.OpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# The proof of the `rnormSq` and `rnorm` bounds

The proofs of `Tensor.Lemmas.rnormSq_error_le`, `Tensor.Lemmas.rnorm_error_le` and their complex
forms (`NumLean/Rounding/Tensor.lean`), as the theorems of the same names in
`NumLean.Internal.Tensor`. `Tensor.instRNorm` is `rnormSq x = RCOps.re (x.dot x)` and
`rnorm x = ROps.sqrt (rnormSq x)`, `x.dot x` the sesquilinear `tensorDot x.flat id x.flat id` over the
`N = nI * nX` scalar components of `x`. The dot law (`tensorDot_id_error_le`) bounds
`|rnormSq x - s|` with `s = ∑ ‖xₖ‖²` (the `rnormSq` bounds), the square root is correctly
rounded (`sqrt_error_le`), and `LawfulRoundingROps.toReal_sqrt_sub_sqrt_le` (with
`Real.abs_sqrt_sub_sqrt_le_of_perturb`) turns `|s' - s| ≤ γ s + D` into
`|√̃s' - √s| ≤ ((1 + u)(1 + 2 γ) - 1) √s + (1 + u) √(2 D) + η`. The exact norm is `‖toRn x‖`
(`‖toCn x‖` over complex scalars), the square root of the sum of squares of the flat coordinates
(`norm_toRn_sq`).
-/

namespace NumLean.Internal.Tensor

open NumLean.Tensor TensorRingOps IndexType

universe u v

section Real

variable {X : Type u} {I : Type v} {Ks : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [ToReal R] [TensorRingOps Ks R] [LawfulRoundingROps R]
  [LawfulRoundingTensorRingOps Ks R]


omit [LawfulRoundingROps R] in
/-- The proof of `Tensor.Lemmas.rnormSq_error_le` (`Rounding/Tensor.lean`). -/
theorem rnormSq_error_le (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnormSq x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    |toReal (RNorm.rnormSq x : R) - ‖toRn x‖ ^ 2| ≤
      γ * ‖toRn x‖ ^ 2 + Rounding.loopUnderflow u η N := by
  intro N u η γ
  rw [rnormSq_def] at hfin ⊢
  rw [ROps.re_eq] at hfin ⊢
  have hd := LawfulRoundingTensorRingOps.tensorDot_id_error_le (Ks := Ks) (R := R)
    (x.flat : Tensor R (Fin (nI * nX))) x.flat hfin hn
  simp only [← sq, abs_pow, sq_abs, ← flatEquiv_apply, ← norm_toRn_sq] at hd
  exact hd

/-- The proof of `Tensor.Lemmas.rnorm_error_le` (`Rounding/Tensor.lean`). -/
theorem rnorm_error_le (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let D := 2 * Rounding.loopUnderflow u η N
    |toReal (RNorm.rnorm x : R) - ‖toRn x‖| ≤
      ((1 + u) * (1 + 2 * γ) - 1) * ‖toRn x‖ + (1 + u) * Real.sqrt D + η := by
  intro N u η γ D
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hd := rnormSq_error_le x (LawfulRoundingROps.isFinite_sqrt hfin) hn
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (Nat.sub_le _ _) hn
  have key := LawfulRoundingROps.toReal_sqrt_sub_sqrt_le (s := RNorm.rnormSq x)
    (s₀ := ‖toRn x‖ ^ 2) (sq_nonneg _) (Rounding.gamma_nonneg hu hn)
    (Rounding.loopUnderflow_nonneg hu hη hn0) hfin hd
  rw [Real.sqrt_sq (norm_nonneg _)] at key
  exact key

end Real

section Complex

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [RCOps R K] [ToReal R] [TensorRingOps Ks K] [LawfulRoundingROps R]
  [LawfulRoundingComplexTensorRingOps Ks K]


omit [LawfulRoundingROps R] in
/-- The proof of `Tensor.Lemmas.rnormSq_error_le_complex` (`Rounding/Tensor.lean`). -/
theorem rnormSq_error_le_complex (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnormSq x : R))
    (hfin_im : ROps.IsFinite (RCOps.im (x.dot x : K)))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX + 2)) :
    let N := nI * nX
    let γ' := Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (N + 1)
    |toReal (RNorm.rnormSq x : R) - ‖toCn x‖ ^ 2| ≤ γ' * ‖toCn x‖ ^ 2 + cdotAbsErr R N := by
  intro N γ'
  rw [rnormSq_def] at hfin ⊢
  have hd := LawfulRoundingComplexTensorRingOps.tensorDot_id_error_le (Ks := Ks) (K := K)
    (x.flat : Tensor K (Fin (nI * nX))) x.flat ⟨hfin, hfin_im⟩ (by simpa using hn)
  have hconj : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.conj_mul']; push_cast; rfl
  simp only [hconj, ← sq] at hd
  rw [← Complex.ofReal_sum] at hd
  simp only [← flatEquiv_apply, ← norm_toCn_sq] at hd
  have h1 := Complex.abs_re_le_norm (RCOps.toComplex (x.dot x) - ((‖toCn x‖ ^ 2 : ℝ) : ℂ))
  have h2 : (RCOps.toComplex (x.dot x) - ((‖toCn x‖ ^ 2 : ℝ) : ℂ)).re =
      toReal (RCOps.re (x.dot x)) - ‖toCn x‖ ^ 2 := by
    rw [Complex.sub_re, Complex.ofReal_re]; rfl
  rw [h2] at h1
  exact h1.trans hd

/-- The proof of `Tensor.Lemmas.rnorm_error_le_complex` (`Rounding/Tensor.lean`). -/
theorem rnorm_error_le_complex (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hfin_im : ROps.IsFinite (RCOps.im (x.dot x : K)))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX + 2)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ' := Real.sqrt 2 * Rounding.gamma u (N + 1)
    let D := 2 * cdotAbsErr R N
    |toReal (RNorm.rnorm x : R) - ‖toCn x‖| ≤
      ((1 + u) * (1 + 2 * γ') - 1) * ‖toCn x‖ + (1 + u) * Real.sqrt D + η := by
  intro N u η γ' D
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hre := rnormSq_error_le_complex x (LawfulRoundingROps.isFinite_sqrt hfin) hfin_im hn
  have hn1 : Rounding.GammaValid (unitRoundoff R) (nI * nX + 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have key := LawfulRoundingROps.toReal_sqrt_sub_sqrt_le (s := RNorm.rnormSq x)
    (s₀ := ‖toCn x‖ ^ 2) (sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (Rounding.gamma_nonneg hu hn1))
    (cdotAbsErr_nonneg hn0) hfin hre
  rw [Real.sqrt_sq (norm_nonneg _)] at key
  exact key

end Complex

end NumLean.Internal.Tensor
