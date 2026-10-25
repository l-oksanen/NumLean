module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Data.Tensor.Algebra.ToRn
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The tensor norm `rnorm` under rounding

`Tensor.instRNorm` is `rnorm x = ROps.sqrt (RCOps.re (x.dot x))`, `x.dot x` the sesquilinear
`tensorDot x.flat id x.flat id` over the `N = nI * nX` scalar components of `x`. The bound is the
prototype `BLAS.nrm2_err`: the dot law bounds `|fl(x·x) - s|` with `s = ∑ ‖xₖ‖²`, the square root
is correctly rounded (`sqrt_error_le`), and `LawfulRoundingROps.toReal_sqrt_sub_sqrt_le` (with
`Real.abs_sqrt_sub_sqrt_le_of_perturb`) turns `|s' - s| ≤ γ s + D` into
`|√̃s' - √s| ≤ ((1 + u)(1 + 2 γ) - 1) √s + (1 + u) √(2 D) + η`. The result is a **derived theorem**,
not a field of the kernel law classes. The dot law is `tensorDot_id_error_le`, and the exact norm
is `‖toRn x‖` (`‖toCn x‖` over complex scalars), the square root of the sum of squares of the
flat coordinates (`norm_toRn_eq_sqrt`).

* `rnorm_error_le` (real storage scalar `R`, `LawfulRoundingTensorRingOps Ks R`; the real part of a
  real scalar is itself, by the class law `ROps.re_eq`), with
  `N = nI * nX`, `γ = γ_N` and `D = 2 (1 + γ_{N-1}) N η`:
  `|toReal (rnorm x) - ‖toRn x‖| ≤ ((1 + u)(1 + 2 γ) - 1) ‖toRn x‖ + (1 + u) √D + η`;
* `rnorm_error_le_complex` (`LawfulRoundingComplexTensorRingOps Ks K`): the same against
  `‖toCn x‖` with `γ' = √2 γ_{N+1}` for `γ` and `D = 2 cdotAbsErr R N`. The finiteness of the
  imaginary part of `x.dot x` is a separate hypothesis: the finiteness of `rnorm x` only gives the
  real part.
-/

namespace NumLean.Tensor

open Tensor TensorRingOps IndexType

universe u v

section Real

variable {X : Type u} {I : Type v} {Ks : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [ToReal R] [TensorRingOps Ks R] [LawfulRoundingROps R]
  [LawfulRoundingTensorRingOps Ks R]

/-- **Error of `rnorm`** (prototype `BLAS.nrm2_err`), against the exact norm `‖toRn x‖` of the
`N = nI * nX` scalar components: with `u = unitRoundoff R`, `η = underflowBound R`, `γ = γ_N` and
`D = 2 (1 + γ_{N-1}) N η`,
`|rnorm x - ‖x‖| ≤ ((1 + u)(1 + 2 γ) - 1) ‖x‖ + (1 + u) √D + η`. -/
theorem rnorm_error_le (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let D := 2 * (1 + Rounding.gamma u (N - 1)) * N * η
    |toReal (RNorm.rnorm x : R) - ‖toRn x‖| ≤
      ((1 + u) * (1 + 2 * γ) - 1) * ‖toRn x‖ + (1 + u) * Real.sqrt D + η := by
  intro N u η γ D
  rw [rnorm_def] at hfin ⊢
  rw [ROps.re_eq] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hd := LawfulRoundingTensorRingOps.tensorDot_id_error_le (Ks := Ks) (R := R)
    (x.flat : Tensor R (Fin (nI * nX))) x.flat hdfin hn
  simp only [← sq, abs_pow, sq_abs, ← flatEquiv_apply, ← norm_toRn_sq] at hd
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (Nat.sub_le _ _) hn
  have key := LawfulRoundingROps.toReal_sqrt_sub_sqrt_le (s := x.dot x) (s₀ := ‖toRn x‖ ^ 2)
    (sq_nonneg _) (Rounding.gamma_nonneg hu hn)
    (Rounding.loopUnderflow_nonneg hu hη hn0) hfin hd
  rw [Real.sqrt_sq (norm_nonneg _)] at key
  have hD : D = 2 * Rounding.loopUnderflow u η (nI * nX) := by
    simp only [D, Rounding.loopUnderflow]; ring
  rw [hD]
  exact key

end Real

section Complex

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [RCOps R K] [ToReal R] [TensorRingOps Ks K] [LawfulRoundingROps R]
  [LawfulRoundingComplexTensorRingOps Ks K]

/-- **Error of `rnorm` over complex scalars**, against `‖toCn x‖`: with `γ' = √2 γ_{N+1}`,
`D = 2 cdotAbsErr R N`, `u = unitRoundoff R` and `η = underflowBound R`,
`|rnorm x - ‖x‖| ≤ ((1 + u)(1 + 2 γ') - 1) ‖x‖ + (1 + u) √D + η`.

The finiteness of `rnorm x` only gives that of the real part of `x.dot x`; the imaginary part
enters the norm of the complex error of the dot product, so its finiteness is a separate
hypothesis `hfin_im`. -/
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
  rw [rnorm_def] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hd := LawfulRoundingComplexTensorRingOps.tensorDot_id_error_le (Ks := Ks) (K := K)
    (x.flat : Tensor K (Fin (nI * nX))) x.flat ⟨hdfin, hfin_im⟩ (by simpa using hn)
  have hconj : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.conj_mul']; push_cast; rfl
  simp only [hconj, ← sq] at hd
  rw [← Complex.ofReal_sum] at hd
  simp only [← flatEquiv_apply, ← norm_toCn_sq] at hd
  have hre : |toReal (RCOps.re (x.dot x)) - ‖toCn x‖ ^ 2| ≤ γ' * ‖toCn x‖ ^ 2 + cdotAbsErr R N := by
    have h1 := Complex.abs_re_le_norm (RCOps.toComplex (x.dot x) - ((‖toCn x‖ ^ 2 : ℝ) : ℂ))
    have h2 : (RCOps.toComplex (x.dot x) - ((‖toCn x‖ ^ 2 : ℝ) : ℂ)).re =
        toReal (RCOps.re (x.dot x)) - ‖toCn x‖ ^ 2 := by
      rw [Complex.sub_re, Complex.ofReal_re]; rfl
    rw [h2] at h1
    exact h1.trans hd
  have hn1 : Rounding.GammaValid (unitRoundoff R) (nI * nX + 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have key := LawfulRoundingROps.toReal_sqrt_sub_sqrt_le (s := RCOps.re (x.dot x))
    (s₀ := ‖toCn x‖ ^ 2) (sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (Rounding.gamma_nonneg hu hn1))
    (cdotAbsErr_nonneg hn0) hfin hre
  rw [Real.sqrt_sq (norm_nonneg _)] at key
  exact key

end Complex

end NumLean.Tensor
