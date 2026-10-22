module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The tensor norm `rnorm` under rounding

`Tensor.instRNorm` is `rnorm x = ROps.sqrt (RCOps.re (x.dot x))`, `x.dot x` the sesquilinear
`tensorDot x.flat id x.flat id` over the `N = nI * nX` scalar components of `x`. The bound is the
prototype `BLAS.nrm2_err`: the dot law bounds `|fl(x·x) - s|` with `s = ∑ ‖xₖ‖²`, the square root
is correctly rounded (`sqrt_error_le`), and `Real.abs_sqrt_sub_sqrt_le_of_perturb` turns
`|s' - s| ≤ γ s + D` into `|√s' - √s| ≤ 2 γ √s + √(2 D)`. The result is a **derived theorem**, not a
field of the kernel law classes.

* `rnorm_error_le` (real storage scalar `R`, `LawfulRoundingTensorRingOps Ks R`, `re a = a`):
  `|toReal (rnorm x) - √s| ≤ (2 γ N + u (1 + 2 γ N)) √s + (1 + u) √(2 (1 + γ(N-1)) N η) + η`;
* `rnorm_error_le_complex` (`LawfulRoundingComplexTensorRingOps Ks K`, `s = ∑ ‖x̃ₖ‖²`): the same with
  `γ' = √2 γ(N+1)` for `γ N` and `D = √2 (1 + γ(N-1)) N (2 (1 + u) η)`. The finiteness of the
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

theorem rnorm_error_le (x : Tensor X I)
    (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    |toReal (RNorm.rnorm x : R) -
        Real.sqrt (∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2)| ≤
      (2 * Rounding.gamma (unitRoundoff R) (nI * nX) +
          unitRoundoff R * (1 + 2 * Rounding.gamma (unitRoundoff R) (nI * nX))) *
        Real.sqrt (∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2) +
      (1 + unitRoundoff R) *
        Real.sqrt (2 * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) (nI * nX)) +
      underflowBound R := by
  rw [rnorm_def] at hfin ⊢
  rw [ROps.re_eq] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hsq := LawfulRoundingROps.sqrt_error_le hfin
  have hd := LawfulRoundingTensorRingOps.tensorDot_id_error_le (Ks := Ks) (R := R)
    (x.flat : Tensor R (Fin (nI * nX))) x.flat hdfin hn
  simp only [← sq, abs_pow, sq_abs] at hd
  set s₀ := ∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2 with hs₀
  have hd' : |toReal (x.dot x) - s₀| ≤
      Rounding.gamma (unitRoundoff R) (nI * nX) * s₀ +
        Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) (nI * nX) := hd
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (Nat.sub_le _ _) hn
  have hs₀' : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ := Rounding.gamma_nonneg hu hn
  have hγ0 := Rounding.gamma_nonneg hu hn0
  have hD := Rounding.loopUnderflow_nonneg hu hη hn0
  have hp := Real.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀' hγ hD hd'
  set E := 2 * Rounding.gamma (unitRoundoff R) (nI * nX) * Real.sqrt s₀ +
    Real.sqrt (2 * (Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) (nI * nX)))
  set s := toReal (x.dot x)
  have hss : Real.sqrt s ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt (x.dot x)) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt (x.dot x)) - Real.sqrt s| + |Real.sqrt s - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : unitRoundoff R * Real.sqrt s ≤ unitRoundoff R * (Real.sqrt s₀ + E) :=
    mul_le_mul_of_nonneg_left hss hu
  have hS := Real.sqrt_nonneg s₀
  have hSD := Real.sqrt_nonneg (2 * (Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) (nI * nX)))
  nlinarith

end Real

section Complex

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [RCOps R K] [ToReal R] [TensorRingOps Ks K] [LawfulRoundingROps R]
  [LawfulRoundingComplexTensorRingOps Ks K]

theorem rnorm_error_le_complex (x : Tensor X I)
    (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hfin_im : ROps.IsFinite (RCOps.im (x.dot x : K)))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX + 2)) :
    |toReal (RNorm.rnorm x : R) -
        Real.sqrt (∑ k : Fin (nI * nX),
          ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2)| ≤
      (2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)) +
          unitRoundoff R * (1 + 2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)))) *
        Real.sqrt (∑ k : Fin (nI * nX),
          ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2) +
      (1 + unitRoundoff R) * Real.sqrt (2 * cdotAbsErr R (nI * nX)) + underflowBound R := by
  rw [rnorm_def] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hsq := LawfulRoundingROps.sqrt_error_le hfin
  have hd := LawfulRoundingComplexTensorRingOps.tensorDot_id_error_le (Ks := Ks) (K := K)
    (x.flat : Tensor K (Fin (nI * nX))) x.flat ⟨hdfin, hfin_im⟩ (by simpa using hn)
  set s₀ := ∑ k : Fin (nI * nX), ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2
    with hs₀
  have hd' : ‖RCOps.toComplex (x.dot x) - (s₀ : ℂ)‖ ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1) * s₀ +
        cdotAbsErr R (nI * nX) := by
    have hconj : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.conj_mul']; push_cast; rfl
    simp only [hconj, ← sq] at hd
    rw [← Complex.ofReal_sum] at hd
    exact hd
  have hre' : |toReal (RCOps.re (x.dot x)) - s₀| ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1) * s₀ +
        cdotAbsErr R (nI * nX) := by
    refine le_trans ?_ hd'
    have := Complex.abs_re_le_norm (RCOps.toComplex (x.dot x) - (s₀ : ℂ))
    simpa [RCOps.toComplex] using this
  have hn1 : Rounding.GammaValid (unitRoundoff R) (nI * nX + 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have hn0 : Rounding.GammaValid (unitRoundoff R) (nI * nX - 1) :=
    Rounding.GammaValid.mono hu (by omega) hn
  have hs₀' : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ := mul_nonneg (Real.sqrt_nonneg 2) (Rounding.gamma_nonneg hu hn1)
  have hγ0 := Rounding.gamma_nonneg hu hn0
  have hD : 0 ≤ cdotAbsErr R (nI * nX) := cdotAbsErr_nonneg hn0
  have hp := Real.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀' hγ hD hre'
  set E := 2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)) * Real.sqrt s₀ +
    Real.sqrt (2 * cdotAbsErr R (nI * nX))
  set s := toReal (RCOps.re (x.dot x))
  have hss : Real.sqrt s ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt (RCOps.re (x.dot x))) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt (RCOps.re (x.dot x))) - Real.sqrt s| + |Real.sqrt s - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : unitRoundoff R * Real.sqrt s ≤ unitRoundoff R * (Real.sqrt s₀ + E) :=
    mul_le_mul_of_nonneg_left hss hu
  have hS := Real.sqrt_nonneg s₀
  have hSD := Real.sqrt_nonneg (2 * (cdotAbsErr R (nI * nX)))
  nlinarith

end Complex

end NumLean.Tensor
