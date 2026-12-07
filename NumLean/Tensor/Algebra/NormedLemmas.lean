/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.NormedRCLike

/-!
# Lemmas of the normed tensors

`dot_zero_left`, the simp lemmas of `toRnIsometryEquiv`, and the continuity of the entries
(`dist_getElem_le_dist`, `continuous_getElem`), for `Tensor/Algebra/Normed.lean` and
`Tensor/Algebra/NormedRCLike.lean`.
-/

@[expose] public section

/-! ### Lemmas of `Tensor/Algebra/NormedRCLike.lean` -/


namespace NumLean.Tensor.Lemmas

open Tensor


variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

open TensorRingOps

/-! #### `NormedSpace`/`InnerProductSpace` over a Mathlib `RCLike` scalar (`ℝ`, `ℂ`) -/

section NormedRCLike

/- The ops of `K` (`RingOps`, `Star`, `RCOps ℝ K` and its laws) are Mathlib's, through the global
Mathlib→Ops instances. -/
variable [RCLike K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- `⟪x, y⟫ = ∑ᵢ ⟪xᵢ, yᵢ⟫` for entries `X` with an inner product compatible with the flat
representation. -/
theorem inner_eq_sum_inner [Fintype I] [NormedAddCommGroup X] [InnerProductSpace K X]
    [@HasFlatRepr.LawfulInner X Ks K nX _ _ _ _] (x y : Tensor X I) :
    inner K x y = ∑ i : I, inner K x[i] y[i] := by
  change x.dot y = _
  rw [dot_eq_sum_data, sum_fin_flat (I := I)]
  apply Fintype.sum_congr
  intro i
  rw [HasFlatRepr.LawfulInner.inner_eq_sum (Ks := Ks) (K := K) (nX := nX)]
  apply Fintype.sum_congr
  intro j
  simp only [getComp_getElem_eq_get]
  rfl

end NormedRCLike

/-- `⟪x, y⟫ = ∑ᵢ star xᵢ * yᵢ` for a tensor of `RCLike` scalars (e.g. `ℂ^[I]`). -/
theorem inner_eq_sum_star [Fintype I] {𝕜 : Type} {𝕜s : Type} [RCLike 𝕜] [HasDefaultFlatRepr 𝕜 𝕜s]
    [ArrayType 𝕜s 𝕜] [TensorRingOps 𝕜s 𝕜] [LawfulTensorRingOps 𝕜s 𝕜]
    [HasFlatRepr.LawfulInner 𝕜 𝕜s] (x y : Tensor 𝕜 I) :
    inner 𝕜 x y = ∑ i : I, star x[i] * y[i] := by
  rw [inner_eq_sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

section NormedX

/-! ### `‖x‖ = √(∑ ‖xᵢ‖²)` and the Euclidean picture, for `X` with a compatible Mathlib inner
product (`Tensor X I` carries `instInnerProductSpaceRCLike`) -/

variable [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr K Ks]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
  [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] [HasFlatRepr.LawfulInner X Ks]

omit [HasFlatRepr.LawfulAddGroupOps X Ks] in
theorem norm_eq_sqrt_sum [Fintype I] (xs : Tensor X I) : ‖xs‖ = Real.sqrt (∑ i : I, ‖xs[i]‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg xs), @norm_sq_eq_re_inner K, inner_eq_sum_inner, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (@norm_sq_eq_re_inner K _ _ _ _ xs[i]).symm

end NormedX

end NumLean.Tensor.Lemmas

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open NumLean.Tensor.Lemmas

open Tensor


variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

open TensorRingOps

section Normed

variable [HasDefaultFlatRepr K Ks]

variable {R : Type} [ROps R] [RCOps R K] [ToReal R] [LawfulROps R] [LawfulRCOps (R := R) K]

variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

omit [LawfulROps R] in
open scoped Bridge in
@[simp]
theorem Lemmas.dot_zero_left (y : Tensor X I) : (0 : Tensor X I).dot (R := K) y = 0 := by
  have h : star (0 : K) = 0 := by
    simpa [LawfulRCOps.starAddMonoidHom_apply] using
      map_zero (LawfulRCOps.starAddMonoidHom (R := R) (K := K))
  rw [dot_eq_sum_data]; simp [h]

end Normed

section NormedReal

section Map

variable [ROps K] [ToReal K] [LawfulROps K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

@[simp]
theorem Lemmas.toRnIsometryEquiv_apply (x : Tensor X I) : toRnIsometryEquiv x = x.toRn := rfl

@[simp]
theorem Lemmas.toRnIsometryEquiv_symm_apply (w : EuclideanSpace ℝ (Fin (nI * nX))) :
    (toRnIsometryEquiv.symm w : Tensor X I) = fromRn w := rfl

end Map

end NormedReal

section NormedX

variable [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr K Ks]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
  [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] [HasFlatRepr.LawfulInner X Ks]

theorem Lemmas.dist_getElem_le_dist (i : I) (xs ys : Tensor X I) : dist xs[i] ys[i] ≤ dist xs ys := by
  let := IndexType.fintype I
  classical
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_sum]
  simp only [getElem_sub]
  exact Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖xs[j] - ys[j]‖) (Finset.mem_univ i)

theorem Lemmas.continuous_getElem (i : I) : Continuous fun xs : Tensor X I ↦ xs[i] := by
  let := IndexType.fintype I
  rw [Metric.continuous_iff]
  intro xs ε hε
  refine ⟨ε, hε, ?_⟩
  intro ys hys
  exact lt_of_le_of_lt (dist_getElem_le_dist (i := i) ys xs) hys

end NormedX

end NumLean.Tensor
