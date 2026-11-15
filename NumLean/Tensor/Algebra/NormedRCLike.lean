module

public import NumLean.Tensor.Algebra.Normed

/-!
# Normed tensors over a Mathlib `RCLike` scalar

`NormedSpace K` and `InnerProductSpace K` on `Tensor X I` over a Mathlib `[RCLike K]` (`ℝ`, `ℂ`):
`instNormedSpaceRCLike`, `instInnerProductSpaceRCLike` (Mathlib's own `RCLike K`, see the design
notes of `Tensor/Algebra/Normed.lean`; at `ℝ` it is the `InnerProductSpace` found, ahead of
`instInnerProductSpace`), the instances `instLawfulRNorm` and `instLawfulRNormInner`, and the entry
formulas `inner_eq_sum_inner : ⟪x, y⟫ = ∑ᵢ ⟪xᵢ, yᵢ⟫`, `inner_eq_sum_star` and
`norm_eq_sqrt_sum : ‖x‖ = √(∑ᵢ ‖xᵢ‖²)`. The other lemmas are in `Tensor/Algebra/NormedLemmas.lean`.

Instances (here):
* `instNormedSpaceRCLike`: `NormedSpace K (Tensor X I)` for a Mathlib `RCLike K`;
* `instInnerProductSpaceRCLike`: `InnerProductSpace K (Tensor X I)`, the one found at `ℝ` and `ℂ`;
* `instLawfulRNorm`, `instLawfulRNormInner`: the laws of `rnorm` against the scalar's norm and
  inner product.
-/

@[expose] public section

namespace NumLean.Tensor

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

/-- `NormedSpace K` over Mathlib's normed field of an `RCLike K`. -/
noncomputable instance instNormedSpaceRCLike : NormedSpace K (Tensor X I) :=
  { (instModule : Module K (Tensor X I)) with
    norm_smul_le := by
      intro a x
      rw [norm_smul_eq]
      rfl }

/-- `InnerProductSpace K` over a Mathlib `RCLike K` (e.g. `ℂ^[I]`), `inner := dot`. -/
noncomputable instance instInnerProductSpaceRCLike : InnerProductSpace K (Tensor X I) :=
  { (instNormedSpaceRCLike : NormedSpace K (Tensor X I)) with
    toInner := instInnerTensor
    norm_sq_eq_re_inner := norm_sq_eq_toReal_re_inner
    conj_inner_symm := star_inner
    add_left := dot_add_left
    smul_left := fun x y r => dot_smul_left r x y }

/-- `⟪x, y⟫ = ∑ᵢ ⟪xᵢ, yᵢ⟫` for entries `X` with an inner product compatible with the flat
representation. -/
theorem inner_eq_sum_inner [NormedAddCommGroup X] [InnerProductSpace K X]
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

/-- Tensors over an `RCLike` storage scalar `K` (`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`,
`ℂ^[I]`): `rnorm` is the Mathlib norm.

The arguments `Module ℝ (Tensor X I)` and `IsScalarTower ℝ K (Tensor X I)` are there because a
generic `RCLike K` gives no `SMul ℝ (Tensor X I)`; the real scalars act through them. At `ℝ` they
are the tensor's own `Module ℝ`, at `ℂ` they are Mathlib's `Module.complexToReal` with its scalar
tower. -/
instance instLawfulRNorm [Module ℝ (Tensor X I)] [IsScalarTower ℝ K (Tensor X I)] :
    LawfulRNorm (Tensor X I) where
  rnorm_add_le u v := norm_add_le (E := Tensor X I) u v
  rnorm_smul c v := by
    change ‖c • v‖ = |c| * ‖v‖
    rw [← algebraMap_smul K c v, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal]
  continuous_rnorm := by
    have : (RNorm.rnorm : Tensor X I → ℝ) = fun w => ‖w‖ := funext fun _ => rfl
    rw [this]; exact continuous_norm

/-- `rnorm` is the Hilbert norm of the tensor inner product (`AdjointSpace K (Tensor X I)` comes
from `instInnerProductSpaceRCLike` through the generic instance
`NumLean.instAdjointSpaceOfInnerProductSpace`). -/
instance instLawfulRNormInner : LawfulRNormInner K (Tensor X I) where
  rnorm_eq_norm₂ v := (norm₂_eq_norm (𝕜 := K) v).symm

end NormedRCLike

/-- `⟪x, y⟫ = ∑ᵢ star xᵢ * yᵢ` for a tensor of `RCLike` scalars (e.g. `ℂ^[I]`). -/
theorem inner_eq_sum_star {𝕜 : Type} {𝕜s : Type} [RCLike 𝕜] [HasDefaultFlatRepr 𝕜 𝕜s]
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
theorem norm_eq_sqrt_sum (xs : Tensor X I) : ‖xs‖ = Real.sqrt (∑ i : I, ‖xs[i]‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg xs), @norm_sq_eq_re_inner K, inner_eq_sum_inner, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (@norm_sq_eq_re_inner K _ _ _ _ xs[i]).symm

end NormedX

end NumLean.Tensor
