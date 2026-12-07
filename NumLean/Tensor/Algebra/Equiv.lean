/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Tensor.LinAlg
public import NumLean.Tensor.Internal.ProductEntries

/-!
# Entry-coordinate equivalences of tensors

The bundled, `K`-linear versions of the canonical entry map `Tensor.equivFun` (`ToRn.lean`):

* `linearEquivFun : Tensor X I ≃ₗ[K] (I → X)`, the entries `x[i]` (`linearEquivFun_apply`), with
  inverse `Tensor.ofFn`; its underlying equivalence is `equivFun` (`linearEquivFun_toEquiv`);
* `matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X`, the entries `A[i, j]` of a matrix tensor
  (`matrixEquiv_apply`), built from `linearEquivFun` by currying.

Through `linearEquivFun`, `Tensor X I` is `Module.Finite` and `Module.Free` over `K` when `X` is
(so `FiniteDimensional` over a field), with `finrank_eq` (`nI * finrank K X`) and the simp lemma
`finrank_scalar` (`finrank K (Tensor K I) = nI`).

* `toEuclidean : Tensor X I → EuclideanSpace X I`, the entries as a point of `ℓ²(I, X)`, which
  needs no algebra, and `euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I`, the isometric
  linear equivalence (`norm_toEuclidean : ‖x.toEuclidean‖ = ‖x‖`, `‖x‖ = √(∑ᵢ ‖x[i]‖²)`), whose inverse is `euclideanEquiv.symm`.
  The Euclidean image of a product has no lemma of its own: rewrite with
  `toEuclidean_eq_toLp_linearEquivFun` and then `matrixEquiv_mulVec` or `matrixEquiv_vecMul`.

All are indexed by the tensor's own index types, so Mathlib's `*ᵥ`, `dotProduct` and `*` act on
their images. `toRealVec_eq_linearEquivFun` and `toRealMatrix_eq_matrixEquiv` relate the exact real
image of `ToRn.lean` to them. The entry lemmas of the products and the `mulVec`/`vecMul`/`mul`
lemmas that follow from them (`matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`) are in
`Tensor/LinAlgLemmas.lean`.

Which map to use for what:

* exact reference of a bound: `‖x.toRn‖` (`‖x.toCn‖` over `ℂ`), which needs only `ToReal`;
* BLAS references: `toRealVec`/`toRealMatrix` with Mathlib's `*ᵥ`, `⬝ᵥ` and `*`;
* Mathlib linear algebra on the exact model: `matrixEquiv`/`linearEquivFun`;
* `ℓ²` geometry: `euclideanEquiv`;
* metric transport (e.g. `CompleteSpace`): `toRnIsometryEquiv` (`Tensor/Algebra/Normed.lean`). It is
  an `≃ᵢ`, not a linear isometry, because `Tensor X I` is a `K`-module, not an `ℝ`-module.

The theorems are in `Tensor/Algebra/EquivLemmas.lean`, in the namespace `Tensor.Lemmas`, except
`Lemmas.norm_toEuclidean`, the proof obligation of `euclideanEquiv`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open TensorRingOps

section Euclidean

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

/-- The entries of a tensor as a point of the Euclidean space `ℓ²(I, X)`. -/
def toEuclidean (x : Tensor X I) : EuclideanSpace X I :=
  WithLp.toLp 2 (equivFun x)

end Euclidean

section LinearEquivFun

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [AddCommMonoid X] [Module K X] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]

/-- The entries of a tensor, `K`-linearly: `Tensor.equivFun` as a linear equivalence. -/
def linearEquivFun : Tensor X I ≃ₗ[K] (I → X) :=
  { equivFun with
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro s x; funext i; simp }

/-- Through the flat coordinates `Fin nI → X`, so that no `Fintype I` is needed. -/
instance instModuleFinite [Module.Finite K X] : Module.Finite K (Tensor X I) :=
  Module.Finite.equiv
    (linearEquivFun.trans (LinearEquiv.funCongrLeft K X (IndexType.equivFin (I := I)).symm)).symm

/-- Through the flat coordinates `Fin nI → X`, so that no `Fintype I` is needed. -/
instance instModuleFree [Module.Free K X] : Module.Free K (Tensor X I) :=
  Module.Free.of_equiv
    (linearEquivFun.trans (LinearEquiv.funCongrLeft K X (IndexType.equivFin (I := I)).symm)).symm

/-- The entries of a matrix tensor as a Mathlib `Matrix`, `K`-linearly. -/
def matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X :=
  linearEquivFun ≪≫ₗ LinearEquiv.curry K X I J ≪≫ₗ Matrix.ofLinearEquiv K

end LinearEquivFun

section EuclideanEquiv

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RCLike K]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr X Ks]
    [HasFlatRepr X Ks nX] [HasFlatRepr.LawfulInner X Ks]
    {I nI} [IndexType I nI] [Fintype I]

/-- The norm of the entries in `ℓ²(I, X)` is the tensor norm: `√(∑ᵢ ‖x[i]‖²) = ‖x‖`. -/
@[simp]
theorem Lemmas.norm_toEuclidean (x : Tensor X I) : ‖x.toEuclidean‖ = ‖x‖ := by
  rw [toEuclidean, PiLp.norm_eq_of_L2, norm_eq_sqrt_sum]
  rfl

variable [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

/-- `Tensor X I` is the Euclidean space `ℓ²(I, X)`: `linearEquivFun` is an isometry for
`‖x‖ = √(∑ᵢ ‖x[i]‖²)` (`norm_toEuclidean`).

`[RCLike K]` is kept although `X`'s own algebra needs only `LawfulAdd` and `LawfulSMul`:
`HasFlatRepr.LawfulInner`, the law that links `‖·‖` on `X` to its flat components, is stated over
Mathlib's `RCLike K`. -/
noncomputable def euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I :=
  { linearEquivFun.trans (WithLp.linearEquiv 2 K (I → X)).symm with
    norm_map' := Lemmas.norm_toEuclidean }

end EuclideanEquiv

end NumLean.Tensor
