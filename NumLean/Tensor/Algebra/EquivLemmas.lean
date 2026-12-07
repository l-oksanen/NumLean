/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.Equiv

/-!
# Lemmas of the entry-coordinate equivalences of tensors

The theorems about `Tensor/Algebra/Equiv.lean`, in the namespace `NumLean.Tensor.Lemmas`: the
application lemmas of `toEuclidean`, `linearEquivFun`, `matrixEquiv`, `euclideanEquiv`, the ranks
`finrank_eq`, `finrank_scalar`, and `toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

open TensorRingOps

section Euclidean

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

@[simp]
theorem toEuclidean_apply (x : Tensor X I) (i : I) : x.toEuclidean i = x[i] := rfl

end Euclidean

section LinearEquivFun

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [AddCommMonoid X] [Module K X] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]

theorem linearEquivFun_toEquiv :
    (linearEquivFun : Tensor X I ≃ₗ[K] (I → X)).toEquiv = equivFun := rfl

@[simp]
theorem linearEquivFun_apply (x : Tensor X I) (i : I) :
    (linearEquivFun x) i = x[i] := rfl

@[simp]
theorem linearEquivFun_symm_apply (f : I → X) :
    linearEquivFun.symm f = Tensor.ofFn f := rfl

/-- The dimension of `Tensor X I` is `nI` times that of `X`. -/
theorem finrank_eq [StrongRankCondition K] [Module.Free K X] [Module.Finite K X] :
    Module.finrank K (Tensor X I) = nI * Module.finrank K X := by
  rw [(linearEquivFun.trans
      (LinearEquiv.funCongrLeft K X (IndexType.equivFin (I := I)).symm)).finrank_eq,
    Module.finrank_pi_fintype]
  simp

@[simp]
theorem finrank_scalar [StrongRankCondition K] : Module.finrank K (Tensor K I) = nI := by
  rw [finrank_eq, Module.finrank_self, mul_one]

/-- `toEuclidean` is `linearEquivFun` read in `ℓ²(I, X)`. -/
theorem toEuclidean_eq_toLp_linearEquivFun (x : Tensor X I) :
    x.toEuclidean = WithLp.toLp 2 (linearEquivFun x) := rfl

@[simp]
theorem matrixEquiv_apply (A : Tensor X (I × J)) (i : I) (j : J) :
    (matrixEquiv A) i j = A[i, j] := rfl

@[simp]
theorem matrixEquiv_symm_apply (M : Matrix I J X) :
    matrixEquiv.symm M = Tensor.ofFn fun ij : I × J => M ij.1 ij.2 := rfl

end LinearEquivFun

section EuclideanEquiv

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RCLike K]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr X Ks]
    [HasFlatRepr X Ks nX] [HasFlatRepr.LawfulInner X Ks]
    {I nI} [IndexType I nI] [Fintype I]

variable [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

@[simp]
theorem euclideanEquiv_apply (x : Tensor X I) :
    (euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I) x = x.toEuclidean := rfl

@[simp]
theorem euclideanEquiv_symm_apply (v : EuclideanSpace X I) :
    (euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I).symm v =
      Tensor.ofFn (WithLp.ofLp v) := rfl

end EuclideanEquiv

section RealImage

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- `toRealVec` is the exact transfer `linearEquivFun` of the entrywise `toReal` tensor. -/
theorem toRealVec_eq_linearEquivFun (x : Tensor R I) :
    toRealVec x = linearEquivFun (Tensor.ofFn (fun i => toReal x[i]) : Tensor ℝ I) := by
  ext i
  simp

/-- `toRealMatrix` is the exact transfer `matrixEquiv` of the entrywise `toReal` tensor. -/
theorem toRealMatrix_eq_matrixEquiv (A : Tensor R (I × J)) :
    toRealMatrix A = matrixEquiv (Tensor.ofFn (fun ij => toReal A[ij]) : Tensor ℝ (I × J)) := by
  ext i j
  simp [toRealMatrix]

end RealImage

end NumLean.Tensor.Lemmas
