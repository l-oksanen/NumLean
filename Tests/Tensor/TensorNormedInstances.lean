/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
Tests for the normed tier of `Tensor X I` (real and complex scalars).

One source per class: `Inner K (Tensor X I)` is the sesquilinear `dot`,
`rnorm x = sqrt (re ⟪x, x⟫)`, and Mathlib's
`NormedAddCommGroup`/`NormedSpace`/`InnerProductSpace`/`CompleteSpace` are built from them through
the `NumLean.Bridge` terms. No `open scoped NumLean.Bridge` in this file.
-/

namespace NumLean.Tests.TensorNormedInstances

open NumLean

/-! ## Generic lawful real scalar `K` -/

section Generic

variable {X : Type} {I : Type} {Ks : Type} {K : Type} {nX nI : Nat}
  [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI]
  [ROps K] [ToReal K] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

example (x y : Tensor X I) : inner K x y = x.dot y := rfl

example (x : Tensor X I) : RNorm.rnorm x = ROps.sqrt (RCOps.re (K := K) (inner K x x)) := rfl

example (x : Tensor X I) : ‖x‖ = toReal (RNorm.rnorm x) := rfl

example (x y : Tensor X I) : dist x y = ‖x - y‖ := rfl

example :
    (Tensor.instNormedAddCommGroup : NormedAddCommGroup (Tensor X I)).toAddCommGroup =
      Tensor.instAddCommGroup := rfl

noncomputable example : NormedAddCommGroup (Tensor X I) := inferInstance
noncomputable example : @NormedSpace K (Tensor X I) Bridge.instNormedFieldOfOps _ := inferInstance
noncomputable example : @InnerProductSpace K (Tensor X I) (rclikeOfRCOps K) _ := inferInstance
example : CompleteSpace (Tensor X I) := inferInstance
example : CompleteSpace (Tensor X I) := Tensor.toRnIsometryEquiv.completeSpace

example (x : Tensor X I) : ‖x‖ = ‖Tensor.toRn x‖ := (Tensor.Lemmas.norm_toRn x).symm
example (x y : Tensor X I) :
    toReal (inner K x y) =
      inner ℝ (Tensor.toRn x) (Tensor.toRn y) := Tensor.Lemmas.toReal_inner x y

end Generic

/-! ## `ℝ`, from the global instances only (no `RealModelOps ℝ` yet) -/

section RealGlobal

variable {I : Type} {nI : Nat} [IndexType I nI]

example (x y : ℝ^[I]) : inner ℝ x y = x.dot y := rfl

example (x : ℝ^[I]) : ‖x‖ = Real.sqrt (x.dot x) := by
  with_reducible_and_instances rfl

noncomputable example : NormedAddCommGroup (ℝ^[I]) := inferInstance
noncomputable example : NormedSpace ℝ (ℝ^[I]) := inferInstance
noncomputable example : InnerProductSpace ℝ (ℝ^[I]) := inferInstance
example : CompleteSpace (ℝ^[I]) := inferInstance

example [Fintype I] (x : ℝ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, ‖x[i]‖ ^ 2) := Tensor.Lemmas.norm_eq_sqrt_sum x

-- `Tensor.euclideanEquiv` is a `noncomputable def` (it goes through Mathlib's norm on `X`).
noncomputable example [Fintype I] : ℝ^[I] ≃ₗᵢ[ℝ] EuclideanSpace ℝ I := Tensor.euclideanEquiv

/-- SciLeanReborn's use: completeness transported along `euclideanEquiv`, against the instance. -/
example [Fintype I] : CompleteSpace (ℝ^[I]) :=
  (Tensor.euclideanEquiv (K := ℝ) (X := ℝ) (I := I)).toIsometryEquiv.completeSpace

example [Fintype I] : CompleteSpace (ℂ^[I]) :=
  (Tensor.euclideanEquiv (K := ℂ) (X := ℂ) (I := I)).toIsometryEquiv.completeSpace

example : CompleteSpace (ℝ^[I]) := Tensor.toRnIsometryEquiv.completeSpace

example [Fintype I] (x : ℝ^[I]) (i : I) : Tensor.euclideanEquiv (K := ℝ) (X := ℝ) (I := I) x i = x[i] := rfl

example [Fintype I] (x : ℝ^[I]) : ‖Tensor.euclideanEquiv (K := ℝ) x‖ = ‖x‖ := by simp

example (w : EuclideanSpace ℝ (Fin (nI * 1))) :
    (Tensor.toRnIsometryEquiv.symm w : ℝ^[I]) = Tensor.fromRn w := rfl

example : (Tensor.linearEquivFun (K := ℝ) : ℝ^[I] ≃ₗ[ℝ] (I → ℝ)).toEquiv = Tensor.equivFun := rfl

example : (inferInstance : NormedAddCommGroup (ℝ^[I])).toAddCommGroup =
    (inferInstance : AddCommGroup (ℝ^[I])) := by
  with_reducible_and_instances rfl

example : (inferInstance : InnerProductSpace ℝ (ℝ^[I])).toInner = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl

example (x y : ℝ^[I]) : inner ℝ x y = x.dot y := by
  with_reducible_and_instances rfl

example : (inferInstance : NormedSpace ℝ (ℝ^[I])).toModule = (inferInstance : Module ℝ (ℝ^[I])) := by
  with_reducible_and_instances rfl

example : (inferInstance : InnerProductSpace ℝ (ℝ^[I])).toNormedSpace =
    (inferInstance : NormedSpace ℝ (ℝ^[I])) := by
  with_reducible_and_instances rfl

example (x y : ℝ^[I]) : inner ℝ x y = inner ℝ (Tensor.toRn x) (Tensor.toRn y) :=
  Tensor.Lemmas.toReal_inner x y

example [Fintype I] (i : I) (x y : ℝ^[I]) : dist x[i] y[i] ≤ dist x y := Tensor.Lemmas.dist_getElem_le_dist i x y

example [Fintype I] (i : I) : Continuous fun x : ℝ^[I] => x[i] := Tensor.Lemmas.continuous_getElem i

end RealGlobal

/-! ## `ℝ` as a `RealModel` (library instances) -/

section RealModel

variable {I : Type} {nI : Nat} [IndexType I nI]

example : LawfulTensorRingOps (Array ℝ) ℝ := inferInstance

example (x y : ℝ^[I]) : inner ℝ x y = x.dot y := by
  with_reducible_and_instances rfl

example (x : ℝ^[I]) : ‖x‖ = Real.sqrt (x.dot x) := by
  with_reducible_and_instances rfl

noncomputable example : NormedSpace ℝ (ℝ^[I]) := inferInstance
noncomputable example : InnerProductSpace ℝ (ℝ^[I]) := inferInstance
example : CompleteSpace (ℝ^[I]) := inferInstance

example : (inferInstance : NormedAddCommGroup (ℝ^[I])).toAddCommGroup =
    (inferInstance : AddCommGroup (ℝ^[I])) := by
  with_reducible_and_instances rfl

example [Fintype I] (x : ℝ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, ‖x[i]‖ ^ 2) := Tensor.Lemmas.norm_eq_sqrt_sum x

/-- Generic `RealModel` code sees the tensor normed space without `open scoped NumLean.Bridge`. -/
noncomputable example {R Rs} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] :
    NormedAddCommGroup (R^[I]) := inferInstance

example {R Rs} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] : CompleteSpace (R^[I]) := inferInstance

end RealModel

/-! ## `ℝ`: the two `InnerProductSpace ℝ (ℝ^[I])` instances (real NumLean scalar via `rclikeOfRCOps`,
and Mathlib `RCLike`) agree -/

section RealDiamond

variable {I : Type} {nI : Nat} [IndexType I nI]

-- `ToReal.ofReal` is the identity on `ℝ`, so `rclikeOfRCOps ℝ` is Mathlib's `RCLike ℝ` and the two
-- `InnerProductSpace` structures agree at instance transparency.
example : (Tensor.instInnerProductSpace : @InnerProductSpace ℝ (ℝ^[I]) (rclikeOfRCOps ℝ) _) =
    (Tensor.instInnerProductSpaceRCLike : InnerProductSpace ℝ (ℝ^[I])) := by
  with_reducible_and_instances rfl

example : (Tensor.instNormedSpace : @NormedSpace ℝ (ℝ^[I]) Bridge.instNormedFieldOfOps _) =
    (Tensor.instNormedSpaceRCLike : NormedSpace ℝ (ℝ^[I])) := by
  with_reducible_and_instances rfl

example [Fintype I] (x : ℝ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, x[i] * x[i]) := by
  rw [Tensor.Lemmas.norm_eq_sqrt_sum]
  simp [sq]

end RealDiamond

/-! ## Generic complex scalar `K` over a real scalar `R` -/

section GenericComplex

variable {X : Type} {I : Type} {Ks : Type} {K R : Type} {nX nI : Nat}
  [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI]
  [ROps R] [RCOps R K] [ToReal R] [LawfulROps R] [LawfulRCOps (R := R) K]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

example (x y : Tensor X I) : inner K x y = x.dot y := rfl

example (x : Tensor X I) : RNorm.rnorm x = ROps.sqrt (RCOps.re (K := K) (inner K x x)) := rfl

noncomputable example : NormedAddCommGroup (Tensor X I) := inferInstance
example : CompleteSpace (Tensor X I) := inferInstance

example (x y : Tensor X I) : star (inner K y x) = inner K x y := Tensor.Lemmas.star_inner x y
example (x : Tensor X I) : ‖x‖ ^ 2 = toReal (RCOps.re (R := R) (inner K x x)) :=
  Tensor.Lemmas.norm_sq_eq_toReal_re_inner x

end GenericComplex

/-! ## `ℂ`: Mathlib's `InnerProductSpace ℂ (ℂ^[I])`, inner product = sesquilinear `dot` -/

section Complex

variable {I : Type} {nI : Nat} [IndexType I nI]

noncomputable example : TensorRingOps (Array ℂ) ℂ := inferInstance
example : LawfulTensorRingOps (Array ℂ) ℂ := inferInstance

noncomputable example : NormedAddCommGroup (ℂ^[I]) := inferInstance
noncomputable example : NormedSpace ℂ (ℂ^[I]) := inferInstance
noncomputable example : InnerProductSpace ℂ (ℂ^[I]) := inferInstance
example : CompleteSpace (ℂ^[I]) := inferInstance

example (x y : ℂ^[I]) : inner ℂ x y = x.dot y := rfl

example (x y : ℂ^[I]) : inner ℂ x y = x.dot y := by
  with_reducible_and_instances rfl

example [Fintype I] (x y : ℂ^[I]) : inner ℂ x y = ∑ i : I, star x[i] * y[i] := Tensor.Lemmas.inner_eq_sum_star x y

example (x : ℂ^[I]) : ‖x‖ = Real.sqrt (Complex.re (x.dot x)) := by
  with_reducible_and_instances rfl

example (x : ℂ^[I]) : ‖x‖ ^ 2 = RCLike.re (inner ℂ x x) := norm_sq_eq_re_inner x

example (x y : ℂ^[I]) : inner ℂ y x = star (inner ℂ x y) := (inner_conj_symm y x).symm

example [Fintype I] (x : ℂ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, ‖x[i]‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), @norm_sq_eq_re_inner ℂ, Tensor.Lemmas.inner_eq_sum_star,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [mul_comm]

example : (inferInstance : InnerProductSpace ℂ (ℂ^[I])).toInner = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl

example : (inferInstance : NormedSpace ℂ (ℂ^[I])).toModule = (inferInstance : Module ℂ (ℂ^[I])) := by
  with_reducible_and_instances rfl

example : (inferInstance : InnerProductSpace ℂ (ℂ^[I])).toNormedSpace =
    (inferInstance : NormedSpace ℂ (ℂ^[I])) := by
  with_reducible_and_instances rfl

example : (inferInstance : NormedAddCommGroup (ℂ^[I])).toAddCommGroup =
    (inferInstance : AddCommGroup (ℂ^[I])) := by
  with_reducible_and_instances rfl

end Complex

section EuclideanProduct

open NumLean.Tensor

variable {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

example [Fintype J] (A : ℝ^[I, J]) (x : ℝ^[J]) :
    (A *ᵥ x).toEuclidean = WithLp.toLp 2 ((matrixEquiv A).mulVec (linearEquivFun x)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]

example [Fintype I] (A : ℝ^[I, J]) (x : ℝ^[I]) :
    (x *ᵥ A).toEuclidean = WithLp.toLp 2 (Matrix.vecMul (linearEquivFun x) (matrixEquiv A)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_vecMul]

end EuclideanProduct

/-! `ℝ^[n]` and `ℂ^[n]` (stored in `Array ℝ` and `Array ℂ`) are normed inner product spaces. -/

open scoped Bridge in
noncomputable example : NormedAddCommGroup (Tensor ℝ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : InnerProductSpace ℝ (Tensor ℝ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : NormedAddCommGroup (Tensor ℂ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : InnerProductSpace ℂ (Tensor ℂ (Fin 3)) := inferInstance

end NumLean.Tests.TensorNormedInstances
