module

public import NumLean

@[expose] public section

/-!
Tests for the normed tier of `Tensor X I` (hierarchy cleanup A3, rule 3).

One source per class: `Inner K (Tensor X I)` is `dot`, `rnorm x = sqrt ⟪x, x⟫`, and Mathlib's
`NormedAddCommGroup`/`NormedSpace`/`InnerProductSpace`/`CompleteSpace` are built from them through
the `NumLean.Bridge` terms. No `open scoped NumLean.Bridge` in this file.
-/

namespace NumLean.Tests.TensorNormedInstances

open NumLean

/-! ## Generic lawful real scalar `K` -/

section Generic

variable {X : Type} {I : Type} {Ks : Nat → Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [ROps K] [LawfulDataROps K] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

example (x y : Tensor X I) : inner K x y = x.dot y := rfl

example (x : Tensor X I) : RNorm.rnorm x = ROps.sqrt (inner K x x) := rfl

example (x : Tensor X I) : ‖x‖ = LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x) := rfl

example (x y : Tensor X I) : dist x y = ‖x - y‖ := rfl

example :
    (Tensor.instNormedAddCommGroup : NormedAddCommGroup (Tensor X I)).toAddCommGroup =
      Tensor.instAddCommGroup := rfl

noncomputable example : NormedAddCommGroup (Tensor X I) := inferInstance
noncomputable example : @NormedSpace K (Tensor X I) Bridge.instNormedFieldOfOps _ := inferInstance
noncomputable example : @InnerProductSpace K (Tensor X I) (inferRCLike K) _ := inferInstance
example : CompleteSpace (Tensor X I) := inferInstance

example (x : Tensor X I) : ‖x‖ = ‖Tensor.flatReal x‖ := (Tensor.norm_flatReal x).symm
example (x y : Tensor X I) :
    LawfulDataRNorm.requiv (E := K) (inner K x y) =
      inner ℝ (Tensor.flatReal x) (Tensor.flatReal y) := Tensor.requiv_inner x y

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

example (x : ℝ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, ‖x[i]‖ ^ 2) := Tensor.norm_eq_sqrt_sum x

noncomputable example : ℝ^[I] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin nI) :=
  Tensor.euclideanEquiv (K := ℝ) (X := ℝ) (I := I)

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

example (x y : ℝ^[I]) : inner ℝ x y = inner ℝ (Tensor.flatReal x) (Tensor.flatReal y) :=
  Tensor.requiv_inner x y

example (i : I) (x y : ℝ^[I]) : dist x[i] y[i] ≤ dist x y := Tensor.dist_getElem_le_dist i x y

example (i : I) : Continuous fun x : ℝ^[I] => x[i] := Tensor.continuous_getElem i

end RealGlobal

/-! ## `ℝ` as a `RealModel` (local stand-in for step A5's library instance) -/

section RealModel

noncomputable scoped instance instRealModelOpsReal : RealModelOps ℝ (Vector ℝ) where
noncomputable scoped instance instLawfulRealModelReal : LawfulRealModel ℝ := {}

variable {I : Type} {nI : Nat} [IndexType I nI]

example : LawfulTensorRingOps (Vector ℝ) ℝ := inferInstance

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

example (x : ℝ^[I]) : ‖x‖ = Real.sqrt (∑ i : I, ‖x[i]‖ ^ 2) := Tensor.norm_eq_sqrt_sum x

/-- Generic `RealModel` code sees the tensor normed space without `open scoped NumLean.Bridge`. -/
noncomputable example {R Rs} [RealModelOps R Rs] [LawfulRealModel R] :
    NormedAddCommGroup (R^[I]) := inferInstance

example {R Rs} [RealModelOps R Rs] [LawfulRealModel R] : CompleteSpace (R^[I]) := inferInstance

end RealModel

end NumLean.Tests.TensorNormedInstances
