module

public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Meta.HierarchyGraph
public import NumLean.Mathlib.AdjointSpace.Basic

@[expose] public section

namespace NumLean

attribute [hierarchy_graph algebra_lawful] AdjointSpace

/-- Opt-in (non-instance) `RNorm` from Mathlib's `Norm`. It is not an instance because `RNorm` is
NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`. -/
@[instance_reducible]
def RNorm.ofNorm (K : Type u) [Norm K] : RNorm K Real :=
  ⟨fun x => ‖x‖⟩

/-- `RNorm.rnorm` is a continuous seminorm over `ℝ`: the triangle inequality, absolute
homogeneity and continuity.

It is a `Lawful*` class because rounded norms (`Float64`) violate these laws (design rule 1), as
`LawfulAxpy` does for `Axpy`. The topology is a class parameter only for the continuity law.
The laws are stated on `rnorm` and not through Mathlib's `‖·‖` because the Mathlib norm on a
product `X × Y` is the max norm, while `instRNormProd` is the L2 norm.

Instances: `Tensor.instLawfulRNorm` covers every tensor over an `RCLike` storage scalar
(`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`, `ℂ^[I]`), in
`NumLean/Data/Tensor/Algebra/Lawful.lean`. `instLawfulRNormProd` covers products of lawful
components (the L2 `instRNormProd`), in `NumLean/Data/Prod/Algebra/LawfulRNorm.lean`. Floats have
no instance: rounded norms break the laws. -/
@[hierarchy_graph algebra_lawful]
class LawfulRNorm (X : Type) [Add X] [SMul ℝ X] [TopologicalSpace X] [RNorm X ℝ] : Prop where
  rnorm_add_le : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v
  rnorm_smul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v
  continuous_rnorm : Continuous (RNorm.rnorm : X → ℝ)

/-- The computable norm is the Hilbert norm of the inner product: `rnorm v = norm₂ 𝕜 v`
(`= √(re ⟪v, v⟫)`). A `Lawful*` class because rounded norms violate it (design rule 1). It is
the assumption of SciLean's methods that use both norms (`newtonKrylov`, `minimize`).

Instances: `Tensor.instLawfulRNormInner`, in `NumLean/Data/Tensor/Algebra/Lawful.lean`, is
generic over an `[RCLike K]` storage scalar, so it covers `ℝ^[I]`, `ℝ^[I, J]`, nested real tensors
and also `ℂ^[I]`. `instLawfulRNormInnerProd`, in `NumLean/Data/Prod/Algebra/LawfulRNorm.lean`,
covers products of components with an `AdjointSpace` inner product. Floats have no instance:
rounded norms break the law. -/
@[hierarchy_graph algebra_lawful]
class LawfulRNormInner (𝕜 : Type) (X : Type) [RCLike 𝕜] [Inner 𝕜 X] [RNorm X ℝ] : Prop where
  rnorm_eq_norm₂ : ∀ v : X, RNorm.rnorm v = norm₂ 𝕜 v

section Seminorm

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ]
  [LawfulRNorm X]

theorem LawfulRNorm.rnorm_zero : RNorm.rnorm (0 : X) = 0 := by
  have := LawfulRNorm.rnorm_smul (0 : ℝ) (0 : X)
  rwa [zero_smul, abs_zero, zero_mul] at this

theorem LawfulRNorm.rnorm_neg (v : X) : RNorm.rnorm (-v) = RNorm.rnorm v := by
  have h := LawfulRNorm.rnorm_smul (-1 : ℝ) v
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- A continuous seminorm is nonnegative: `0 = rnorm (v + (-v)) ≤ 2 * rnorm v`. -/
theorem LawfulRNorm.rnorm_nonneg (v : X) : 0 ≤ RNorm.rnorm v := by
  have h := LawfulRNorm.rnorm_add_le v (-v)
  rw [add_neg_cancel, LawfulRNorm.rnorm_zero, LawfulRNorm.rnorm_neg] at h
  linarith

end Seminorm

end NumLean
