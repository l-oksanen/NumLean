/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Algebra.InstanceSearchBoundary

@[expose] public section

/-!
Tests for the `AdjointSpace` Prop mixin.
-/

namespace NumLean.Tests.AdjointSpaceTests

#synth AdjointSpace ℝ ℝ
#synth AdjointSpace ℂ ℂ

/-! ## Tensor link: `AdjointSpace` from the tensor's `InnerProductSpace` -/

#synth AdjointSpace ℝ (ℝ^[3])
#synth AdjointSpace ℂ (ℂ^[3])

example : (AdjointSpace.toCore (𝕜 := ℝ) (E := ℝ^[3])).toInner = (inferInstance : Inner ℝ (ℝ^[3])) := by
  with_reducible_and_instances rfl

/-! ## Inner-product lemmas on a type whose `AdjointSpace` comes from its `InnerProductSpace` -/

example (x y z : ℂ^[3]) : inner ℂ (x + y) z = inner ℂ x z + inner ℂ y z :=
  AdjointSpace.inner_add_left x y z

example (x y : ℂ^[3]) : (starRingEnd ℂ) (inner ℂ y x) = inner ℂ x y := AdjointSpace.inner_conj_symm x y

example (x y : ℂ^[3]) : (starRingEnd ℂ) (inner ℂ y x) = inner ℂ x y := by simp

example (x y : ℝ^[3]) : inner ℝ y x = inner ℝ x y := AdjointSpace.real_inner_comm x y

example : IsBoundedBilinearMap ℝ fun p : ℝ^[3] × ℝ^[3] => inner ℝ p.1 p.2 :=
  AdjointSpace.isBoundedBilinearMap_inner (E := ℝ^[3])

example (f g : ℝ → ℝ^[3]) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 fun t => inner ℝ (f t) (g t) := by fun_prop

/-! ## Products: `AdjointSpace 𝕜 (E × F)` for `instInnerProd` -/

#synth AdjointSpace ℝ (ℝ^[3] × ℝ^[2])
#synth AdjointSpace ℂ (ℂ^[3] × ℂ^[2])
#synth AdjointSpace ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)

/-- The `Inner` used is the single instance `instInnerProd`. -/
example : @AdjointSpace ℝ (ℝ^[3] × ℝ^[2]) _ _ _ (@instInnerProd ℝ _ _ _ _ _) := inferInstance
example : @AdjointSpace ℂ (ℂ^[3] × ℂ^[2]) _ _ _ (@instInnerProd ℂ _ _ _ _ _) := inferInstance

example : (AdjointSpace.toCore (𝕜 := ℝ) (E := ℝ^[3] × ℝ^[2])).toInner =
    @instInnerProd ℝ _ _ _ _ _ := by with_reducible_and_instances rfl
example : (AdjointSpace.toCore (𝕜 := ℂ) (E := ℂ^[3] × ℂ^[2])).toInner =
    @instInnerProd ℂ _ _ _ _ _ := by with_reducible_and_instances rfl

/-! ## Pi types: `Inner` and `AdjointSpace 𝕜 (ι → E)` for `instInnerPi` -/

#synth Inner ℝ (Fin 3 → ℝ)
#synth Inner ℂ (Fin 2 → ℂ^[3])

example : (inferInstance : Inner ℝ (Fin 3 → ℝ)) =
    @instInnerPi ℝ (Fin 3) ℝ _ (inferInstance : InnerProductSpace ℝ ℝ).toInner _ := by
  with_reducible_and_instances rfl

example : (inferInstance : Inner ℂ (Fin 2 → ℂ^[3])) =
    @instInnerPi ℂ (Fin 2) (ℂ^[3]) _ (inferInstance : InnerProductSpace ℂ (ℂ^[3])).toInner _ := by
  with_reducible_and_instances rfl

#synth AdjointSpace ℝ (Fin 3 → ℝ)
#synth AdjointSpace ℂ (Fin 2 → ℂ^[3])
#synth AdjointSpace ℝ ((Fin 3 → ℝ) × ℝ^[2])

example : @AdjointSpace ℝ (Fin 3 → ℝ) _ _ _ (@instInnerPi ℝ (Fin 3) ℝ _ _ _) := inferInstance

/-! ## `toInnerProductSpaceWithL2` on `WithLp 2 (E × F)` agrees with Mathlib's -/

/-! The two `Inner` structures agree as instances (default transparency) and pointwise. Neither
holds at `with_reducible_and_instances`: the two `WithLp 2 (E × F)` instances have different
`Seminormed` structure paths and `WithLp.fst`/`snd` are plain defs. -/

section WithLpProd

open scoped NumLean.AdjointSpace

example {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := 𝕜) (E := E × F)).toInner =
      (WithLp.instProdInnerProductSpace (𝕜 := 𝕜) (E := E) (F := F)).toInner := rfl

example : (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := ℝ) (E := ℝ^[3] × ℝ^[2])).toInner =
    (WithLp.instProdInnerProductSpace (𝕜 := ℝ) (E := ℝ^[3]) (F := ℝ^[2])).toInner := rfl

example : (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := ℂ) (E := ℂ^[3] × ℂ^[2])).toInner =
    (WithLp.instProdInnerProductSpace (𝕜 := ℂ) (E := ℂ^[3]) (F := ℂ^[2])).toInner := rfl

example {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (x y : WithLp 2 (E × F)) :
    @inner 𝕜 _ (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := 𝕜) (E := E × F)).toInner x y =
      @inner 𝕜 _ (WithLp.instProdInnerProductSpace (𝕜 := 𝕜) (E := E) (F := F)).toInner x y := by
  rfl

example (x y : WithLp 2 (ℝ^[3] × ℝ^[2])) :
    @inner ℝ _ (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := ℝ) (E := ℝ^[3] × ℝ^[2])).toInner x y =
      @inner ℝ _ (WithLp.instProdInnerProductSpace (𝕜 := ℝ) (E := ℝ^[3]) (F := ℝ^[2])).toInner
        x y := by
  rfl

example (x y : WithLp 2 (ℂ^[3] × ℂ^[2])) :
    @inner ℂ _ (AdjointSpace.toInnerProductSpaceWithL2 (𝕜 := ℂ) (E := ℂ^[3] × ℂ^[2])).toInner x y =
      @inner ℂ _ (WithLp.instProdInnerProductSpace (𝕜 := ℂ) (E := ℂ^[3]) (F := ℂ^[2])).toInner
        x y := by
  rfl

end WithLpProd

/-! ## Adjoint of a linear map -/

example : HasAdjoint ℝ (fun x : ℝ^[3] × ℝ^[2] => x.1) (fun y => (y, 0)) :=
  hasAdjoint_id.fst

example : adjoint ℝ (fun x : ℝ^[3] × ℝ^[2] => x.1) = fun y => (y, 0) :=
  (hasAdjoint_id.fst : HasAdjoint ℝ (fun x : ℝ^[3] × ℝ^[2] => x.1) (fun y => (y, 0))).adjoint

/-! ## Calculus -/

example (x : ℝ^[3] × ℝ^[2]) : DifferentiableAt ℝ (fun x : ℝ^[3] × ℝ^[2] => inner ℝ x x) x := by
  fun_prop

/-! ## `toReal (rnorm x) = ‖x‖₂` -/

example (x : ℝ^[3]) :
    toReal (RNorm.rnorm x) = norm₂ ℝ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ) x

example (x : ℂ^[3]) :
    toReal (RNorm.rnorm x) = norm₂ ℂ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℂ) x

example (x : ℝ^[3] × ℝ^[2]) :
    toReal (RNorm.rnorm x) = norm₂ ℝ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ) x

example (x : ℂ^[3] × ℂ^[2]) :
    toReal (RNorm.rnorm x) = norm₂ ℂ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℂ) x

/-! ## `HasAdjoint` is a `Prop` -/

example : Prop := HasAdjoint ℝ (fun x : ℝ^[3] => x) (fun y => y)

/-! ## `AdjointSpace` does not give back the data -/

section NoDataFromProp

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E]
  [AdjointSpace 𝕜 E]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance InnerProductSpace.Core 𝕜 E

end NoDataFromProp

end NumLean.Tests.AdjointSpaceTests
