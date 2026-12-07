/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Algebra.InstanceSearchBoundary

@[expose] public section

/-!
Defeq tests for the norm bridge.

`ToReal R` holds only `toReal : R → ℝ`; the Mathlib norm and metric are *built* by the
scoped bridges in `NumLean.Bridge` as `‖x‖ := toReal (rnorm x)` and
`dist x y := toReal (rnorm (x - y))`. On `ℝ` the instance is the literal `ToReal ℝ := ⟨fun x => x⟩`
(not `id`, which is not reducible), so the bridged structures are `ℝ`'s own instances already at
instance transparency.
-/

namespace NumLean.Tests.RNormBridge

open scoped NumLean.Bridge

/-! ## `ℝ`: the bridged structures are Mathlib's, at instance transparency -/

example :
    (Bridge.instNormedAddCommGroupOfOps : NormedAddCommGroup ℝ) =
      (inferInstance : NormedAddCommGroup ℝ) :=
  rfl

example :
    (Bridge.instNormedAddCommGroupOfOps : NormedAddCommGroup ℝ) =
      (inferInstance : NormedAddCommGroup ℝ) := by
  with_reducible_and_instances rfl

example (x : ℝ) :
    @Norm.norm ℝ (Bridge.instNormedAddCommGroupOfOps (R := ℝ)).toNorm x = ‖x‖ := by
  with_reducible_and_instances rfl

example (x y : ℝ) :
    @dist ℝ (Bridge.instNormedAddCommGroupOfOps (R := ℝ)).toDist x y = dist x y := by
  with_reducible_and_instances rfl

example (x : ℝ) : ‖x‖ = toReal (RNorm.rnorm (R := ℝ) x) := by
  with_reducible_and_instances rfl

example :
    (Bridge.instNormedCommRingOfOps : NormedCommRing ℝ) =
      (inferInstance : NormedCommRing ℝ) := by
  with_reducible_and_instances rfl

example :
    (Bridge.instNormedFieldOfOps : NormedField ℝ) =
      (inferInstance : NormedField ℝ) := by
  with_reducible_and_instances rfl

example :
    (Bridge.instDenselyNormedFieldOfRCOps : DenselyNormedField ℝ) =
      (inferInstance : DenselyNormedField ℝ) := by
  with_reducible_and_instances rfl

example : rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl

/-! ## Arbitrary Mathlib normed groups: the norm comes back at instance transparency

The metric is rebuilt from the norm, so it agrees with the original one only propositionally. -/

example {E : Type} [NormedAddCommGroup E] (x : E) :
    @Norm.norm E (Bridge.instNormedAddCommGroupOfOps (R := ℝ)).toNorm x = ‖x‖ := by
  with_reducible_and_instances rfl

example {K : Type} [RCLike K] (x : K) :
    @Norm.norm K (rclikeOfRCOps K).toNorm x = ‖x‖ := by
  with_reducible_and_instances rfl

/-! ## The operations and `ToReal` alone carry no Mathlib norm or metric -/

section DataOnly

variable {R X : Type} [NormedAddGroupOps R X] [ToReal R]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance Norm X
#assert_no_instance MetricSpace X
#assert_no_instance TopologicalSpace X

end DataOnly

end NumLean.Tests.RNormBridge
