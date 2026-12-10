/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Tests for the `LawfulRNorm` and `LawfulRNormInner` instances at tensors
(`NumLean/Tensor/Algebra/NormedRCLike.lean`).
-/

namespace NumLean.Tests.LawfulRNormTests

/-! ## The instances are found by `inferInstance` -/

example : LawfulRNorm (ℝ^[3]) := inferInstance
example : LawfulRNorm (ℝ^[2, 3]) := inferInstance
example : LawfulRNorm (Tensor (ℝ^[3]) (Fin 2)) := inferInstance
example : LawfulRNorm (ℂ^[3]) := inferInstance
example : LawfulRNorm (Tensor (ℂ^[3]) (Fin 2)) := inferInstance

example : LawfulRNormInner ℝ (ℝ^[3]) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[2, 3]) := inferInstance
example : LawfulRNormInner ℝ (Tensor (ℝ^[3]) (Fin 2)) := inferInstance
example : LawfulRNormInner ℂ (ℂ^[3]) := inferInstance

example : LawfulRNorm (ℝ^[3] × ℝ^[2]) := inferInstance
example : LawfulRNorm (ℝ^[3] × (ℝ^[2] × ℝ^[2, 2])) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[3] × ℝ^[2]) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[3] × (ℝ^[2] × Tensor (ℝ^[2]) (Fin 3))) := inferInstance

example : LawfulRNorm (Fin 3 → ℝ) := inferInstance
example : LawfulRNorm (Fin 3 → ℝ^[2]) := inferInstance
example : LawfulRNorm (Fin 3 → ℝ^[2] × ℝ) := inferInstance
example : LawfulRNormInner ℝ (Fin 3 → ℝ^[2]) := inferInstance
example : LawfulRNormInner ℂ (Fin 3 → ℂ^[2]) := inferInstance

/-! ## Unification with Mathlib-structure binders (SciLean's shape of statement) -/

theorem rnorm_nonneg_generic {Y : Type} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] (y : Y) : 0 ≤ RNorm.rnorm y :=
  LawfulRNorm.rnorm_nonneg y

example (x : ℝ^[3]) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x
example (x : ℝ^[2, 3]) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x
example (x : Tensor (ℝ^[3]) (Fin 2)) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x
example (x : ℂ^[3]) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x
example (x : ℝ^[3] × ℝ^[2]) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x
example (x : Fin 3 → ℝ^[2]) : 0 ≤ RNorm.rnorm x := rnorm_nonneg_generic x

example (x : ℂ^[3]) : RNorm.rnorm x = ‖x‖ := rfl

end NumLean.Tests.LawfulRNormTests
