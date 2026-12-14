/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
Tests of the squared norm `RNorm.rnormSq`: its definition at every instance (scalars, tensors,
`SmallTensor` vectors, products) and its values at the float scalars, where a tensor's `rnormSq` is
the real part of the compiled `dot` kernel.
-/

namespace NumLean.Tests.RNormSq

open NumLean

/-! ## Definitions -/

example (x : Float64) : ‖x‖₂² = x ^ 2 := rfl
example (x : Float32) : ‖x‖₂² = x ^ 2 := rfl
example (z : Complex64) : ‖z‖₂² = z.re * z.re + z.im * z.im := rfl
example (z : Complex32) : ‖z‖₂² = z.re * z.re + z.im * z.im := rfl
example (x : ℝ) : ‖x‖₂² = ‖x‖ ^ 2 := rfl
example (z : ℂ) : ‖z‖₂² = ‖z‖ ^ 2 := rfl

example (x : Float64^[3]) : ‖x‖₂² = x.dot x := rfl
example (x : Float64^[3]) : ‖x‖₂ = Float.sqrt ‖x‖₂² := rfl
example (x : Complex64^[3]) : ‖x‖₂² = (x.dot x).re := rfl
example (x : Float64^[3]) : ‖x‖₂² = RCOps.re (K := Float64) (x.dot x) :=
  Tensor.Lemmas.rnormSq_def x

example (x : Float64^[3] × Float64^[2]) :
    ‖x‖₂² = ‖x.1‖₂² + ‖x.2‖₂² := rfl

example (x : Fin 3 → ℝ^[2]) : ‖x‖₂² = ∑ i, ‖x i‖₂² := rfl
example (x : Fin 3 → ℝ^[2]) : ‖x‖₂ = Real.sqrt ‖x‖₂² := rfl

/-- On `ι → E` the norm is L2 (`instRNormPi`), also through the bundled `NormedAddGroupOps`, not the
sup norm of the Mathlib bridge. -/
example : (inferInstance : RNorm (Fin 3 → ℝ) ℝ) = instRNormPi := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedAddGroupOps ℝ (Fin 3 → ℝ)).toRNorm = instRNormPi := by
  with_reducible_and_instances rfl

example (x : Float64^⟦3⟧) : ‖x‖₂² = SmallTensor.dot x x := rfl

/-! ## Notation -/

section Notation

example (x : Float64^[3]) : ‖x‖₂ = RNorm.rnorm x := rfl
example (x : Float64^[3]) : ‖x‖₂² = RNorm.rnormSq x := rfl
example (x : Float64^[3]) : ‖x‖₂[Float64] = RNorm.rnorm x := rfl
example (x : Float64^[3]) : ‖x‖₂²[Float64] = RNorm.rnormSq x := rfl
example (x y : ℝ^[3]) : ‖x + y‖₂ ≤ ‖x‖₂ + ‖y‖₂ := LawfulRNorm.rnorm_add_le x y
example (x : ℝ) : ‖x‖₂ = ‖x‖ := rfl
example (x : ℝ) : ‖x‖₂² = ‖x‖ ^ 2 := rfl

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ] [LawfulRNorm X]
  (v : X)

/-- The simp normal form of a squared norm is `‖v‖₂²`. -/
example : ‖v‖₂ ^ 2 = ‖v‖₂² := by simp
example (c : ℝ) : ‖c • v‖₂² = c ^ 2 * ‖v‖₂² := by
  rw [← LawfulRNorm.rnorm_sq, ← LawfulRNorm.rnorm_sq, LawfulRNorm.rnorm_smul, mul_pow, sq_abs]

example {R E : Type} [RNorm E R] [AddGroupOps E] [ToReal R] [LawfulNormedAddGroupOps E] (x : E) :
    toReal ‖x‖₂ ^ 2 = toReal ‖x‖₂² := by simp

example {E : Type} [NormedAddGroupOps ℝ E] [LawfulNormedAddGroupOps E] (x : E) :
    ‖x‖₂ ^ 2 = ‖x‖₂² := by simp

example (a : ℝ) : ‖a‖₂ = |a| := by simp
example (a : ℝ) : ‖a‖₂² = a ^ 2 := by simp
example (a : ℝ) : ‖a‖₂ ^ 2 = a ^ 2 := by simp
example (z : ℂ) : ‖z‖₂² = ‖z‖ ^ 2 := by simp

/-- info: ‖v‖₂ ^ 2 = ‖v‖₂² : Prop -/
#guard_msgs in #check ‖v‖₂ ^ 2 = ‖v‖₂²

/-- info: ‖v‖₂ : ℝ -/
#guard_msgs in #check ‖v‖₂[ℝ]

/-- info: ‖v‖₂² : ℝ -/
#guard_msgs in #check ‖v‖₂²[ℝ]

end Notation

/-! ## Values at the float scalars (compiled code) -/

#guard ‖(-3.0 : Float64)‖₂² == 9.0
#guard ‖(-3.0 : Float32)‖₂² == 9.0
#guard ‖(⟨3.0, -4.0⟩ : Complex64)‖₂² == 25.0
#guard ‖(⟨3.0, -4.0⟩ : Complex32)‖₂² == 25.0

#guard ‖(Tensor.ofFn fun i : Fin 3 => (i.val.toFloat + 1 : Float64))‖₂² == 14.0
#guard ‖(Tensor.ofFn fun i : Fin 2 => (3.0 + i.val.toFloat : Float64))‖₂ == 5.0
#guard ‖(Tensor.ofFn fun i : Fin 3 => (i.val.toFloat + 1 : Float64).toFloat32)‖₂² == 14.0
#guard ‖(Tensor.ofFn fun _ : Fin 2 => (⟨3.0, 4.0⟩ : Complex64))‖₂² == 50.0
#guard RNorm.rnormSq ((Tensor.ofFn fun _ : Fin 2 => (1.0 : Float64)),
  (Tensor.ofFn fun _ : Fin 3 => (2.0 : Float64))) == 14.0

end NumLean.Tests.RNormSq
