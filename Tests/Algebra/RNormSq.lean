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

example (x : Float64) : RNorm.rnormSq x = x * x := rfl
example (x : Float32) : RNorm.rnormSq x = x * x := rfl
example (z : Complex64) : RNorm.rnormSq z = z.re * z.re + z.im * z.im := rfl
example (z : Complex32) : RNorm.rnormSq z = z.re * z.re + z.im * z.im := rfl
example (x : ℝ) : RNorm.rnormSq x = ‖x‖ ^ 2 := rfl
example (z : ℂ) : RNorm.rnormSq z = ‖z‖ ^ 2 := rfl

example (x : Float64^[3]) : RNorm.rnormSq x = x.dot x := rfl
example (x : Float64^[3]) : RNorm.rnorm x = Float.sqrt (RNorm.rnormSq x) := rfl
example (x : Complex64^[3]) : RNorm.rnormSq x = (x.dot x).re := rfl
example (x : Float64^[3]) : RNorm.rnormSq x = RCOps.re (K := Float64) (x.dot x) :=
  Tensor.Lemmas.rnormSq_def x

example (x : Float64^[3] × Float64^[2]) :
    RNorm.rnormSq x = RNorm.rnormSq x.1 + RNorm.rnormSq x.2 := rfl

example (x : Fin 3 → ℝ^[2]) : RNorm.rnormSq x = ∑ i, RNorm.rnormSq (x i) := rfl
example (x : Fin 3 → ℝ^[2]) : RNorm.rnorm x = Real.sqrt (RNorm.rnormSq x) := rfl

/-- On `ι → E` the norm is L2 (`instRNormPi`), also through the bundled `NormedAddGroupOps`, not the
sup norm of the Mathlib bridge. -/
example : (inferInstance : RNorm (Fin 3 → ℝ) ℝ) = instRNormPi := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedAddGroupOps ℝ (Fin 3 → ℝ)).toRNorm = instRNormPi := by
  with_reducible_and_instances rfl

example (x : Float64^⟦3⟧) : RNorm.rnormSq x = SmallTensor.dot x x := rfl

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

/-- info: ‖v‖₂ ^ 2 = ‖v‖₂² : Prop -/
#guard_msgs in #check ‖v‖₂ ^ 2 = ‖v‖₂²

/-- info: ‖v‖₂ : ℝ -/
#guard_msgs in #check ‖v‖₂[ℝ]

/-- info: ‖v‖₂² : ℝ -/
#guard_msgs in #check ‖v‖₂²[ℝ]

end Notation

/-! ## Values at the float scalars (compiled code) -/

#guard RNorm.rnormSq (-3.0 : Float64) == 9.0
#guard RNorm.rnormSq (-3.0 : Float32) == 9.0
#guard RNorm.rnormSq (⟨3.0, -4.0⟩ : Complex64) == 25.0
#guard RNorm.rnormSq (⟨3.0, -4.0⟩ : Complex32) == 25.0

#guard RNorm.rnormSq (Tensor.ofFn fun i : Fin 3 => (i.val.toFloat + 1 : Float64)) == 14.0
#guard RNorm.rnorm (Tensor.ofFn fun i : Fin 2 => (3.0 + i.val.toFloat : Float64)) == 5.0
#guard RNorm.rnormSq (Tensor.ofFn fun i : Fin 3 => (i.val.toFloat + 1 : Float64).toFloat32) == 14.0
#guard RNorm.rnormSq (Tensor.ofFn fun _ : Fin 2 => (⟨3.0, 4.0⟩ : Complex64)) == 50.0
#guard RNorm.rnormSq ((Tensor.ofFn fun _ : Fin 2 => (1.0 : Float64)),
  (Tensor.ofFn fun _ : Fin 3 => (2.0 : Float64))) == 14.0

end NumLean.Tests.RNormSq
