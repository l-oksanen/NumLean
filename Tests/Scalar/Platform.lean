/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Tests of the platform of a scalar (`NumLean/Scalar/Platform.lean`).

* The parent `HasPlatform R` of `RealModelOps R Rs` is the standalone instance at `Float64`, `Float32`
  and `ℝ`, and the one of the model in generic code, at `with_reducible_and_instances`; it is found
  under a low instance-search heartbeat limit.
* **The forcing.** `platformSum` sums left to right on the `cpu` and right to left on a `gpu`, generic in
  the model. At `ℝ`, `rfl`, `decide` (on the platform), `simp` with the unfolding and a proof that uses only the `cpu`
  branch fail; the proof of both branches passes. The same generically under `[LawfulRealModelOps R]`.
* At `Float64` the selection is the `cpu` branch by `rfl` and by `simp`.
* A map (`Tensor.map`) inside each branch elaborates as outside. The compiled code is checked in
  `Tests/IR/PlatformIR.lean`.
-/

namespace NumLean.Tests.Platform

open NumLean

/-! ## The parent of the model -/

example : (RealModelOps.toHasPlatform (R := Float64)) = instHasPlatformFloat64 := by
  with_reducible_and_instances rfl
example : (inferInstance : HasPlatform Float64) = instHasPlatformFloat64 := by
  with_reducible_and_instances rfl
example : (RealModelOps.toHasPlatform (R := Float32)) = instHasPlatformFloat32 := by
  with_reducible_and_instances rfl
example : (RealModelOps.toHasPlatform (R := ℝ)) = instHasPlatformReal := by
  with_reducible_and_instances rfl
example : (inferInstance : HasPlatform ℝ) = instHasPlatformReal := by
  with_reducible_and_instances rfl

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

example : (inferInstance : HasPlatform R) = RealModelOps.toHasPlatform := by
  with_reducible_and_instances rfl

set_option synthInstance.maxHeartbeats 50 in
example : HasPlatform R := inferInstance

-- the other non-algebra parent of the model, under the same limit: both reachable from `[RealModelOps R Rs]`
set_option synthInstance.maxHeartbeats 50 in
example : TensorKernelOps Rs R := inferInstance

example : (inferInstance : TensorKernelOps Rs R) = RealModelOps.toTensorKernelOps := by
  with_reducible_and_instances rfl

-- both at once, as a selection between two maps needs them
set_option synthInstance.maxHeartbeats 50 in
example : HasPlatform R × TensorKernelOps Rs R := (inferInstance, inferInstance)

variable {K Ks : Type} [ComplexModelOps R K Ks]

/-- Complex code selects by its real scalar: the platform is the one of the real model. -/
example : (inferInstance : HasPlatform R) = RealModelOps.toHasPlatform := by
  with_reducible_and_instances rfl

end Generic

/-! ## A sum in one order on the `cpu` and in another on a `gpu` -/

section Sum

variable {R Rs : Type} [RealModelOps R Rs]

/-- The sum of the entries of `x`: left to right on the `cpu` (`Tensor.sum`), right to left on a `gpu`. -/
def platformSum {n : Nat} (x : R^[n]) : R :=
  Platform.select R
    (cpu := x.sum)
    (gpu := (List.finRange n).foldr (fun i s => x[i] + s) 0)

end Sum

/-! ### At `ℝ`: every proof that does not prove both branches fails -/

/--
error: Tactic `rfl` failed: The left-hand side
  platformSum x
is not definitionally equal to the right-hand side
  x.sum

x : ℝ^[3]
⊢ platformSum x = x.sum
-/
#guard_msgs in
example (x : ℝ^[3]) : platformSum x = x.sum := by rfl

/--
error: Tactic `decide` failed to reduce
  @decide (platform ℝ = Platform.cpu) (instDecidableEqPlatform (platform ℝ) Platform.cpu)
to `true` or `false`.

After unfolding the instances `instDecidableEqNat`, `Nat.decEq`, and `instDecidableEqPlatform`, reduction got stuck at
  (platform ℝ).ctorIdx.beq Platform.cpu.ctorIdx
-/
#guard_msgs in
example : platform ℝ = .cpu := by decide

/--
error: Tactic `decide` failed to reduce
  @decide (platform ℝ = Platform.gpu) (instDecidableEqPlatform (platform ℝ) Platform.gpu)
to `true` or `false`.

After unfolding the instances `instDecidableEqNat`, `Nat.decEq`, and `instDecidableEqPlatform`, reduction got stuck at
  (platform ℝ).ctorIdx.beq Platform.gpu.ctorIdx
-/
#guard_msgs in
example : platform ℝ = .gpu := by decide

/--
error: unsolved goals
x : ℝ^[3]
⊢ (match Classical.choice ⋯ with
    | Platform.cpu => x.sum
    | Platform.gpu => x[0] + (x[1] + x[2])) =
    x.sum
-/
#guard_msgs in
example (x : ℝ^[3]) : platformSum x = x.sum := by
  simp [platformSum, Platform.select, platform, Platform.undetermined, List.finRange_succ]

/-! The `cpu` branch alone: the side goal `platform ℝ = .cpu` is left. -/

/--
error: unsolved goals
case h
x : ℝ^[3]
⊢ platform ℝ = Platform.cpu
-/
#guard_msgs in
example (x : ℝ^[3]) : platformSum x = x.sum := by
  unfold platformSum
  rw [Platform.Lemmas.select_of_cpu]

/-- Both branches: the sum in either order is the `Finset` sum. -/
theorem platformSum_eq_sum {n : Nat} (x : ℝ^[n]) : platformSum x = ∑ i : Fin n, x[i] := by
  unfold platformSum
  split_platform
  · exact Tensor.Lemmas.sum_eq_sum x
  · rw [Fin.sum_univ_def]
    generalize List.finRange n = l
    induction l <;> simp_all

/-! ### Generic in a lawful model: the same -/

section Lawful

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

/-- The sum of two scalars, in one order on the `cpu` and in the other on a `gpu`. -/
def platformAdd (x y : R) : R :=
  Platform.select R (cpu := x + y) (gpu := y + x)

/--
error: Tactic `rfl` failed: The left-hand side
  platformAdd x y
is not definitionally equal to the right-hand side
  x + y

R Rs : Type
inst✝² : RealModelOps R Rs
inst✝¹ : ToReal R
inst✝ : LawfulRealModelOps R
x y : R
⊢ platformAdd x y = x + y
-/
#guard_msgs in
example (x y : R) : platformAdd x y = x + y := by rfl

/-! The `cpu` branch alone: the side goal `platform R = .cpu` is left. -/

/--
error: unsolved goals
case h
R Rs : Type
inst✝² : RealModelOps R Rs
inst✝¹ : ToReal R
inst✝ : LawfulRealModelOps R
x y : R
⊢ platform R = Platform.cpu
-/
#guard_msgs in
example (x y : R) : platformAdd x y = x + y := by
  unfold platformAdd
  rw [Platform.Lemmas.select_of_cpu]

/-- Both branches. -/
example (x y : R) : platformAdd x y = x + y := by
  unfold platformAdd
  split_platform with h
  · rfl
  · apply (LawfulROps.toReal_bijective (R := R)).1
    rw [LawfulRCOps.toReal_add (K := R), LawfulRCOps.toReal_add (K := R), add_comm]

end Lawful

/-! ## At `Float64` the selection is its `cpu` branch -/

example (x : Float64^[3]) : platformSum x = x.sum := rfl
example (x : Float64^[3]) : platformSum x = x.sum := by simp [platformSum]
example (x : Float32^[3]) : platformSum x = x.sum := rfl

/-! ## A map inside each branch elaborates as outside -/

/-- A map in each branch, at `Float64`: the code of each map is compiled at its call site. -/
def platformMap (x : Float64^[16]) : Float64^[16] :=
  Platform.select Float64
    (cpu := x.map fun v => ROps.sin v * 2)
    (gpu := x.map fun v => ROps.cos v * 2)

example (x : Float64^[16]) : platformMap x = x.map fun v => ROps.sin v * 2 := rfl

/-- A map in each branch, generic in the model: the element-wise kernels come from the model. -/
def platformMapGeneric {R Rs : Type} [RealModelOps R Rs] (x : R^[16]) : R^[16] :=
  Platform.select R
    (cpu := x.map fun v => ROps.sin v)
    (gpu := x.map fun v => ROps.cos v)

end NumLean.Tests.Platform
