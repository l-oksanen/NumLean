/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! The instances of `TensorKernelOps` found at the scalars: at `Float64`/`Float32` the instances of the host with
the compiled folds of the maximum (`Kernel/Host/MapAuto.lean`), and the generic instance at `ℝ`. The models
(`RealModelOps`) carry the element-wise kernels: a generic `[RealModelOps R Rs]` gives `TensorKernelOps Rs R`, and
at a concrete scalar the model's is the instance above (`Tests/Algebra/VectorSpaceDiamonds.lean`). -/

open NumLean

example : (inferInstance : TensorKernelOps (Buffer Float64) Float64) =
    KernelLang.Host.instTensorKernelOpsF64 := rfl
example : (inferInstance : TensorKernelOps (Buffer Float32) Float32) =
    KernelLang.Host.instTensorKernelOpsF32 := rfl
example : (inferInstance : TensorKernelOps (Array ℝ) ℝ) =
    instTensorKernelOpsOfArrayType := rfl

example : LawfulTensorKernelOps (Buffer Float64) Float64 := inferInstance
example : LawfulTensorKernelOps (Buffer Float32) Float32 := inferInstance
example : LawfulTensorKernelOps (Array ℝ) ℝ := inferInstance
