/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Diamond tests for the ordered scatter-add of the float scalars.

The instances `TensorScatterAddOps (Buffer K) K` of `K = Float32, Float64, Complex32, Complex64` are the generic
instance under a name (`Interface/Host/Float.lean`), below the kernel language, so every module sees
the same one; the code of the instances of `Float32` and `Float64` is the dispatch of the host
(`KernelLang.Host.tensorScatterAddOpsAuto32`, `tensorScatterAddOpsAuto64`), attached by `@[csimp]` and equal to
them (`KernelLang.Host.Lemmas.tensorScatterAddOpsAuto32_eq`). Here: instance search finds the named instance, which
is the generic one at `with_reducible_and_instances rfl`, and the exact law is found for it.
-/

namespace NumLean.Tests.FloatTensorScatterDiamonds

open NumLean

example : (inferInstance : TensorScatterAddOps (Buffer Float64) Float64) = instTensorScatterAddOpsBufferFloat64 := by
  with_reducible rfl
example : (inferInstance : TensorScatterAddOps (Buffer Float32) Float32) = instTensorScatterAddOpsBufferFloat32 := by
  with_reducible rfl
example : (inferInstance : TensorScatterAddOps (Buffer Complex64) Complex64) =
    instTensorScatterAddOpsBufferComplex64 := by
  with_reducible rfl
example : (inferInstance : TensorScatterAddOps (Buffer Complex32) Complex32) =
    instTensorScatterAddOpsBufferComplex32 := by
  with_reducible rfl

example : (inferInstance : TensorScatterAddOps (Buffer Float64) Float64) = instTensorScatterAddOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorScatterAddOps (Buffer Float32) Float32) = instTensorScatterAddOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorScatterAddOps (Buffer Complex64) Complex64) = instTensorScatterAddOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorScatterAddOps (Buffer Complex32) Complex32) = instTensorScatterAddOpsOfArrayType := by
  with_reducible_and_instances rfl

/-- The code of the instance is the dispatch of the host, which is equal to it. -/
example : KernelLang.Host.tensorScatterAddOpsAuto64 = (inferInstance : TensorScatterAddOps (Buffer Float64) Float64) :=
  KernelLang.Host.Lemmas.tensorScatterAddOpsAuto64_eq
example : KernelLang.Host.tensorScatterAddOpsAuto32 = (inferInstance : TensorScatterAddOps (Buffer Float32) Float32) :=
  KernelLang.Host.Lemmas.tensorScatterAddOpsAuto32_eq

example : LawfulTensorScatterAddOps (Buffer Float64) Float64 := by
  with_reducible_and_instances exact inferInstance
example : LawfulTensorScatterAddOps (Buffer Float32) Float32 := by
  with_reducible_and_instances exact inferInstance
example : LawfulTensorScatterAddOps (Buffer Complex64) Complex64 := by
  with_reducible_and_instances exact inferInstance
example : LawfulTensorScatterAddOps (Buffer Complex32) Complex32 := by
  with_reducible_and_instances exact inferInstance

end NumLean.Tests.FloatTensorScatterDiamonds
