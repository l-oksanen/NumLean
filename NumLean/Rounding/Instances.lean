/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Float
public import NumLean.Kernel.Host.AutoLemmas
public import NumLean.Rounding.Internal.ComplexHost
public import NumLean.Rounding.Internal.Host
public import NumLean.Rounding.ScalarInstances
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Kernel.Host.Model

@[expose] public section

/-!
# The rounding instances of the tensor algebra

One instance per scalar type and its storage:
* `LawfulRoundingTensorRingOps (Buffer Float64) Float64` and `LawfulRoundingTensorRingOps (Buffer Float32) Float32`:
  the rounding laws of the instances of the float scalars, `KernelLang.Host.tensorRingOpsAuto64` and
  `tensorRingOpsAuto32` (the dispatch between the generic loops and the compiled kernels,
  `Kernel/Host/Auto.lean`), which are `KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto64` and
  `lawfulRoundingTensorRingOpsAuto32`. Both branches of the dispatch are within the bounds, the compiled
  kernels with fused multiply-adds and their own order of summation;
* `LawfulRoundingTensorRingOps (Array ℝ) ℝ`, and `LawfulRoundingComplexTensorRingOps` at `Buffer Complex64`,
  `Buffer Complex32` and `Array ℂ`, each the generic proof `ArrayType.lawfulRounding…` of `Internal/Host.lean`
  and `Internal/ComplexHost.lean`. `star` is the identity on the real scalars.

The rounding instances of the scalars themselves (`LawfulRoundingROps`, `LawfulRoundingRCOps`, the values of `u`
and `η`) are in `Rounding/ScalarInstances.lean`, which this file imports.
-/

namespace NumLean

open Tensor

instance : LawfulRoundingTensorRingOps (Buffer Float64) Float64 :=
  KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto64

instance : LawfulRoundingTensorRingOps (Buffer Float32) Float32 :=
  KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto32

instance : LawfulRoundingTensorRingOps (Array ℝ) ℝ := ArrayType.lawfulRoundingTensorRingOps

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 :=
  ArrayType.lawfulRoundingComplexTensorRingOps (Ks := Buffer Complex64) (K := Complex64)

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 :=
  ArrayType.lawfulRoundingComplexTensorRingOps

instance : LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ :=
  ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean
