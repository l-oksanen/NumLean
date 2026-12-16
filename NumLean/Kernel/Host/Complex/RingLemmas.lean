/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Kernel.Complex.Internal.TensorRingOps
public import NumLean.Kernel.Host.Complex.Ring
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Rounding.ScalarInstances
public import NumLean.Rounding.Internal.ComplexHost

/-!
# `TensorRingOps` of a complex scalar on the host: the laws

In the namespace `Host.Cx.Lemmas`, for `Host.Cx.tensorRingOps32` and `Host.Cx.tensorRingOps64`:

* `tensorRingOps32_eq_generic`, `tensorRingOps64_eq_generic`: **it is NumLean's generic instance** `instTensorRingOpsOfArrayType`,
  bit for bit on floats: the products by strips are the plain products (`Cx.Internal.tensorRingOpsStrips_eq`) and the complex
  kernels compute the `Vector` specification of each method (`Cx.Internal.tensorRingOps_eq_generic`);
* `lawfulTensorRingOps32`, `lawfulTensorRingOps64`: **every law of `LawfulTensorRingOps`**;
* `lawfulRoundingComplexTensorRingOps32`, `lawfulRoundingComplexTensorRingOps64`: **the rounding laws**, from the proof for the
  generic instance (`ArrayType.lawfulRoundingComplexTensorRingOps`, `Rounding/Internal/ComplexHost.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx.Lemmas

open NumLean.Tensor

/-- **`Host.Cx.tensorRingOps32` is NumLean's generic instance** at `Complex32`. -/
theorem tensorRingOps32_eq_generic :
    tensorRingOps32 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) :=
  (KernelLang.Cx.Internal.tensorRingOpsStrips_eq (R := Float32) _ _).trans
    (KernelLang.Cx.Internal.tensorRingOps_eq_generic (R := Float32))

/-- **`Host.Cx.tensorRingOps64` is NumLean's generic instance** at `Complex64`. -/
theorem tensorRingOps64_eq_generic :
    tensorRingOps64 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) :=
  (KernelLang.Cx.Internal.tensorRingOpsStrips_eq (R := Float64) _ _).trans
    (KernelLang.Cx.Internal.tensorRingOps_eq_generic (R := Float64))

/-- **Every law of `LawfulTensorRingOps` for the launches on `Complex32`.** -/
theorem lawfulTensorRingOps32 : @LawfulTensorRingOps (Buffer Complex32) Complex32 _ _ _ _ tensorRingOps32 :=
  tensorRingOps32_eq_generic ▸ TensorRingOps.Internal.lawfulOfArrayType

/-- **The rounding laws of the launches on `Complex32`.** -/
theorem lawfulRoundingComplexTensorRingOps32 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _ tensorRingOps32 :=
  tensorRingOps32_eq_generic ▸ ArrayType.lawfulRoundingComplexTensorRingOps

/-- **Every law of `LawfulTensorRingOps` for the launches on `Complex64`.** -/
theorem lawfulTensorRingOps64 : @LawfulTensorRingOps (Buffer Complex64) Complex64 _ _ _ _ tensorRingOps64 :=
  tensorRingOps64_eq_generic ▸ TensorRingOps.Internal.lawfulOfArrayType

/-- **The rounding laws of the launches on `Complex64`.** -/
theorem lawfulRoundingComplexTensorRingOps64 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _ tensorRingOps64 :=
  tensorRingOps64_eq_generic ▸ ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean.KernelLang.Host.Cx.Lemmas
