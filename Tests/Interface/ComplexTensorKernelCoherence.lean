/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! The instance of `ComplexTensorKernelOps` found at `Complex64`, `Complex32` and `ℂ` is the generic
instance of `NumLean/Interface/Host/Internal/TensorKernel.lean` (`rfl`), and the lawful class
resolves. The models (`ComplexModelOps`) do not carry the element-wise kernels. -/

@[expose] public section

namespace NumLean.Tests.ComplexTensorKernelCoherence

open NumLean

example :
    (inferInstance :
      ComplexTensorKernelOps (Buffer Complex64) Complex64) =
    instComplexTensorKernelOpsOfArrayType := rfl

example :
    (inferInstance :
      ComplexTensorKernelOps (Buffer Complex32) Complex32) =
    instComplexTensorKernelOpsOfArrayType := rfl

noncomputable example :
    (inferInstance :
      ComplexTensorKernelOps (Array ℂ) ℂ) =
    instComplexTensorKernelOpsOfArrayType := rfl

example : LawfulComplexTensorKernelOps (Buffer Complex64) Complex64 := inferInstance
example : LawfulComplexTensorKernelOps (Buffer Complex32) Complex32 := inferInstance
noncomputable example : LawfulComplexTensorKernelOps (Array ℂ) ℂ := inferInstance

end NumLean.Tests.ComplexTensorKernelCoherence
