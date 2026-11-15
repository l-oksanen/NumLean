module

public import NumLean
public meta import NumLean

/-! `ComplexModelOps` extends `ComplexTensorKernelOps`, and the instances at `Complex64`,
`Complex32` and `ℂ` fill it with the generic instance of
`NumLean/Interface/Host/Internal/TensorKernel.lean` (no kernel field is written in them): the
projection of the model is the generic instance (`rfl`), and the lawful class resolves. -/

@[expose] public section

namespace NumLean.Tests.ComplexTensorKernelCoherence

open NumLean

example :
    (ComplexModelOps.toComplexTensorKernelOps :
      ComplexTensorKernelOps (Buffer Complex64) Complex64) =
    instComplexTensorKernelOpsOfArrayType := rfl

example :
    (ComplexModelOps.toComplexTensorKernelOps :
      ComplexTensorKernelOps (Buffer Complex32) Complex32) =
    instComplexTensorKernelOpsOfArrayType := rfl

noncomputable example :
    (ComplexModelOps.toComplexTensorKernelOps :
      ComplexTensorKernelOps (Array ℂ) ℂ) =
    instComplexTensorKernelOpsOfArrayType := rfl

example : LawfulComplexTensorKernelOps (Buffer Complex64) Complex64 := inferInstance
example : LawfulComplexTensorKernelOps (Buffer Complex32) Complex32 := inferInstance
noncomputable example : LawfulComplexTensorKernelOps (Array ℂ) ℂ := inferInstance

end NumLean.Tests.ComplexTensorKernelCoherence
