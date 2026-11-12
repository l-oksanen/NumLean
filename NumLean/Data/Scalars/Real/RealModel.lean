module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Data.Scalars.Real.ComplexModel
public import NumLean.Data.Scalars.Real.HasFlatRepr
public import NumLean.Data.Tensor.Algebra.Lawful
public import NumLean.Interfaces.RealModel
public import NumLean.Data.ArrayType.TensorKernel
public import NumLean.Data.ArrayType.ComplexTensorKernel
public import NumLean.Interfaces.ComplexModel
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra

@[expose] public section

namespace NumLean

/-- `ℝ` as a NumLean real model, with `Array ℝ` as the storage. All fields inferred (the generic
`TensorType` and `TensorRingOps` instances of `ArrayType`), `axpy` from `instAxpyReal`. -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Array ℝ) where
  toAxpy := inferInstance

noncomputable instance instLawfulRealModelOpsReal : LawfulRealModelOps ℝ := {}

/-- `ℂ` over `ℝ`, with `Array ℂ` as the storage. All fields inferred, `axpy` from `Axpy ℂ ℂ`. -/
noncomputable instance instComplexModelOpsComplex : ComplexModelOps ℝ ℂ (Array ℂ) where
  toAxpy := inferInstance

noncomputable instance instLawfulComplexModelOpsComplex : LawfulComplexModelOps ℂ := {}

end NumLean
