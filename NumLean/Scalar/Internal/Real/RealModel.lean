module

public import NumLean.Scalar.Real
public import NumLean.Scalar.Internal.Real.HasFlatRepr
public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Scalar.Model
public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra

/-! `RealModelOps ℝ (Array ℝ)` and `ComplexModelOps` at `ℂ`. Internal to `Scalar/Real.lean`, which lists the instances. -/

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
