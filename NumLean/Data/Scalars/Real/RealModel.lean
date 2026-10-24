module

public import NumLean.Data.Scalars.Real
public import NumLean.Data.Scalars.Real.ComplexModel
public import NumLean.Data.Tensor.Algebra.Lawful
public import NumLean.Interfaces.RealModel
public import NumLean.Interfaces.ComplexModel
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra

@[expose] public section

namespace NumLean

/-- `ℝ` as a NumLean real model, with `Array ℝ` as the storage. All fields inferred (the generic
`TensorType` and `TensorRingOps` instances of `ArrayType`), `axpy` from `instAxpyReal`. -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Array ℝ) where
  toAxpy := inferInstance

noncomputable instance instLawfulRealModelReal : LawfulRealModel ℝ := {}

/-- `ℂ` over `ℝ`, with `Array ℂ` as the storage. All fields inferred, `axpy` from `Axpy ℂ ℂ`. -/
noncomputable instance instComplexModelOpsComplex : ComplexModelOps ℝ ℂ (Array ℂ) where
  toAxpy := inferInstance

noncomputable instance instLawfulComplexModelOpsComplex : LawfulComplexModelOps ℂ := {}

/-! `ℝ^[n]` and `ℂ^[n]` (stored in `Array ℝ` and `Array ℂ`) are normed inner product spaces. -/

open scoped Bridge in
noncomputable example : NormedAddCommGroup (Tensor ℝ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : InnerProductSpace ℝ (Tensor ℝ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : NormedAddCommGroup (Tensor ℂ (Fin 3)) := inferInstance

open scoped Bridge in
noncomputable example : InnerProductSpace ℂ (Tensor ℂ (Fin 3)) := inferInstance

end NumLean
