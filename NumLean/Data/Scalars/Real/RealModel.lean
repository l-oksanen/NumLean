module

public import NumLean.Data.Scalars.Real
public import NumLean.Interfaces.RealModel

@[expose] public section

namespace NumLean

/-- `ℝ` as a NumLean real model, with Mathlib's `Vector ℝ` as the vector type. All fields inferred, `axpy` from `instAxpyReal`. -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Vector ℝ) where
  toAxpy := inferInstance

noncomputable instance instLawfulRealModelReal : LawfulRealModel ℝ := {}

end NumLean
