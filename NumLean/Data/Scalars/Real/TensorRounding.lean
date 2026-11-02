module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.ArrayType.TensorRounding
public import NumLean.Data.Scalars.Real.RealModel
public import NumLean.Data.Scalars.Real.Rounding

@[expose] public section

/-!
# Kernel bounds at `ℝ`

`LawfulRoundingTensorRingOps (Array ℝ) ℝ`: the generic `ArrayType` kernels at the specification
storage, so the instance is the generic proof `ArrayType.lawfulRoundingTensorRingOps`. `ℝ` is the
exact model (`unitRoundoff ℝ = underflowBound ℝ = 0`), so every bound has zero error; `star` is
the identity (`LawfulRoundingROps.star_eq`). `ℂ` is exact too (`LawfulRoundingRCOps (R := ℝ) ℂ`), so
`LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ` is the generic norm-form proof
`ArrayType.lawfulRoundingComplexTensorRingOps`, with `u = η = 0`.
-/

namespace NumLean

open Tensor

instance : LawfulRoundingTensorRingOps (Array ℝ) ℝ := ArrayType.lawfulRoundingTensorRingOps

instance : LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ :=
  ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean
