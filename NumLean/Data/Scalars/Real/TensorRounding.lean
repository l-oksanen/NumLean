module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.ArrayType.TensorRounding
public import NumLean.Data.Scalars.Real.RealModel
public import NumLean.Data.Scalars.Real.Rounding

@[expose] public section

/-!
# Kernel bounds at `ℝ`

`LawfulRoundingTensorRingOps (Array ℝ) ℝ`: the generic `ArrayType` kernels at the specification
storage. `ℝ` is the exact model (`unitRoundoff ℝ = underflowBound ℝ = 0`), so every bound has zero
error; `star` is the identity (`star_trivial`). `ℂ` is exact too (`LawfulRoundingRCOps (R := ℝ) ℂ`), so
`LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ` has the generic norm-form bounds with `u = η = 0`.
-/

namespace NumLean

open Tensor

noncomputable instance : LawfulRoundingTensorRingOps (Array ℝ) ℝ where
  tensorSum_error_le := ArrayType.tensorSum_error_le
  tensorDot_error_le := ArrayType.tensorDot_error_le star_trivial
  tensorScal_error_le := ArrayType.tensorScal_error_le
  tensorMul_error_le := ArrayType.tensorMul_error_le
  tensorAxpy_error_le := ArrayType.tensorAxpy_error_le
  tensorAxpySelf_error_le := ArrayType.tensorAxpySelf_error_le
  tensorGer_error_le := ArrayType.tensorGer_error_le
  tensorGemv_error_le := ArrayType.tensorGemv_error_le
  tensorGemm_error_le := ArrayType.tensorGemm_error_le

noncomputable instance : LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ where
  tensorSum_error_le := ArrayType.tensorSum_norm_error_le
  tensorDot_error_le := ArrayType.tensorDot_norm_error_le
  tensorScal_error_le := ArrayType.tensorScal_norm_error_le
  tensorMul_error_le := ArrayType.tensorMul_norm_error_le
  tensorAxpy_error_le := ArrayType.tensorAxpy_norm_error_le
  tensorAxpySelf_error_le := ArrayType.tensorAxpySelf_norm_error_le
  tensorGer_error_le := ArrayType.tensorGer_norm_error_le
  tensorGemv_error_le := ArrayType.tensorGemv_norm_error_le
  tensorGemm_error_le := ArrayType.tensorGemm_norm_error_le

end NumLean
