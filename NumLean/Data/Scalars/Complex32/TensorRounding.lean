module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.Scalars.Complex32.HasFlatRepr
public import NumLean.Data.Scalars.Complex32.Rounding

@[expose] public section

/-!
# Kernel bounds for `Complex32`

`LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32`: the `TensorRingOps` instance of
packed `Complex32` tensors is the generic `ArrayType` one, so each field is the generic norm-form
theorem of `NumLean/Data/ArrayType/ComplexTensorRounding.lean`.
-/

namespace NumLean

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 where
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
