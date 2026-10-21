module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.Scalars.Complex64.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.Rounding

@[expose] public section

/-!
# Kernel bounds for `Complex64`

`LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64` for the native
`instTensorRingOpsBufferComplex64`: `Complex64.tensorDot`, `tensorGemv` and `tensorGemm` have the
generic `ArrayType` bodies as logical definitions, so each field is the generic norm-form theorem of
`NumLean/Data/ArrayType/ComplexTensorRounding.lean`. The C kernels (`c/complex64_tensor_ops.c`) add
in the order of the `for_all` loop, and the bounds hold for every IEEE evaluation, in particular
with `-ffp-contract=off` (rule 5 of the rounding plan).
-/

namespace NumLean

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 where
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
