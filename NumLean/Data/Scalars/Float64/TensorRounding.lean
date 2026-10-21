module

public import NumLean.Data.ArrayType.TensorRounding
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Data.Scalars.Float64.HasFlatRepr
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Data.Scalars.Float64.RealModel

@[expose] public section

/-!
# Kernel bounds for `Float`

`LawfulRoundingTensorRingOps (Buffer Float) Float`: the `TensorRingOps` instance of packed `Float`
tensors is the generic `ArrayType` one, so each field is the generic theorem of
`NumLean/Data/ArrayType/TensorRounding.lean`; `star` is the identity on `Float`. The bounds hold for
every IEEE evaluation of the kernels, in particular for the `-ffp-contract=off` C loops
(rule 5 of the rounding plan).
-/

namespace NumLean

open Tensor

instance : LawfulRoundingTensorRingOps (Buffer Float) Float where
  tensorSum_error_le := ArrayType.tensorSum_error_le
  tensorDot_error_le := ArrayType.tensorDot_error_le (fun _ => rfl)
  tensorScal_error_le := ArrayType.tensorScal_error_le
  tensorMul_error_le := ArrayType.tensorMul_error_le
  tensorAxpy_error_le := ArrayType.tensorAxpy_error_le
  tensorAxpySelf_error_le := ArrayType.tensorAxpySelf_error_le
  tensorGer_error_le := ArrayType.tensorGer_error_le
  tensorGemv_error_le := ArrayType.tensorGemv_error_le
  tensorGemm_error_le := ArrayType.tensorGemm_error_le

end NumLean
