module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.Scalars.Complex32.HasFlatRepr
public import NumLean.Data.Scalars.Complex32.Rounding

@[expose] public section

/-!
# Kernel bounds for `Complex32`

`LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32`: the `TensorRingOps` instance of
packed `Complex32` tensors is the generic `ArrayType` one, so the instance is the generic proof
`ArrayType.lawfulRoundingComplexTensorRingOps` (`NumLean/Data/ArrayType/ComplexTensorRounding.lean`).
-/

namespace NumLean

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 :=
  ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean
