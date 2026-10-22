module

public import NumLean.Data.ArrayType.TensorRounding
public import NumLean.Data.Scalars.Float32.Algebra
public import NumLean.Data.Scalars.Float32.HasFlatRepr
public import NumLean.Data.Scalars.Float32.Rounding

@[expose] public section

/-!
# Kernel bounds for `Float32`

`LawfulRoundingTensorRingOps (Buffer Float32) Float32`: the `TensorRingOps` instance of packed `Float32`
tensors is the generic `ArrayType` one, so the instance is the generic proof
`ArrayType.lawfulRoundingTensorRingOps` (`NumLean/Data/ArrayType/TensorRounding.lean`); `star` is
the identity on `Float32`. The bounds hold for every IEEE evaluation of the kernels, in particular for
the `-ffp-contract=off` C loops (rule 5 of the rounding plan).
-/

namespace NumLean

open Tensor

instance : LawfulRoundingTensorRingOps (Buffer Float32) Float32 :=
  ArrayType.lawfulRoundingTensorRingOps

end NumLean
