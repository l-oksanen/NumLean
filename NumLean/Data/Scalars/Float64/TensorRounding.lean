module

public import NumLean.Data.ArrayType.TensorRounding
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Data.Scalars.Float64.HasFlatRepr
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Data.Scalars.Float64.RealModel

@[expose] public section

/-!
# Kernel bounds for `Float64`

`LawfulRoundingTensorRingOps (Buffer Float64) Float64`: the `TensorRingOps` instance of packed `Float64`
tensors is the generic `ArrayType` one, so the instance is the generic proof
`ArrayType.lawfulRoundingTensorRingOps` (`NumLean/Data/ArrayType/TensorRounding.lean`); `star` is
the identity on `Float64`. The bounds hold for every IEEE evaluation of the kernels, in particular for
the `-ffp-contract=off` C loops (rule 5 of the rounding plan).
-/

namespace NumLean

open Tensor

instance : LawfulRoundingTensorRingOps (Buffer Float64) Float64 :=
  ArrayType.lawfulRoundingTensorRingOps

end NumLean
