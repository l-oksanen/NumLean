module

public import NumLean.SmallTensor.Internal.Packed
public import NumLean.SmallTensor.Basic

/-!
# The instance of `SmallTensorOps` at `ℚ`

`instSmallTensorOpsRat` is the family for exact rational arithmetic on `Array ℚ` storage (`ℚ` has no
`ByteRepr`), listed in `Basic.lean`; it is `SmallTensor.packedOps (Array ℚ)`.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace SmallTensor

/-- The exact rational family: `Array ℚ` storage. -/
instance instSmallTensorOpsRat : SmallTensorOps ℚ (fun s => SmallTensor.Packed (Array ℚ) s.numel) :=
  SmallTensor.packedOps (Array ℚ)

end SmallTensor

end NumLean
