module

public import NumLean.SmallTensor.Internal.Packed
public import NumLean.SmallTensor.Basic

/-!
# The instance of `SmallTensorOps` at `ℚ`

`instSmallTensorOpsRat` is the family for exact rational arithmetic on `Array ℚ` storage (`ℚ` has no
`ByteRepr`), listed in `Basic.lean`; it is `SmallTensor.packedOps (Array ℚ)`.

`ℚ` is the exact reference scalar for tests and cold paths; it is slow (rational arithmetic and `Array ℚ`
storage). `ToReal ℚ` is the cast (`instToRealRat`), `IEEEBinary.toRat` is the exact rational value of any
float, and `IEEEBinary.cast_toRat` says `(toRat x : ℝ) = toReal x` for every `x`. `det`, `perm`, `dot` and
`cross` run the same `SmallTensor` code as the floats, so their exact result at `ℚ` is compared with the
specification at `ℝ` by one statement: `SmallTensor.toReal_det`, `toReal_perm`, `toReal_dot`,
`toReal_cross` (`MapLemmas.lean`). The other exact scalar is `AdaptiveFloat F`
(`Internal/Scalars/AdaptiveFloat.lean`).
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
