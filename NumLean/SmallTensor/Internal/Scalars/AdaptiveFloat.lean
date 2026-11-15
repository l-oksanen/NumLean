module

public import NumLean.SmallTensor.Internal.Scalars.Rat
public import NumLean.Scalar.AdaptiveFloat.Instances
/-!
# `AdaptiveFloat F` as a scalar of `SmallTensor`

The `SmallTensorOps` instance of tensors of `AdaptiveFloat F`, stored as an `Array` of packed
values (the entries have variable size). It waits here, separate from the scalar instances in
`NumLean/Scalar/AdaptiveFloat/Instances.lean`, until `SmallTensor` moves.
-/

@[expose] public section

namespace NumLean

namespace SmallTensor

/-- Tensors of `AdaptiveFloat F`: an `Array` of packed values. -/
instance instSmallTensorOpsAdaptiveFloat {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] :
    SmallTensorOps (AdaptiveFloat F) (fun s => SmallTensor.Packed (Array (AdaptiveFloat F)) s.numel) :=
  SmallTensor.packedOps (Array (AdaptiveFloat F))

end SmallTensor

end NumLean
