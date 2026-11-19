module

public import NumLean.Interface.Host.Internal.BufferTensorKernel

/-!
# The `Buffer` kernels

The `Buffer` fast path `TensorKernelOps (Buffer K) K`, at default priority over the generic one: a
map or zip over a contiguous layout is `Buffer.mapInPlace` / `Buffer.zipWithInPlace`. Construction:
`Internal/BufferTensorKernel.lean`.
-/

@[expose] public section

namespace NumLean

/-- The element-wise maps and map-reductions on packed `Buffer` storage: the contiguous
whole-storage
case runs `Buffer.mapInPlace`/`zipWithInPlace` (see the module doc). Default priority, so it wins
over the generic `low` instance. -/
instance instTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K]
    [HasDefaultFlatRepr K (Buffer K)] : TensorKernelOps (Buffer K) K :=
  NumLean.Internal.instTensorKernelOpsBuffer

end NumLean

