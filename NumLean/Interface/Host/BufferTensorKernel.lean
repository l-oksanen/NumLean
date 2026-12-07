/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.BufferTensorKernel

/-!
# The `Buffer` kernels

`instTensorKernelOpsBuffer`: the `Buffer` fast path `TensorKernelOps (Buffer K) K`: a map or zip over a
contiguous layout is `Buffer.mapInPlace` / `Buffer.zipWithInPlace`. A definition, **not an instance**: a scalar
declares its instance with it (`Float32`, `Float64`: `Kernel/Host/Ops/MapMax.lean`, which adds the compiled fold of
the maximum). Construction: `Internal/BufferTensorKernel.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The element-wise maps and map-reductions on packed `Buffer` storage: the contiguous whole-storage case runs
`Buffer.mapInPlace`/`zipWithInPlace` (see the module doc). Not an instance. -/
@[instance_reducible] def instTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K]
    [HasDefaultFlatRepr K (Buffer K)] : TensorKernelOps (Buffer K) K :=
  NumLean.Internal.instTensorKernelOpsBuffer

end NumLean

