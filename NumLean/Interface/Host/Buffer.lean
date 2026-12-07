/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.Buffer

/-!
# `Buffer` as an `ArrayType`

The instance `ArrayType (Buffer K) K` for every `ByteRepr K`: every method is a direct `Buffer`
function, `copyRange` is a `memcpy` (`Storage/Buffer/Ops.lean`). Construction:
`Internal/Buffer.lean`.
-/

@[expose] public section

namespace NumLean

/-- Packed arrays are an `ArrayType` for every `ByteRepr K`; `replicate`, `ofFn` and `ofFnBlocks`
allocate without a fill. -/
@[inline] instance {K : Type} {n : Nat} [ByteRepr K n] [NeZero n] : ArrayType (Buffer K) K :=
  NumLean.Internal.instArrayTypeBuffer

end NumLean

