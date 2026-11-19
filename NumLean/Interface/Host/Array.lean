module

public import NumLean.Interface.Host.Internal.Array

/-!
# `Array` as an `ArrayType`

The instance `ArrayType (Array K) K`: `Array K` is the specification storage (used at `ℝ` and for
the exact laws). Construction: `Internal/Array.lean`.
-/

@[expose] public section

namespace NumLean

/-- `Array K` is its own specification storage. -/
instance {K : Type w} : ArrayType (Array K) K :=
  NumLean.Internal.instArrayTypeArray

end NumLean

