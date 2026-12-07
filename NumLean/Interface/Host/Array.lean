/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

