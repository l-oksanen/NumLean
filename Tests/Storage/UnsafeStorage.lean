/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse

@[expose] public section

/-! The unchecked dispatch of the run-time tests that call a kernel on a store directly ("kernel
applies"). The library dispatches with the safe `IndexArray.Internal.withStorage`; this one reads the
stored representative with `IndexArray.unsafeStorage` and exists only for tests. -/

namespace NumLean.Tests.UnsafeStorage

universe u

variable {n : Nat}

/-- Run the kernel `k` on the stored entries of `x`, at the entry type of its storage: one match on
`x.unsafeStorage`, then `k` at `UInt32`, `UInt64` or `Nat`. `k` must compute the same value at every
width, since the storage of `x` is invisible in the logic.

The function `k` only applies a named `@[specialize]` kernel, so that each branch gets its own copy of
it (a kernel body written inline in the lambda makes it large, and the three branches then share one
copy that takes the instance as a run-time object). -/
@[inline] unsafe def unsafeWithStorage {α : Type u} (x : IndexArray n)
    (k : {ι : Type} → [IndexInteger ι] → (s : IndexInteger.Store ι) → IndexInteger.size s = n → α) :
    α :=
  match x.unsafeStorage with
  | .u32 data h => k (ι := UInt32) data h
  | .u64 data h => k (ι := UInt64) data h
  | .nat data h => k (ι := Nat) data h

end NumLean.Tests.UnsafeStorage
