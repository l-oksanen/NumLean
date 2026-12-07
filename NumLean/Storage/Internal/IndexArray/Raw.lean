/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArrayLemmas

/-!
# `IndexArray`: the stored representative

`unsafeStorage` is the view of an array as the `Storage` that it holds, for foreign code and for tests that
observe the width. No kernel runs behind it: the operations dispatch with the safe `Internal.withStorage`. It is the
one trusted line of the foreign-code interface (`scripts/trusted_sites.txt`).

`IndexArray.ofBuffer`, `toBuffer` and `toBuffer64Wrapping` (`Storage/IndexArray.lean`) are written over `IndexWord`
(`Storage/Internal/IndexArray/Storage.lean`); their laws are in `IndexArray.Lemmas` (`Storage/IndexArrayLemmas.lean`).
-/

@[expose] public section

namespace NumLean

namespace IndexArray

/-- The representative of `x` that is stored: its `Storage`, without a copy. Like
`Buffer.unsafeToByteArray` it is the reinterpreting view, for foreign code, for tests that observe the
width. No kernel runs behind it: the operations dispatch with the safe `Internal.withStorage`. Two arrays that
are equal need not have the same storage, so it is never used to define a logical value. -/
unsafe def unsafeStorage {n : Nat} (x : IndexArray n) : Storage n := unsafeCast x

/-- The machine-word read `Internal.uentry x i` (a word read and its `USize` conversion, for an entry that is
used as a position) is `x[i]` truncated to a `USize`, for every entry. -/
theorem Internal.uentry_eq_getElem {n : Nat} (x : IndexArray n) (i : USize) (hi : i.toNat < n) :
    Internal.uentry x i hi = x[i.toNat].toUSize :=
  Internal.uentry_eq x i hi

end IndexArray

end NumLean
