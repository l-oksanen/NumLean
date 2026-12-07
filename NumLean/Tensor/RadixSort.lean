/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.RadixSortDispatch

/-!
# Radix sort of index arrays

`Tensor.radixSort? bound keys` is the stable sort permutation of the keys `keys` (an `IndexArray n`, of any storage),
all below `bound`: the `LookupMap n n` that maps a sorted position to a source position, `none` where a key is not
below `bound` (`Lemmas.radixSort?_eq_none_iff`). It is an LSD radix sort whose every pass is one call of the stable
`bucket?` (`Tensor/Indirect.lean`) on digit keys wrapped as an `IndexArray` without a copy.

Its meaning is `Tensor.Lemmas.radixSort?_spec` (`Tensor/RadixSortLemmas.lean`): the permutation is a `StableSortOf` the
keys, so it is Mathlib's `Tuple.sort` of them (`Lemmas.get_radixSort?`). The kernel is written once over the entries of
an `IndexInteger` store, so that it sorts the three storages of an `IndexArray`, and `Tensor.Internal.radixSort`
(`Tensor/Internal/RadixSortDispatch.lean`) dispatches on the storage once. The kernel and its proofs are
`Tensor.Internal.radixSortAt?` and `Tensor.Internal.radixSortAt?_spec` (`Tensor/Internal/RadixSort.lean`,
`Tensor/Internal/RadixSortSpec.lean`), which the sparse kernels call directly on a store.
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- The stable sort permutation of the keys `keys`, all below `bound`: sorted position ↦ source position. One
`bucket?` pass when `bound` is small next to `n`, an LSD radix sort of `bucket?` passes otherwise. `none` exactly
where a key is not below `bound`. Never panics. -/
def radixSort? (bound : Nat) {n : Nat} (keys : IndexArray n) : Option (LookupMap n n) :=
  if h : keys.Bounded bound then some (Internal.radixSort bound keys h) else none

end Tensor
end NumLean
