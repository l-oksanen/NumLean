module

public import NumLean.Tensor.Internal.RadixSortSpec

/-!
# Radix sort of packed keys

`Tensor.radixSort? bound keys` is a stable sort permutation of the 64-bit keys `keys` (a `Buffer UInt64`), all below
`bound`: the `LookupMap keys.size keys.size` that maps a sorted position to a source position, `none` where a size
does not fit or a pass is rejected. It is an LSD radix sort whose every pass is one call of the stable `bucket?`
(`Tensor/Indirect.lean`).

Its meaning is `Tensor.Lemmas.radixSort?_spec` (`Tensor/RadixSortLemmas.lean`): the permutation is a `StableSortOf` the
keys. The kernel is written once over the entries of an `IndexInteger` store, so that it sorts the three storages of an
`IndexArray`; it and its proofs are `Tensor.Internal.radixSortAt?` and `Tensor.Internal.radixSortAt?_spec`
(`Tensor/Internal/RadixSort.lean`, `Tensor/Internal/RadixSortSpec.lean`), which the sparse kernels call directly.
-/

@[expose] public section

namespace NumLean
namespace Tensor

open NumLean.Tensor.Lemmas

/-- A stable sort permutation of 64-bit keys `keys`, all below `bound`: sorted position ↦ source position. One
`bucket?` pass when `bound` is small next to `keys.size`, an LSD radix sort of `bucket?` passes otherwise. `none`
where `keys.size` does not fit a `USize` or below `2 ^ 63`, or where a pass is rejected. Never panics. -/
def radixSort? (bound : Nat) (keys : Buffer UInt64) : Option (LookupMap keys.size keys.size) :=
  Internal.radixSortAt? (ι := UInt64) keys rfl bound

end Tensor
end NumLean
