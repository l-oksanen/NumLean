module

public import NumLean.Tensor.Internal.RadixSortSpec

/-!
# Radix sort of packed keys

`Tensor.radixSortAt? s hs bound` is a stable sort permutation of the `n` entries of an index store `s` (the
`IndexInteger` store of an `IndexArray` of any storage), all below `bound`: the `LookupMap n n` that maps a sorted
position to a source position, `none` where a size does not fit or a pass is rejected. Its meaning is
`radixSortAt?_spec`: the permutation is a `StableSortOf` the entries (`Tensor/Indirect.lean`). `radixSort? bound keys` is
the case of 64-bit keys, a `Buffer UInt64`.

It is an LSD radix sort whose every pass is one call of the stable `bucket?` on a `Buffer UInt64` of digit keys
(`Tensor/Indirect.lean`), so it is in its own file: the kernel (`Internal/RadixSort.lean`) calls `bucket?`, and
`Bucket.lean` cannot import it. The kernel and its proofs are in `Tensor/Internal/RadixSort.lean` and
`Tensor/Internal/RadixSortSpec.lean`; `radixSortAt?` is `@[inline]`, so that a caller gets the kernel specialised to its entry type.
-/

@[expose] public section

namespace NumLean
namespace Tensor

open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι] {n : Nat}

/-- A stable sort permutation of the `n` entries of the store `s` (`hs`), all below `bound`: sorted position ↦
source position. One `bucket?` pass when `bound` is small next to `n`, an LSD radix sort of `bucket?` passes
otherwise. `none` where `n` does not fit a `USize` or below `2 ^ 63`, or where a pass is rejected. Never panics. -/
@[inline] def radixSortAt? (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (bound : Nat) :
    Option (LookupMap n n) :=
  Internal.radixSortAt? s hs bound

/-- **`radixSortAt?` is a stable sort.** For keys `key` that are the entries of `s` (`hkey`) and below `bound`
(`hb`), the permutation it returns reads them in non-decreasing order and keeps the order of equal keys. -/
theorem radixSortAt?_spec (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (bound : Nat)
    (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s),
      key ⟨k.toNat, hs ▸ hk⟩ = IndexInteger.toNat (IndexInteger.uget s k hk))
    (hb : ∀ k, key k < bound) {perm : LookupMap n n} (h : radixSortAt? s hs bound = some perm) :
    StableSortOf key perm.get :=
  Internal.radixSortAt?_spec s hs bound key hkey hb h

/-- A stable sort permutation of 64-bit keys `keys`, all below `bound`: `radixSortAt?` on the `Buffer UInt64`. -/
def radixSort? (bound : Nat) (keys : Buffer UInt64) : Option (LookupMap keys.size keys.size) :=
  radixSortAt? (ι := UInt64) keys rfl bound

/-- `radixSort?` is a stable sort of the keys `keys.getNat!`. -/
theorem radixSort?_spec (bound : Nat) (keys : Buffer UInt64) (hb : ∀ i : Fin keys.size, keys.getNat! i < bound)
    {perm : LookupMap keys.size keys.size} (h : radixSort? bound keys = some perm) :
    StableSortOf (fun i => keys.getNat! i) perm.get :=
  radixSortAt?_spec (ι := UInt64) keys rfl bound (fun i => keys.getNat! i)
    (fun k hk => by
      rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ hk, ← Buffer.Lemmas.uget_eq_get]
      rfl)
    hb h

end Tensor
end NumLean
