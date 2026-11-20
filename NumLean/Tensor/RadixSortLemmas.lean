module

public import NumLean.Tensor.RadixSort

/-!
# Radix sort of packed keys: lemmas

* `Tensor.Lemmas.radixSort?_spec`: `radixSort?` is a stable sort of the keys `keys.getNat!`: the permutation reads
  them in non-decreasing order and keeps the order of equal keys.

The store-level law, `Tensor.Internal.radixSortAt?_spec`, is in `Tensor/Internal/RadixSortSpec.lean`.
-/

@[expose] public section

namespace NumLean
namespace Tensor.Lemmas

/-- `radixSort?` is a stable sort of the keys `keys.getNat!`. -/
theorem radixSort?_spec (bound : Nat) (keys : Buffer UInt64) (hb : ∀ i : Fin keys.size, keys.getNat! i < bound)
    {perm : LookupMap keys.size keys.size} (h : radixSort? bound keys = some perm) :
    StableSortOf (fun i => keys.getNat! i) perm.get :=
  Internal.radixSortAt?_spec (ι := UInt64) keys rfl bound (fun i => keys.getNat! i)
    (fun k hk => by
      rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ hk, ← Buffer.Lemmas.uget_eq_get]
      rfl)
    hb h

end Tensor.Lemmas
end NumLean
