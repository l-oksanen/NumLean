/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.RadixSort

/-!
# Radix sort of index arrays: lemmas

* `Tensor.Lemmas.radixSort?_eq_some`, `radixSort?_eq_none_iff`: `radixSort?` accepts the keys below `bound` and rejects them exactly
  when one is not below `bound`.
* `Tensor.Lemmas.radixSort?_spec`: the permutation reads the keys in non-decreasing order and keeps the order of equal
  keys (`StableSortOf`).
* `Tensor.Lemmas.get_radixSort?`: entry `p` of the permutation is `Tuple.sort` of the keys at `p`.

The store-level law, `Tensor.Internal.radixSortAt?_spec`, is in `Tensor/Internal/RadixSortSpec.lean`.
-/

@[expose] public section

namespace NumLean
namespace Tensor.Lemmas

variable {n : Nat} {bound : Nat} {keys : IndexArray n}

/-- `radixSort?` is `none` exactly when a key is not below `bound`. -/
theorem radixSort?_eq_none_iff : radixSort? bound keys = none ↔ ¬ keys.Bounded bound := by
  unfold radixSort?
  split <;> simp_all

/-- `radixSort?` accepts the keys below `bound`. -/
theorem radixSort?_eq_some (h : keys.Bounded bound) :
    radixSort? bound keys = some (Internal.radixSort bound keys h) := by
  simp [radixSort?, h]

/-- A result of `radixSort?` is Mathlib's `Tuple.sort` of the keys. -/
theorem get_radixSort? {perm : LookupMap n n} (h : radixSort? bound keys = some perm) (p : Fin n) :
    perm.get p = Tuple.sort (fun i => keys[i]) p := by
  unfold radixSort? at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    rw [Internal.radixSort_eq, Internal.radixSortFormula, LookupMap.get_ofFn]
  · cases h

/-- `radixSort?` is a stable sort of the keys: the permutation reads them in non-decreasing order and keeps the order
of equal keys. -/
theorem radixSort?_spec {perm : LookupMap n n} (h : radixSort? bound keys = some perm) :
    StableSortOf (fun i => keys[i]) perm.get := by
  have e : perm.get = (Tuple.sort fun i : Fin n => keys[i]) := funext (get_radixSort? h)
  rw [e]
  exact StableSortOf.sort _

end Tensor.Lemmas
end NumLean
