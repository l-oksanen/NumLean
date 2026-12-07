/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Internal.RadixSortSpec
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# `Tensor.Internal.radixSort`: the dispatch of the radix sort

`radixSort bound keys h` is the stable sort permutation of the keys `keys` (all below `bound`, `h`) as a
`LookupMap n n`. Its meaning is the cold formula `radixSortFormula`, the table of Mathlib's `Tuple.sort` of the
keys, and its code is the template of `Storage/Internal/IndexArray/WithStorage.lean`:

* one `withStorage` on the keys, whose function is one call, `radixSortArray`;
* `radixSortArray` runs the kernel `radixSortAt?` (`Internal/RadixSort.lean`) on the store of the keys and falls
  back to the formula where it gives `none` (a size that does not fit): `match radixSortAt? s hs bound with
  | some perm => perm | none => radixSortFormula keys`. On keys below `bound` its `some` result is a stable sort
  permutation (`radixSortAt?_spec`), hence `Tuple.sort` (`StableSortOf.eq_sort`): `radixSortArray_eq`, and by
  `withStorage_eq` `radixSort_eq`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {n : Nat}

/-- The meaning of `radixSort`: the lookup map of Mathlib's `Tuple.sort` of the keys. The cold branch of the size
rule and the fallback of the kernel. -/
@[noinline] def radixSortFormula (keys : IndexArray n) : LookupMap n n :=
  LookupMap.ofFn (Tuple.sort fun i => keys[i])

variable {ι : Type} [IndexInteger ι]

/-- The radix sort kernel on the store `s` of the keys, as a lookup map; the formula where the kernel gives `none`. -/
@[specialize] def radixSortArray (bound : Nat) (keys : IndexArray n) (s : Store ι) (hs : size s = n) :
    LookupMap n n :=
  match radixSortAt? s hs bound with
  | some perm => perm
  | none => radixSortFormula keys

/-- On the store of keys below `bound`, `radixSortArray` is the formula. -/
theorem radixSortArray_eq (bound : Nat) (keys : IndexArray n) (h : keys.Bounded bound) (s : Store ι)
    (hs : size s = n) (hlk : Quot.mk _ (wrap s hs) = keys) :
    radixSortArray bound keys s hs = radixSortFormula keys := by
  unfold radixSortArray
  split
  · rename_i perm hperm
    refine Tensor.Lemmas.LookupMap.ext fun p => ?_
    have hσ := radixSortAt?_spec s hs bound (fun i => keys[i])
      (fun k hk => (toNat_uget_eq_entry hlk k hk).symm) h hperm
    unfold radixSortFormula
    rw [Tensor.Lemmas.LookupMap.get_ofFn]
    exact Tensor.Lemmas.StableSortOf.eq_sort hσ p
  · rfl

/-- The stable sort permutation of the keys `keys`, all below `bound`: one match on the storage of the keys, whose
branch runs `radixSortArray`. The function passed to `withStorage` is one call. `Tensor.radixSort?` is this
definition on keys that pass the test `IndexArray.Bounded`. -/
@[inline] def radixSort (bound : Nat) (keys : IndexArray n) (h : keys.Bounded bound) : LookupMap n n :=
  withStorage keys (fun _ => radixSortFormula keys)
    (fun s hs _ _ => radixSortArray bound keys s hs)
    (fun s hs _ hlk => radixSortArray_eq bound keys h s hs hlk)

/-- `radixSort` is its formula. -/
theorem radixSort_eq (bound : Nat) (keys : IndexArray n) (h : keys.Bounded bound) :
    radixSort bound keys h = radixSortFormula keys :=
  withStorage_eq _ _ _ fun s hs _ hlk => radixSortArray_eq bound keys h s hs hlk

end Tensor.Internal

end NumLean
