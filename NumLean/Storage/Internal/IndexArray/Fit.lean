/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.HasFlatRepr
public import NumLean.Interface.Host.Buffer

/-!
# `IndexArray.Internal.fits`: the size test of an index array

`fits x` is `fitsWord` (`Storage/HasFlatRepr.lean`) of the store of `x`, a `Buffer` or an `Array`, both of which
have `ArrayType`: logically `decide (n < USize.size / 2)` for `x : IndexArray n`, at run time the constant
`true`, so a branch on it costs nothing. It is the test of the element reads `A[i, j]` and `v[i]` for the
sizes of their index arrays (`Tensor/Internal/Compressed/Get.lean`, `Sparse/Internal/SparseVector/Get.lean`);
it adds no assumption to `fitsWord`, which it calls on a store that exists in memory.
-/

@[expose] public section

namespace NumLean

namespace IndexArray

namespace Storage

variable {n : Nat}

/-- `fitsWord` of the store of a representation. -/
@[inline] def fits (a : Storage n) : Bool :=
  match a with
  | .u32 data _ => fitsWord data
  | .u64 data _ => fitsWord data
  | .nat data _ => fitsWord data

/-- On a storage of `n` entries, `Storage.fits` is `decide (n < USize.size / 2)`. -/
theorem fits_eq (a : Storage n) : a.fits = decide (n < USize.size / 2) := by
  cases a with
  | u32 data h => simp only [fits, fitsWord, ArrayType.size]; rw [← h]
  | u64 data h => simp only [fits, fitsWord, ArrayType.size]; rw [← h]
  | nat data h => simp only [fits, fitsWord, ArrayType.size]; rw [← h]

end Storage

namespace Internal

variable {n : Nat}

/-- Whether the entries of an array are addressed by a machine word with a bit to spare (`fitsWord` of its
store). -/
@[inline] def fits (x : Quot (Storage.Equiv (n := n))) : Bool :=
  Quot.lift (fun a : Storage n => a.fits) (fun a b _ => by rw [Storage.fits_eq, Storage.fits_eq]) x

/-- An array that `fits` has fewer than `USize.size / 2` entries. -/
theorem lt_usize_size_half_of_fits {x : Quot (Storage.Equiv (n := n))} (h : fits x = true) :
    n < USize.size / 2 := by
  induction x using Quot.ind with | _ a => ?_
  have h' : a.fits = true := h
  rw [Storage.fits_eq] at h'
  exact of_decide_eq_true h'

end Internal

end IndexArray

end NumLean
