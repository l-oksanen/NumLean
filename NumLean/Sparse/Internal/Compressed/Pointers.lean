module

public import Mathlib.Order.Interval.Finset.Fin
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.Compressed.CountPointers

/-!
# Pointers by counting

`countPointers nSeg keys` are the pointers of the segments of the positions `k` by the segment
`keys[k] < nSeg`: entry `s` is the number of keys below `s` (`getElem_countPointers`). They are valid
pointers into `n` values (`offsetsValid_countPointers`), the last one is `n`
(`getElem_countPointers_last`), and for non-decreasing keys the segment `s` is exactly the positions with
the key `s` (`countPointers_le_and_lt_iff`). This is the counting step of a counting sort: NumLean's
`Tensor.bucketCounts` and `Tensor.bucketOffsets` compute it on `Buffer UInt64` keys, without a statement
of what they compute, so the meaning here counts on an `IndexArray` of any storage.

`countPointers` is one line, a call of `Internal.countPointers` (`Internal/Compressed/CountPointers.lean`):
the size rule and one match on the storage of the keys, running one counting kernel
(`Internal/Compressed/Kernels.lean`, spec in `CountPointersSpec.lean`), with the output storage chosen from
`n + 1` outside the loops. Its meaning is the theorem `getElem_countPointers`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {n : Nat}

/-- The pointers of the segments of the positions `k < n` by the segment `keys[k] < nSeg`: entry `s`
is the number of positions `k` with `keys[k] < s`. The keys need not be sorted; for non-decreasing
keys the segment `s` holds the positions with the key `s`. The bound `_h` is the one that the
counting kernel needs. The storage is chosen from `n + 1` as in `IndexArray.ofFn`. At run time one
pass counts the keys and one pass sums the counts, `O(n + nSeg)`. -/
def countPointers (nSeg : Nat) (keys : IndexArray n) (_h : keys.Bounded nSeg) :
    IndexArray (nSeg + 1) :=
  Internal.countPointers nSeg keys _h

variable (nSeg : Nat) (keys : IndexArray n) (h : keys.Bounded nSeg)

theorem getElem_countPointers (s : Fin (nSeg + 1)) :
    (countPointers nSeg keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card :=
  Internal.getElem_countPointers nSeg keys h s

attribute [irreducible] countPointers

/-- The counts are valid pointers into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countPointers : (countPointers nSeg keys h).OffsetsValid n where
  size_pos := Nat.succ_pos _
  getElem_zero := by
    rw [getElem_countPointers]
    simp
  getElem_le_getElem_succ i hi := by
    change (countPointers nSeg keys h)[(⟨i, _⟩ : Fin (nSeg + 1))] ≤
      (countPointers nSeg keys h)[(⟨i + 1, hi⟩ : Fin (nSeg + 1))]
    rw [getElem_countPointers, getElem_countPointers]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  getElem_le s := by
    rw [getElem_countPointers]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Every key is below `nSeg`, so the last count is `n`. -/
theorem getElem_countPointers_last : (countPointers nSeg keys h)[nSeg] = n := by
  change (countPointers nSeg keys h)[Fin.last nSeg] = n
  rw [getElem_countPointers, Fin.val_last,
    Finset.filter_true_of_mem fun k _ => h k, Finset.card_univ, Fintype.card_fin]

variable {nSeg keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countPointers[s]`. -/
theorem lt_countPointers_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nSeg + 1))
    (k : Fin n) : k.1 < (countPointers nSeg keys h)[s] ↔ keys[k] < s.1 := by
  rw [getElem_countPointers]
  constructor
  · intro hk
    refine Nat.lt_of_not_le fun hs => Nat.lt_irrefl k.1 (Nat.lt_of_lt_of_le hk ?_)
    refine ((Finset.card_le_card fun j hj => ?_).trans_eq (Fin.card_Iio k))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Iio.2 (Fin.not_le.1 fun hkj => Nat.not_lt.2 ((hs.trans (hm hkj))) hj)
  · intro hk
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self k.1) ((Fin.card_Iic k).symm.trans_le ?_)
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_of_le_of_lt (hm (Finset.mem_Iic.1 hj)) hk

/-- For non-decreasing keys the segment `s` is the positions with the key `s`. -/
theorem countPointers_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nSeg)
    (k : Fin n) :
    (countPointers nSeg keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countPointers nSeg keys h)[s.succ] ↔
      keys[k] = s.1 := by
  rw [← Nat.not_lt, lt_countPointers_iff h hm, lt_countPointers_iff h hm]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

end CompressedPattern

end NumLean
