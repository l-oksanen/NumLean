/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.CountOffsetsSpec

/-!
# `Tensor.Internal.countOffsets`: the dispatch of the counting kernel

`countOffsets nBuckets keys h` is the array whose entry `s` is the number of positions `k` with `keys[k] < s`.
Its meaning is the cold formula `countOffsetsFormula` (`IndexArray.ofFn` of the counts), and its code is the
template of `Storage/Internal/IndexArray/WithStorage.lean`, in the form of `map` (one `withStorage` per output type):

* the output type is chosen from `n + 1` outside the loops: `UInt32` entries if `n + 1 ≤ 2 ^ 31`, `UInt64`
  if `n + 1 ≤ 2 ^ 63`, `Nat` otherwise, as `IndexArray.ofFn` chooses;
* each `withStorage` on the keys applies one call, `countOffsetsArray` at the output type;
* `countOffsetsArray` runs the kernel and falls back to the formula where it gives `none` (a size that does
  not fit a `USize`):
  `match countOffsetsKernel … with | some r => Quot.mk _ r | none => countOffsetsFormula …`. On keys below
  `nBuckets` its `some` result is the formula (`countOffsetsKernel_eq`), so `countOffsetsArray_eq`, and by
  `withStorage_eq` `countOffsets_eq`.

The kernel is generic over the output entry type `μ`: the instance is a constant at every call, and the
specialiser gives each output type and each storage of the keys its own copy of the loops.

The laws of `Tensor.countOffsets` (`Tensor/Indirect.lean`) are proved here, for the dispatch: `getElem_countOffsets`
(entry `s` is the number of keys below `s`), `offsetsValid_countOffsets`, `getElem_countOffsets_last`,
`lt_countOffsets_iff` and `countOffsets_le_and_lt_iff` (for non-decreasing keys, the segment `s` is exactly the
positions with the key `s`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal


open IndexInteger IndexArray.Internal

variable {n : Nat}

variable {ι : Type} [IndexInteger ι]

/-- On the store of keys below `nBuckets`, `countOffsetsArray` is the formula, if `μ` holds the values up to
`n` (`hμ`). -/
theorem countOffsetsArray_eq (μ : Type) [IndexInteger μ] (nBuckets : Nat) (keys : IndexArray n)
    (h : keys.Bounded nBuckets) (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sk : Store ι) (hk : size sk = n) (hlk : Quot.mk _ (wrap sk hk) = keys) :
    countOffsetsArray μ nBuckets keys sk hk = countOffsetsFormula nBuckets keys := by
  unfold countOffsetsArray
  split
  · rename_i r hr
    exact countOffsetsKernel_eq μ keys sk hk hlk nBuckets h hμ hr
  · rfl

/-- The pointers of the segments by the keys `keys`: the output type chosen from `n + 1`, then the size rule
and one match on the storage of the keys, whose branch runs `countOffsetsArray`. The function passed to
`withStorage` is one call. `Tensor.countOffsets` is this definition. -/
@[inline] def countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray (nBuckets + 1) :=
  if h1 : n + 1 ≤ 2 ^ 31 then
    withStorage keys (fun _ => countOffsetsFormula nBuckets keys)
      (fun sk hk _ _ => countOffsetsArray UInt32 nBuckets keys sk hk)
      (fun sk hk _ hlk => countOffsetsArray_eq UInt32 nBuckets keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk)
  else if n + 1 ≤ 2 ^ 63 then
    withStorage keys (fun _ => countOffsetsFormula nBuckets keys)
      (fun sk hk _ _ => countOffsetsArray UInt64 nBuckets keys sk hk)
      (fun sk hk hn hlk => countOffsetsArray_eq UInt64 nBuckets keys h
        (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk)
  else
    withStorage keys (fun _ => countOffsetsFormula nBuckets keys)
      (fun sk hk _ _ => countOffsetsArray Nat nBuckets keys sk hk)
      (fun sk hk _ hlk => countOffsetsArray_eq Nat nBuckets keys h
        (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk)

/-- `countOffsets` is its formula. -/
theorem countOffsets_eq (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    countOffsets nBuckets keys h = countOffsetsFormula nBuckets keys := by
  unfold countOffsets
  split_ifs with h1 h2
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      countOffsetsArray_eq UInt32 nBuckets keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk hn hlk =>
      countOffsetsArray_eq UInt64 nBuckets keys h (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      countOffsetsArray_eq Nat nBuckets keys h (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk

/-- Entry `s` of `countOffsets` is the number of positions with a key below `s`. -/
theorem getElem_countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)
    (s : Fin (nBuckets + 1)) :
    (countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card := by
  rw [countOffsets_eq]
  exact IndexArray.Lemmas.getElem_ofFn _ _ _ s


variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- The counts are valid pointers into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countOffsets : (countOffsets nBuckets keys h).OffsetsValid n where
  size_pos := Nat.succ_pos _
  getElem_zero := by
    rw [getElem_countOffsets]
    simp
  getElem_le_getElem_succ i hi := by
    change (countOffsets nBuckets keys h)[(⟨i, _⟩ : Fin (nBuckets + 1))] ≤
      (countOffsets nBuckets keys h)[(⟨i + 1, hi⟩ : Fin (nBuckets + 1))]
    rw [getElem_countOffsets, getElem_countOffsets]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  getElem_le s := by
    rw [getElem_countOffsets]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Every key is below `nBuckets`, so the last count is `n`. -/
theorem getElem_countOffsets_last : (countOffsets nBuckets keys h)[nBuckets] = n := by
  change (countOffsets nBuckets keys h)[Fin.last nBuckets] = n
  rw [getElem_countOffsets, Fin.val_last,
    Finset.filter_true_of_mem fun k _ => h k, Finset.card_univ, Fintype.card_fin]

variable {nBuckets keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countOffsets[s]`. -/
theorem lt_countOffsets_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nBuckets + 1))
    (k : Fin n) : k.1 < (countOffsets nBuckets keys h)[s] ↔ keys[k] < s.1 := by
  rw [getElem_countOffsets]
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
theorem countOffsets_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nBuckets)
    (k : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[k] = s.1 := by
  rw [← Nat.not_lt, lt_countOffsets_iff h hm, lt_countOffsets_iff h hm]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

end Tensor.Internal

end NumLean
