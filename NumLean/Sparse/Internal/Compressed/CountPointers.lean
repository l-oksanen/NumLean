module

public import NumLean.Sparse.Internal.Compressed.CountPointersSpec

/-!
# `CompressedPattern.Internal.countPointers`: the dispatch of the counting kernel

`countPointers nSeg keys h` is the array whose entry `s` is the number of positions `k` with `keys[k] < s`.
Its meaning is the cold formula `countPointersFormula` (`IndexArray.ofFn` of the counts), and its code is the
template of `Dispatch.lean`, in the form of `map` (one `withStorage` per output type):

* the output type is chosen from `n + 1` outside the loops: `UInt32` entries if `n + 1 ≤ 2 ^ 31`, `UInt64`
  if `n + 1 ≤ 2 ^ 63`, `Nat` otherwise, as `IndexArray.ofFn` chooses;
* each `withStorage` on the keys applies one call, `countPointersArray` at the output type;
* `countPointersArray` runs the kernel and falls back to the formula where it gives `none` (a size that does
  not fit a `USize`):
  `match countPointersKernel … with | some r => Quot.mk _ r | none => countPointersFormula …`. On keys below
  `nSeg` its `some` result is the formula (`countPointersKernel_eq`), so `countPointersArray_eq`, and by
  `withStorage_eq` `countPointers_eq`.

The kernel is generic over the output entry type `μ`: the instance is a constant at every call, and the
specialiser gives each output type and each storage of the keys its own copy of the loops.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

variable {n : Nat}

/-- The meaning of `countPointers`: entry `s` is the number of positions `k` with `keys[k] < s`, the
storage chosen from `n + 1` as in `IndexArray.ofFn`. The cold branch of the size rule and the fallback of
the kernel. -/
@[noinline] def countPointersFormula (nSeg : Nat) (keys : IndexArray n) : IndexArray (nSeg + 1) :=
  IndexArray.ofFn (n + 1) (fun s => (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card)
    (fun _ => Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))

variable {ι : Type} [IndexInteger ι]

/-- The counting kernel at the output entry type `μ` on the store `sk` of the keys, as an array; the formula
where the kernel gives `none`. -/
@[specialize] def countPointersArray (μ : Type) [IndexInteger μ] (nSeg : Nat) (keys : IndexArray n)
    (sk : Store ι) (hk : size sk = n) : IndexArray (nSeg + 1) :=
  match countPointersKernel μ sk hk nSeg with
  | some r => Quot.mk _ r
  | none => countPointersFormula nSeg keys

/-- On the store of keys below `nSeg`, `countPointersArray` is the formula, if `μ` holds the values up to
`n` (`hμ`). -/
theorem countPointersArray_eq (μ : Type) [IndexInteger μ] (nSeg : Nat) (keys : IndexArray n)
    (h : keys.Bounded nSeg) (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sk : Store ι) (hk : size sk = n) (hlk : Quot.mk _ (wrap sk hk) = keys) :
    countPointersArray μ nSeg keys sk hk = countPointersFormula nSeg keys := by
  unfold countPointersArray
  split
  · rename_i r hr
    exact countPointersKernel_eq μ keys sk hk hlk nSeg h hμ hr
  · rfl

/-- The pointers of the segments by the keys `keys`: the output type chosen from `n + 1`, then the size rule
and one match on the storage of the keys, whose branch runs `countPointersArray`. The function passed to
`withStorage` is one call. `CompressedPattern.countPointers` is this definition. -/
@[inline] def countPointers (nSeg : Nat) (keys : IndexArray n) (h : keys.Bounded nSeg) :
    IndexArray (nSeg + 1) :=
  if h1 : n + 1 ≤ 2 ^ 31 then
    withStorage keys (fun _ => countPointersFormula nSeg keys)
      (fun sk hk _ _ => countPointersArray UInt32 nSeg keys sk hk)
      (fun sk hk _ hlk => countPointersArray_eq UInt32 nSeg keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk)
  else if n + 1 ≤ 2 ^ 63 then
    withStorage keys (fun _ => countPointersFormula nSeg keys)
      (fun sk hk _ _ => countPointersArray UInt64 nSeg keys sk hk)
      (fun sk hk hn hlk => countPointersArray_eq UInt64 nSeg keys h
        (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk)
  else
    withStorage keys (fun _ => countPointersFormula nSeg keys)
      (fun sk hk _ _ => countPointersArray Nat nSeg keys sk hk)
      (fun sk hk _ hlk => countPointersArray_eq Nat nSeg keys h
        (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk)

/-- `countPointers` is its formula. -/
theorem countPointers_eq (nSeg : Nat) (keys : IndexArray n) (h : keys.Bounded nSeg) :
    countPointers nSeg keys h = countPointersFormula nSeg keys := by
  unfold countPointers
  split_ifs with h1 h2
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      countPointersArray_eq UInt32 nSeg keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk hn hlk =>
      countPointersArray_eq UInt64 nSeg keys h (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      countPointersArray_eq Nat nSeg keys h (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk

/-- Entry `s` of `countPointers` is the number of positions with a key below `s`. -/
theorem getElem_countPointers (nSeg : Nat) (keys : IndexArray n) (h : keys.Bounded nSeg)
    (s : Fin (nSeg + 1)) :
    (countPointers nSeg keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card := by
  rw [countPointers_eq]
  exact IndexArray.getElem_ofFn _ _ _ s

end CompressedPattern.Internal

end NumLean
