/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Internal.Bucket.KernelsSpec
public import NumLean.Tensor.Internal.CountOffsetsDispatch
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# `Tensor.Internal.bucketTables`: the dispatch of the counting sort

`bucketTables nBuckets keys h` is the triple of tables of the stable counting sort of the keys `keys`: the
permutation (sorted position ↦ source position), its inverse (source position ↦ sorted position) and the offsets
of the buckets. Its meaning is the cold formula `bucketTablesFormula`, the tables of Mathlib's `Tuple.sort` of the
keys and the offsets of `countOffsetsFormula`, and its code is the template of
`Storage/Internal/IndexArray/WithStorage.lean`, in the form of `countOffsets` (`CountOffsetsDispatch.lean`):

* the output type is chosen from `n + 1` outside the loops: `UInt32` entries if `n + 1 ≤ 2 ^ 31`, `UInt64`
  if `n + 1 ≤ 2 ^ 63`, `Nat` otherwise;
* each `withStorage` on the keys applies one call, `bucketTablesArray` at the output type;
* `bucketTablesArray` runs the kernel and falls back to the formula where it gives `none` (a size that does
  not fit a `USize`). On keys below `nBuckets` its `some` result is the formula (`bucketKernel_eq`), so
  `bucketTablesArray_eq`, and by `withStorage_eq` `bucketTables_eq`.

The entries of the tables: `getElem_bucketTables_fst` (entry `p` of the permutation is `Tuple.sort key p`),
`getElem_bucketTables_snd_fst` (entry `k` of the inverse is `(Tuple.sort key).symm k`) and
`getElem_bucketTables_snd_snd` (the offsets are the counts of `getElem_countOffsets`). The offsets as `Offsets`:
`bucketTablesOffsets`, with `offsetsValid_bucketTables` and `getElem_bucketTables_last`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {n : Nat}

/-- The meaning of `bucketTables`: the permutation of Mathlib's `Tuple.sort` of the keys, its inverse, and the
offsets of `countOffsetsFormula`. The storage of the permutation and of the inverse is chosen from `n` as in
`IndexArray.ofFn`. The cold branch of the size rule and the fallback of the kernel. -/
@[noinline] def bucketTablesFormula (nBuckets : Nat) (keys : IndexArray n) :
    IndexArray n × IndexArray n × IndexArray (nBuckets + 1) :=
  let key : Fin n → Nat := fun i => keys[i]
  (IndexArray.ofFn n (fun p => (Tuple.sort key p).1) (fun p => (Tuple.sort key p).2),
    IndexArray.ofFn n (fun k => ((Tuple.sort key).symm k).1) (fun k => ((Tuple.sort key).symm k).2),
    countOffsetsFormula nBuckets keys)

variable {ι : Type} [IndexInteger ι]

/-- The counting-sort kernel at the output entry type `μ` on the store `sk` of the keys, as arrays; the
formula where the kernel gives `none`. -/
@[specialize] def bucketTablesArray (μ : Type) [IndexInteger μ] (nBuckets : Nat) (keys : IndexArray n)
    (sk : Store ι) (hk : size sk = n) :
    IndexArray n × IndexArray n × IndexArray (nBuckets + 1) :=
  match bucketKernel μ sk hk nBuckets with
  | some r => (Quot.mk _ r.1, Quot.mk _ r.2.1, Quot.mk _ r.2.2)
  | none => bucketTablesFormula nBuckets keys

/-- On the store of keys below `nBuckets`, `bucketTablesArray` is the formula, if `μ` holds the values up to
`n` (`hμ`). -/
theorem bucketTablesArray_eq (μ : Type) [IndexInteger μ] (nBuckets : Nat) (keys : IndexArray n)
    (h : keys.Bounded nBuckets) (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sk : Store ι) (hk : size sk = n) (hlk : Quot.mk _ (wrap sk hk) = keys) :
    bucketTablesArray μ nBuckets keys sk hk = bucketTablesFormula nBuckets keys := by
  unfold bucketTablesArray
  split
  · rename_i r hr
    obtain ⟨hoffs, hinv, hperm⟩ := bucketKernel_eq μ keys sk hk hlk nBuckets h hμ hr
    unfold bucketTablesFormula countOffsetsFormula
    refine Prod.ext (Quot.sound fun p => ?_) (Prod.ext (Quot.sound fun k => ?_) (Quot.sound fun s => ?_))
    · rw [IndexArray.Storage.get_ofFn]
      have := hperm (Tuple.sort (fun i => keys[i]) p)
      have e : (⟨bucketRank (fun i => keys[i]) (Tuple.sort (fun i => keys[i]) p),
          bucketRank_lt _ _⟩ : Fin n) = p :=
        Fin.ext ((bucketRank_eq_sort_symm _ _).trans (congrArg Fin.val (Equiv.symm_apply_apply _ _)))
      rwa [e] at this
    · rw [IndexArray.Storage.get_ofFn, ← bucketRank_eq_sort_symm]
      exact hinv k
    · rw [IndexArray.Storage.get_ofFn]
      exact hoffs s
  · rfl

/-- The tables of the stable counting sort of the keys `keys`: the output type chosen from `n + 1`, then the size
rule and one match on the storage of the keys, whose branch runs `bucketTablesArray`. The function passed to
`withStorage` is one call. -/
@[inline] def bucketTables (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray n × IndexArray n × IndexArray (nBuckets + 1) :=
  if h1 : n + 1 ≤ 2 ^ 31 then
    withStorage keys (fun _ => bucketTablesFormula nBuckets keys)
      (fun sk hk _ _ => bucketTablesArray UInt32 nBuckets keys sk hk)
      (fun sk hk _ hlk => bucketTablesArray_eq UInt32 nBuckets keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk)
  else if n + 1 ≤ 2 ^ 63 then
    withStorage keys (fun _ => bucketTablesFormula nBuckets keys)
      (fun sk hk _ _ => bucketTablesArray UInt64 nBuckets keys sk hk)
      (fun sk hk hn hlk => bucketTablesArray_eq UInt64 nBuckets keys h
        (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk)
  else
    withStorage keys (fun _ => bucketTablesFormula nBuckets keys)
      (fun sk hk _ _ => bucketTablesArray Nat nBuckets keys sk hk)
      (fun sk hk _ hlk => bucketTablesArray_eq Nat nBuckets keys h
        (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk)

/-- `bucketTables` is its formula. -/
theorem bucketTables_eq (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    bucketTables nBuckets keys h = bucketTablesFormula nBuckets keys := by
  unfold bucketTables
  split_ifs with h1 h2
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      bucketTablesArray_eq UInt32 nBuckets keys h (toNat_ofNatUSize_uint32 h1) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk hn hlk =>
      bucketTablesArray_eq UInt64 nBuckets keys h (toNat_ofNatUSize_uint64_of_le hn) sk hk hlk
  · exact withStorage_eq _ _ _ fun sk hk _ hlk =>
      bucketTablesArray_eq Nat nBuckets keys h (fun v _ => toNat_ofNatUSize_nat v _) sk hk hlk

/-! ### The entries of the tables -/

section Entries

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- Entry `p` of the permutation (sorted position ↦ source position) is Mathlib's `Tuple.sort` of the keys. -/
theorem getElem_bucketTables_fst (p : Fin n) :
    (bucketTables nBuckets keys h).1[p] = (Tuple.sort fun i => keys[i]) p := by
  rw [bucketTables_eq]
  exact IndexArray.Lemmas.getElem_ofFn _ _ _ p

/-- Entry `k` of the inverse (source position ↦ sorted position) is the preimage under `Tuple.sort`. -/
theorem getElem_bucketTables_snd_fst (k : Fin n) :
    (bucketTables nBuckets keys h).2.1[k] = (Tuple.sort fun i => keys[i]).symm k := by
  rw [bucketTables_eq]
  exact IndexArray.Lemmas.getElem_ofFn _ _ _ k

/-- The offsets are those of `countOffsets`. -/
theorem snd_snd_bucketTables : (bucketTables nBuckets keys h).2.2 = countOffsets nBuckets keys h := by
  rw [bucketTables_eq, countOffsets_eq]
  unfold bucketTablesFormula
  rfl

/-- Entry `s` of the offsets is the number of positions with a key below `s`. -/
theorem getElem_bucketTables_snd_snd (s : Fin (nBuckets + 1)) :
    (bucketTables nBuckets keys h).2.2[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card := by
  rw [snd_snd_bucketTables]
  exact getElem_countOffsets nBuckets keys h s


/-- The offsets of the counting sort `bucketTables` are valid offsets of the `n` positions. -/
theorem offsetsValid_bucketTables : (bucketTables nBuckets keys h).2.2.OffsetsValid n := by
  rw [snd_snd_bucketTables]
  exact offsetsValid_countOffsets nBuckets keys h

/-- The last offset of the counting sort `bucketTables` is `n`. -/
theorem getElem_bucketTables_last : (bucketTables nBuckets keys h).2.2[nBuckets] = n := by
  rw [snd_snd_bucketTables]
  exact getElem_countOffsets_last nBuckets keys h

/-- The offsets of the counting sort `bucketTables`, as `Offsets`. -/
def bucketTablesOffsets : Offsets nBuckets n :=
  ⟨(bucketTables nBuckets keys h).2.2, offsetsValid_bucketTables nBuckets keys h,
    getElem_bucketTables_last nBuckets keys h⟩

end Entries

end Tensor.Internal

end NumLean
