/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.CountOffsets

/-!
# The counting-sort kernel on index stores

`bucketKernel μ sk hk nBuckets` is the stable counting sort of the `n` keys of an index store `sk`, all below
`nBuckets`: the permutation (sorted position ↦ source position), its inverse (source position ↦ sorted
position) and the offsets of the buckets. It is written once over the entry type `ι` of the keys and the
entry type `μ` of the outputs (`[IndexInteger ι] [IndexInteger μ]`), as the kernels of `CountOffsets.lean`
are. What it computes is `bucketKernel_eq` (`KernelsSpec.lean`), with the sorted position `bucketRank` of
`Formula.lean`.

* The counting is that of `countOffsets`: `countOffsetsStore` (`countLoop`, then `prefixLoop`) gives the
  offsets in a store of `μ` that starts with `0`.
* The cursors of the fill are one `IndexInteger.map` of the offsets store into a `Buffer UInt64`: cursor
  `b` starts at the offset of the bucket `b`.
* `bucketFillLoop`: for the source positions `k = 0, 1, …, n - 1` in this order, the cursor `c` of the key of
  `k` is read and advanced; the inverse gets `c` at `k` (pushed, `pushAt`) and the permutation gets `k` at
  `c` (written in place, `uset`, in a store of `n` zeros). Equal keys keep their source order, so the sort
  is stable.

Every read and write is guarded by a `USize` comparison, so no `lcProof` is used and the kernel never panics.
Where all keys are below `nBuckets` the guards hold, and a cursor stays at most `n < USize.size`, so its
`UInt64` additions do not wrap. `bucketKernel` returns `none` where a size does not fit a `USize`
(`CountFit nBuckets n`) or an output does not have the expected size.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {ι μ : Type} [IndexInteger ι] [IndexInteger μ]

/-- The stable fill of a counting sort, for the source positions `k ≤ k' < n` of the keys `sk`: the cursor
`c := cursors[x]` of the key `x := sk[k]` is advanced to `c + 1`, the permutation `perm` gets `k` at `c`
(`uset`), and the inverse `inv`, which holds the entries before `k` (`hinv`), gets `c` pushed at `k`. Only
the keys with `x < mu` (`mu ≤ cursors.size`) and the cursors with `c < n` (`n = size perm`) are written; a
position whose test fails pushes `0` onto the inverse. Returns the permutation and the inverse. -/
@[specialize] def bucketFillLoop (sk : Store ι) (n : USize) (hn : n.toNat ≤ size sk) (mu : USize)
    (cursors : Buffer UInt64) (hc : mu.toNat ≤ cursors.size) (perm : Store μ) (hp : size perm = n.toNat)
    (inv : Store μ) (k : USize) (hinv : size inv = k.toNat) : Store μ × Store μ :=
  if hk : k < n then
    have hk' : k.toNat < size sk := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hn
    have hk1 : (k + 1).toNat = size inv + 1 := by rw [USize.toNat_add_one_of_lt hk, hinv]
    let x := toUSize (uget sk k hk')
    if hx : x < mu then
      have hu : x.toNat < cursors.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hx) hc
      let c := cursors.uget x hu
      let cu := c.toUSize
      if hcu : cu < n then
        have hcp : cu.toNat < size perm := by rw [hp]; exact USize.lt_iff_toNat_lt.mp hcu
        bucketFillLoop sk n hn mu (cursors.uset x (c + 1) hu) (by rw [Buffer.Lemmas.size_uset]; exact hc)
          (uset perm cu hcp (ofNatUSize k.toNat k)) (by rw [size_uset]; exact hp)
          (pushAt inv k hinv.symm (ofNatUSize c.toNat cu)) (k + 1) (by rw [size_pushAt, hk1])
      else
        bucketFillLoop sk n hn mu cursors hc perm hp (pushAt inv k hinv.symm (ofNatUSize 0 0)) (k + 1)
          (by rw [size_pushAt, hk1])
    else
      bucketFillLoop sk n hn mu cursors hc perm hp (pushAt inv k hinv.symm (ofNatUSize 0 0)) (k + 1)
        (by rw [size_pushAt, hk1])
  else
    (perm, inv)
termination_by n.toNat - k.toNat
decreasing_by
  all_goals
    have := USize.toNat_add_one_of_lt hk
    have := USize.lt_iff_toNat_lt.mp hk
    omega

/-- The stable counting sort of the keys `sk` (`hk`), all below `nBuckets`, with outputs of entry type `μ`:
the permutation (sorted position ↦ source position), its inverse and the offsets of the buckets, wrapped.
The offsets are `countOffsetsStore`; the cursors are a `Buffer UInt64` copy of them (`IndexInteger.map`),
and `bucketFillLoop` fills the permutation, in a store of `n` zeros, and the inverse. `none` when a size
does not fit a `USize` or an output does not have the expected size. -/
@[specialize] def bucketKernel (μ : Type) [IndexInteger μ] {n : Nat} (sk : Store ι) (hk : size sk = n)
    (nBuckets : Nat) :
    Option (IndexArray.Storage n × IndexArray.Storage n × IndexArray.Storage (nBuckets + 1)) :=
  if hfit : CountFit nBuckets n then
    let offs := countOffsetsStore μ sk hk nBuckets hfit
    if hoffs : size offs = nBuckets + 1 then
      let cursors : Buffer UInt64 := IndexInteger.map (κ := UInt64) offs fun x => IndexInteger.cast x
      have hc : nBuckets.toUSize.toNat ≤ cursors.size := by
        show _ ≤ size (map (κ := UInt64) offs _)
        rw [size_map, hoffs, USize.toNat_toUSize_of_lt _ hfit.1]; exact Nat.le_succ _
      have hn : n.toUSize.toNat ≤ size sk := by rw [USize.toNat_toUSize_of_lt _ hfit.2, hk]
      let perm0 := ofUFn (ι := μ) n fun _ _ => ofNatUSize 0 0
      let r := bucketFillLoop sk n.toUSize hn nBuckets.toUSize cursors hc perm0
        (by rw [size_ofUFn, USize.toNat_toUSize_of_lt _ hfit.2])
        (emptyWithCapacity (ι := μ) n) 0 (by rw [size_emptyWithCapacity]; rfl)
      if hr : size r.1 = n ∧ size r.2 = n then
        some (wrap r.1 hr.1, wrap r.2 hr.2, wrap offs hoffs)
      else
        none
    else
      none
  else
    none

end Tensor.Internal

end NumLean
