module

public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.RadixSort
public import NumLean.Tensor.Internal.LookupMap.Read

/-!
# `CooTensor.toDense`: the scatter-add kernel

The kernel of `CooTensor.toDense` (`NumLean/Sparse/CooTensor.lean`), on the store of the indices and the
values, so that it does not mention `CooTensor`. It starts from `Tensor.replicate 0` and, for the
entries `k = 0, 1, …` in this order, reads the entry `values[k]` and the entry `out[indices[k]]` as
whole `X`s (`HasFlatRepr.uget` at the `USize` offsets `k * nX` and `indices[k] * nX`), and writes
`out[indices[k]] + values[k]` back (`HasFlatRepr.uset`), with `X`'s `+` and the accumulator on the left. The loop
is `ArrayType.Internal.blocksLoop` of width `nX`, whose block operation is `addElem`; it is not `scatterAddBlocks`
at `a = 1`, which adds with `K`'s `*` and `+` and the accumulator on the right (see `addElem`).
A repeated position therefore accumulates exactly as the fold `condFold` does, and the result is the
one of the fold for every `X`, floats included. It is the sequential law of a scatter-add that allows
collisions, applied in the order of the table.

The target index type is any `IndexType I' nI'`, so that `compress` can use the kernel with
`I' = Fin nnz'`. The size test is made once, before the loop (`SparseVector.Internal.ScatterFit`): the
kernel returns `none` (the caller runs the formula) if a size does not fit a `USize`. The entries
being positions below `nI` (`hb`) is a hypothesis of the kernel.

The kernel of `CooTensor.compress` (`compressKernel` in `KernelsSpec.lean`, dispatched by `Internal.compress`) runs three
stages: the stable sort permutation of the positions (`Tensor.Internal.radixSortAt?`, `Tensor/RadixSort.lean`), one pass along
it, on the store of its table at the entry type of that store (one match on the storage before the pass), that pushes each distinct position once into a store of the entry type chosen from `nI` and writes
the run number `slot[k]` of every entry (`runNumbers`), and the scatter-add above through `slot` into
`replicate 0` of one entry per run. The value of a run is then the sum of its entries in stored order
from `0`, with the accumulator on the left: the fold `(toDense x)[p]`, bit for bit.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]
  {X : Type*} {nX nI nnz : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Add X]

/-- **The element operation of the scatter-add.** `out` with the block of `nX` scalars at `dst`, read as one
`X` `o`, replaced by `o + e`, where `e` is the `X` at `src` of `vals`: both read with `HasFlatRepr.uget` and the
sum written with `HasFlatRepr.uset`, at the `USize` offsets that `ArrayType.Internal.blocksLoop` forms, with
`X`'s own `+` and the accumulator on the left. It is a block operation of `blocksLoop` (`w = nX`, `hw`), but not
`ArrayType.Internal.addBlock` at `a = 1`: that adds the components with `K`'s `*` and `+`, `1 * v + o`, with the
accumulator on the right, which is not `X`'s `+` (no law of `X` says they agree, and at `Float64` the bits
differ for `-0.0`). -/
@[inline] def addElem (vals : Ks) (src dst w : USize) (hw : w.toNat = nX) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (_hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (_hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  have h1 : src.toNat + nX ≤ ArrayType.size vals := hw ▸ hsrc
  have h2 : dst.toNat + nX ≤ ArrayType.size out := by rw [hout]; exact hw ▸ hdst
  let e : X := HasFlatRepr.uget vals src h1
  let o : X := HasFlatRepr.uget out dst h2
  ⟨HasFlatRepr.uset out dst (o + e) h2, by rw [HasFlatRepr.uset_eq, HasFlatRepr.size_set]; exact hout⟩

variable {I : Type*} [IndexType I nI]

/-- The dense tensor with the stored values `vals` added at the positions `s`, in order, into
`replicate 0`; `none` when a size does not fit a `USize` (the caller then runs the formula). `hb`:
every entry of `s` is a position below `nI`. -/
@[specialize] def scatterAddKernel [Zero X] (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) : Option (Tensor X I) :=
  if h : ScatterFit nX nI nnz then
    let out := Tensor.replicate (X := X) (I := I) (0 : X)
    let r := ArrayType.Internal.blocksLoop s vals.data nX nnz (nI * nX) hs vals.size_data
      (fun k hk => by have := hb k hk; exact Nat.mul_add_le_mul_of_lt _ this) h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (addElem (X := X)) 0 out.data out.size_data
    some ⟨r.1, r.2⟩
  else none

end CooTensor.Internal

/-! ### `compress`: sort, run numbering, scatter-add -/

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal Tensor.LookupMap.Internal

universe u' v'

section Compress

variable {Ks : Type u'} {K : Type v'} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {π : Type}
  [IndexInteger π] {n : Nat}

/-- The run numbering from the sorted position `p` on: the entry `key` at the source position
`t[p]` is pushed (cast to `κ`) as a new run if it differs from the entry `prev` of the previous
sorted position, and `slot[t[p]]` is written with the number of its run. `t` is the store of the table of the
sort permutation (sorted position ↦ source position, every entry below `n`: `htb`), read with `sourceAt`. `runs`
is the number of runs so far, the number of entries of `idx` (`hidx`), so the push is `pushAt` at `runs`; it is
at most `p` (`hrp`), so `runs + 1` does not wrap. -/
@[specialize] def runLoop {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) (t : Store π)
    (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) (nu : USize)
    (hnu : nu.toNat = n) (p : USize)
    (prev : ι) (runs : USize) (idx : Store κ) (hidx : size idx = runs.toNat) (hrp : runs.toNat ≤ p.toNat)
    (slot : Buffer UInt64) (hslot : slot.size = n) :
    Store κ × { b : Buffer UInt64 // b.size = n } :=
  if hpu : p < nu then
    have hp : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hpu
    let src := sourceAt t ht htb hn p hp
    have hsrc : src.1.toNat < size s := hs ▸ src.2
    have hss : src.1.toNat < slot.size := hslot ▸ src.2
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_add_one_of_lt hpu
    let key := uget s src.1 hsrc
    if key = prev then
      runLoop s hs t ht htb hn nu hnu (p + 1) prev runs idx hidx (by omega)
        (slot.uset src.1 (runs - 1).toUInt64 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
    else
      have hr1 : (runs + 1).toNat = runs.toNat + 1 := USize.toNat_add_one_of_lt (upper := nu) (USize.lt_iff_toNat_lt.mpr (by omega))
      runLoop s hs t ht htb hn nu hnu (p + 1) key (runs + 1) (pushAt idx runs hidx.symm (cast key))
        (by rw [size_pushAt, hidx, hr1]) (by omega)
        (slot.uset src.1 runs.toUInt64 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
  else (idx, ⟨slot, hslot⟩)
termination_by n - p.toNat
decreasing_by
  all_goals
    have := USize.lt_iff_toNat_lt.mp hpu
    omega

/-- The runs of equal entries of `s` along the sorted order whose table has the store `t` (entries below `n`:
`htb`): the distinct entries in increasing order, each once, in a store of `κ` (exact when the entries fit `κ`
and a `USize`), and for every source position `k` the number `slot[k]` of the run of its entry. One pass along
the sorted order. -/
@[specialize] def runNumbers (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n) (t : Store π)
    (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) :
    Store κ × { b : Buffer UInt64 // b.size = n } :=
  let slot := Buffer.replicate n (0 : UInt64)
  have hslot : slot.size = n := Buffer.Lemmas.size_replicate n 0
  if h0 : (0 : USize).toNat < n then
    let src := sourceAt t ht htb hn 0 h0
    have hsrc : src.1.toNat < size s := by rw [hs]; exact src.2
    have hss : src.1.toNat < slot.size := by rw [hslot]; exact src.2
    let key := uget s src.1 hsrc
    runLoop s hs t ht htb hn n.toUSize (USize.toNat_toUSize_of_lt n hn) 1 key 1 (push (emptyWithCapacity n) (cast key))
      (by rw [size_push, size_emptyWithCapacity]; simp) (Nat.le_refl _)
      (slot.uset src.1 0 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
  else (emptyWithCapacity 0, ⟨slot, hslot⟩)

end Compress

end CooTensor.Internal

end NumLean
