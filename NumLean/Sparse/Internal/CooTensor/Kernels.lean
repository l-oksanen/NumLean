module

public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.CooTensor.Sort

/-!
# `CooTensor.toDense`: the scatter-add kernel

The kernel of `CooTensor.toDense` (`NumLean/Sparse/CooTensor.lean`), on the store of the indices and the
values, so that it does not mention `CooTensor`. It starts from `Tensor.replicate 0` and, for the
entries `k = 0, 1, …` in this order, reads the entry `values[k]` and the entry `out[indices[k]]` as
whole `X`s (`HasFlatRepr.get` at the offsets `k * nX` and `indices[k] * nX`), and writes
`out[indices[k]] + values[k]` back (`HasFlatRepr.set`), with `X`'s `+` and the accumulator on the left.
A repeated position therefore accumulates exactly as the fold `condFold` does, and the result is the
one of the fold for every `X`, floats included. It is the sequential law of a scatter-add that allows
collisions, applied in the order of the table.

The target index type is any `IndexType I' nI'`, so that `compress` can use the kernel with
`I' = Fin nnz'`. The size test is made once, before the loop (`SparseVector.Internal.Fits`): the
kernel returns `none` (the caller runs the formula) if a size does not fit a `USize`. The entries
being positions below `nI` (`hb`) is a hypothesis of the kernel.

The kernel of `CooTensor.compress` (`compressKernel` in `CompressKernel.lean`, dispatched by `Internal.compress`) runs three
stages: the stable sort permutation of the positions (`sortPermutation`, `Sort.lean`), one pass along
it that pushes each distinct position once into a store of the entry type chosen from `nI` and writes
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

/-- The entries `k` from `k` on: `out[indices[k]] := out[indices[k]] + vals[k]`, one entry read and
written as a whole `X`, in place when `out` is exclusive. -/
@[specialize] def scatterAddLoop (s : Store ι) (vals : Ks) (hs : size s = nnz)
    (hvals : ArrayType.size vals = nnz * nX)
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI)
    (hn : nnz < USize.size) (k : USize) (out : Ks) (hout : ArrayType.size out = nI * nX) :
    { o : Ks // ArrayType.size o = nI * nX } :=
  if hk' : k < nnz.toUSize then
    have hk : k.toNat < nnz := by
      have := USize.lt_iff_toNat_lt.mp hk'
      rwa [USize.toNat_toUSize_of_lt nnz hn] at this
    have hks : k.toNat < size s := hs ▸ hk
    have h1 : k.toNat * nX + nX ≤ ArrayType.size vals := by
      rw [hvals]; exact Nat.mul_add_le_mul_of_lt _ hk
    have h2 : toNat (uget s k hks) * nX + nX ≤ ArrayType.size out := by
      rw [hout]; exact Nat.mul_add_le_mul_of_lt _ (hb k hks)
    have hk1 : (k + 1).toNat = k.toNat + 1 := USize.toNat_succ_of_lt k (by omega)
    let e : X := HasFlatRepr.get vals (k.toNat * nX) h1
    let o : X := HasFlatRepr.get out (toNat (uget s k hks) * nX) h2
    scatterAddLoop s vals hs hvals hb hn (k + 1)
      (HasFlatRepr.set out (toNat (uget s k hks) * nX) (o + e) h2)
      (by rw [HasFlatRepr.size_set]; exact hout)
  else ⟨out, hout⟩
termination_by nnz - k.toNat
decreasing_by
  have := USize.toNat_succ_of_lt k (by omega)
  omega

variable {I : Type*} [IndexType I nI]

/-- The dense tensor with the stored values `vals` added at the positions `s`, in order, into
`replicate 0`; `none` when a size does not fit a `USize` (the caller then runs the formula). `hb`:
every entry of `s` is a position below `nI`. -/
@[specialize] def scatterAddKernel [Zero X] (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) : Option (Tensor X I) :=
  if h : Fits nX nI nnz then
    let out := Tensor.replicate (X := X) (I := I) (0 : X)
    let r := scatterAddLoop (X := X) s vals.data hs vals.size_data hb h.2.2.2.2 0 out.data out.size_data
    some ⟨r.1, r.2⟩
  else none

end CooTensor.Internal

/-! ### `compress`: sort, run numbering, scatter-add -/

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal Tensor

universe u' v'

section Compress

variable {Ks : Type u'} {K : Type v'} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {n : Nat}

/-- An entry of the table of a lookup map is below its target size. -/
theorem uget_table_lt (map : LookupMap n n) (p : USize) (hp : p.toNat < map.table.size) :
    (map.table.uget p hp).toNat < n := by
  have h := map.valid.getNat!_lt ⟨p.toNat, by rw [← map.table_size]; exact hp⟩
  rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ hp] at h
  rw [Buffer.uget_eq_get]
  exact h

/-- The source position of the sorted position `p`, `perm[p]`, as a `USize` below `n`. -/
@[inline] def sourceAt (perm : LookupMap n n) (hn : n < USize.size) (p : USize) (hp : p.toNat < n) :
    { src : USize // src.toNat < n } :=
  have hpt : p.toNat < perm.table.size := by rw [perm.table_size]; exact hp
  let w := perm.table.uget p hpt
  have hw : w.toNat < n := uget_table_lt perm p hpt
  ⟨w.toUSize, by
    have e : w.toUSize.toNat = w.toNat :=
      toNat_toUSize (ι := UInt64) w (show w.toNat < USize.size by omega)
    rw [e]
    exact hw⟩

/-- The run numbering from the sorted position `p` on: the entry `key` at the source position
`perm[p]` is pushed (cast to `κ`) as a new run if it differs from the entry `prev` of the previous
sorted position, and `slot[perm[p]]` is written with the number of its run. `runs` is the number of
runs so far. -/
@[specialize] def runLoop {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n)
    (perm : LookupMap n n) (hn : n < USize.size) (nu : USize) (hnu : nu.toNat = n) (p : USize)
    (prev : ι) (runs : USize) (idx : Store κ) (slot : Buffer UInt64) (hslot : slot.size = n) :
    Store κ × { b : Buffer UInt64 // b.size = n } :=
  if hpu : p < nu then
    have hp : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hpu
    let src := sourceAt perm hn p hp
    have hsrc : src.1.toNat < size s := hs ▸ src.2
    have hss : src.1.toNat < slot.size := hslot ▸ src.2
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_succ_of_lt p (by omega)
    let key := uget s src.1 hsrc
    if key = prev then
      runLoop s hs perm hn nu hnu (p + 1) prev runs idx (slot.uset src.1 (runs - 1).toUInt64 hss)
        (by rw [Buffer.size_uset, hslot])
    else
      runLoop s hs perm hn nu hnu (p + 1) key (runs + 1) (push idx (cast key))
        (slot.uset src.1 runs.toUInt64 hss) (by rw [Buffer.size_uset, hslot])
  else (idx, ⟨slot, hslot⟩)
termination_by n - p.toNat
decreasing_by
  all_goals
    have := USize.lt_iff_toNat_lt.mp hpu
    omega

/-- The runs of equal entries of `s` along the sorted order `perm`: the distinct entries in increasing
order, each once, in a store of `κ` (exact when the entries fit `κ` and a `USize`), and for every source
position `k` the number `slot[k]` of the run of its entry. One pass along the sorted order. -/
@[specialize] def runNumbers (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n)
    (perm : LookupMap n n) (hn : n < USize.size) : Store κ × { b : Buffer UInt64 // b.size = n } :=
  let slot := Buffer.replicate n (0 : UInt64)
  have hslot : slot.size = n := Buffer.size_replicate n 0
  if h0 : (0 : USize).toNat < n then
    let src := sourceAt perm hn 0 h0
    have hsrc : src.1.toNat < size s := by rw [hs]; exact src.2
    have hss : src.1.toNat < slot.size := by rw [hslot]; exact src.2
    let key := uget s src.1 hsrc
    runLoop s hs perm hn n.toUSize (USize.toNat_toUSize_of_lt n hn) 1 key 1 (push (emptyWithCapacity n) (cast key))
      (slot.uset src.1 0 hss) (by rw [Buffer.size_uset, hslot])
  else (emptyWithCapacity 0, ⟨slot, hslot⟩)

end Compress

end CooTensor.Internal

end NumLean
