module

public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.IndexInteger

/-!
# `ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks`: scatter of blocks through an index table

`ArrayType.scatterBlocks src m width map … dst` is `dst` with the `m` blocks of `width` elements of `src`
written, in place, at the block positions that the index table `map` (`m` entries of any `IndexInteger` store)
holds: block `k` of `src` goes to the elements `map[k] * width + j`, `j < width`, of `dst`, for `k = 0, 1, …` in
this order, so a position that the table hits twice holds the last block written. `scatterAddBlocks a src …`
adds instead: it writes `a * src[k * width + j] + dst[map[k] * width + j]`, componentwise with `K`'s `*` and `+`
and the accumulator on the right of the sum, so a repeated position accumulates in table order.

The accesses are unchecked: the loop reads and writes with `ArrayType.uget` and `ArrayType.uset` at `USize`
offsets. What makes them exact is a hypothesis, not a test inside the loop: the table entries address blocks
inside `dst` (`hmap`: `map[k] * width + width ≤ size dst`), and the sizes that the loop forms as `USize`s fit
(`hfit`, `ArrayType.ScatterFit`), so a caller makes the size test once, before the loop, and runs its formula
where it fails.

They are `@[inline]` definitions, not class fields: there is no `implemented_by` and no instance. They are written
against `Storage/IndexInteger.lean` (the index table is a store of any of the three entry types), and so they
cannot live in `Interface/ArrayType.lean` or `ArrayTypeLemmas.lean`, which `Storage/Internal/BufferBuild.lean`
imports (a cycle). Their laws are in `Interface/ArrayTypeScatterLemmas.lean`.

`Internal.pushBlock` is the block operation that appends: it grows its output by one block, where `writeBlock`
writes into a destination of fixed size. A loop that does not know its count in advance (the merge of two sparse
vectors, `SparseVector/Merge.lean`) pushes; with `writeBlock` it would need an output of the largest size,
`(p + q) * nX`, and a truncation.
-/

@[expose] public section

namespace NumLean

universe u v

namespace ArrayType

/-- The sizes that the scatter loop forms as `USize`s fit: the width, the destination, the table's blocks of
`src` (`m * width`) and the number of blocks. -/
def ScatterFit (m width dstSize : Nat) : Prop :=
  width < USize.size ∧ dstSize < USize.size ∧ m * width < USize.size ∧ m < USize.size

instance (m width dstSize : Nat) : Decidable (ScatterFit m width dstSize) := by
  unfold ScatterFit; infer_instance

namespace Internal

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

/-- `writeBlock` from the component `j` on: `out[dst + j'] := vals[src + j']` for `j ≤ j' < w`. -/
@[specialize] def writeBlockLoop (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (j : USize) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    writeBlockLoop vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j) (ArrayType.uget vals (src + j) hs) hd)
      (by rw [ArrayType.size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by the `w` elements of `vals` at `src`, in place. -/
@[inline] def writeBlock (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  writeBlockLoop vals src dst w m hsrc hv hdst hm 0 out hout

/-- `pushBlock` from the element `c` on: append `src[off + c']` for `c ≤ c' < w`. -/
@[specialize] def pushBlock.loop (src : Ks) (off w : USize)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (m : Nat) (c : USize) (hc : c.toNat ≤ w.toNat) (out : Ks)
    (hout : ArrayType.size out = m + c.toNat) : { o : Ks // ArrayType.size o = m + w.toNat } :=
  if h : c < w then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e : (off + c).toNat = off.toNat + c.toNat := USize.toNat_add_of_lt_size (by omega)
    have e1 := USize.toNat_add_one_of_lt h
    pushBlock.loop src off w hsrc hv m (c + 1) (by omega)
      (ArrayType.push out (ArrayType.uget src (off + c) (by omega)))
      (by rw [ArrayType.size_push, hout, e1]; omega)
  else
    have : ¬ c.toNat < w.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    ⟨out, by rw [hout]; omega⟩
termination_by w.toNat - c.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt h
  have := USize.lt_iff_toNat_lt.mp h
  omega

/-- `out` with the `w` elements of `src` at `off` appended, one by one. It grows its output, where
`writeBlock` writes into a destination of fixed size: a loop that does not know its count in advance (the
merge of two sparse vectors) pushes, and with `writeBlock` it would need an output of the largest size and a
truncation. -/
@[inline] def pushBlock (src : Ks) (off w : USize) (hsrc : off.toNat + w.toNat ≤ ArrayType.size src)
    (hv : ArrayType.size src < USize.size) (out : Ks) :
    { o : Ks // ArrayType.size o = ArrayType.size out + w.toNat } :=
  pushBlock.loop src off w hsrc hv (ArrayType.size out) 0 (by simp) out (by simp)

/-- `addBlock` from the component `j` on: `out[dst + j'] := a * vals[src + j'] + out[dst + j']` for
`j ≤ j' < w`, each component read and written once. -/
@[specialize] def addBlockLoop [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (j : USize) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    addBlockLoop a vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j)
        (a * ArrayType.uget vals (src + j) hs + ArrayType.uget out (dst + j) hd) hd)
      (by rw [ArrayType.size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by `a` times the `w` elements of `vals` at `src` plus
themselves, in place. -/
@[inline] def addBlock [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  addBlockLoop a vals src dst w m hsrc hv hdst hm 0 out hout

variable {ι : Type} [IndexInteger ι]

/-- The entries `k` from `k` on: apply the block operation `blk` to the `width` components of `vals` at
`k * width` and to the block at the offset `map[k] * width` of `out`. `d` is the size of the destination. The
block operation is told that its block size `w` is `width` (`w.toNat = width`): `writeBlock` and `addBlock`
ignore it, an operation on whole elements of `width` components (`CooTensor.Internal.addElem`) needs it. -/
@[specialize] def blocksLoop (s : IndexInteger.Store ι) (vals : Ks) (width m d : Nat) (hs : IndexInteger.size s = m)
    (hvals : ArrayType.size vals = m * width)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), IndexInteger.toNat (IndexInteger.uget s k hk) * width + width ≤ d)
    (hw : width < USize.size) (hd : d < USize.size) (hN : m * width < USize.size)
    (hn : m < USize.size)
    (blk : (vals : Ks) → (src dst w : USize) → w.toNat = width → (m : Nat) → src.toNat + w.toNat ≤ ArrayType.size vals →
      ArrayType.size vals < USize.size → dst.toNat + w.toNat ≤ m → m < USize.size → (out : Ks) →
      ArrayType.size out = m → { o : Ks // ArrayType.size o = m })
    (k : USize) (out : Ks) (hout : ArrayType.size out = d) : { o : Ks // ArrayType.size o = d } :=
  if hk' : k < m.toUSize then
    have hk : k.toNat < m := by
      have := USize.lt_iff_toNat_lt.mp hk'
      rwa [USize.toNat_toUSize_of_lt m hn] at this
    have hks : k.toNat < IndexInteger.size s := hs ▸ hk
    have he := hmap k hks
    have hww : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hw
    have hmul1 : k.toNat * width < USize.size := by
      have := Nat.mul_le_mul_right width (Nat.le_of_lt hk); omega
    have hmul2 : IndexInteger.toNat (IndexInteger.uget s k hks) * width < USize.size := by omega
    have e2 : (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize).toNat = IndexInteger.toNat (IndexInteger.uget s k hks) * width := by
      rw [IndexInteger.toUSize_eq]; exact USize.toNat_toUSize_mul_toUSize _ _ hmul2
    have e3 : (k * width.toUSize).toNat = k.toNat * width := by
      rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact hmul1), hww]
    have h1 : (k * width.toUSize).toNat + width.toUSize.toNat ≤ ArrayType.size vals := by
      rw [e3, hww, hvals]; exact Nat.mul_add_le_mul_of_lt _ hk
    have h2 : (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize).toNat + width.toUSize.toNat ≤ d := by
      rw [e2, hww]; exact he
    let r := blk vals (k * width.toUSize) (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize) width.toUSize
      hww d h1 (by omega) h2 hd out hout
    blocksLoop s vals width m d hs hvals hmap hw hd hN hn blk (k + 1) r.1 r.2
  else ⟨out, hout⟩
termination_by m - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk'
  omega

end Internal

open IndexInteger

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]

/-- `dst` with the blocks of `src` written at the block positions of the table `map`, in place: block `k` of
`src` (`src[k * width + j]`, `j < width`) is written at `dst[map[k] * width + j]`, for `k = 0, 1, …` in order.
The table `map` has `m` entries, each addressing a block inside `dst` (`hmap`), and the sizes fit (`hfit`). A
position that the table hits twice holds the last block written. -/
@[inline] def scatterBlocks (src : Ks) (m width : Nat) (map : Store ι) (hmap_size : IndexInteger.size map = m)
    (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
    (hfit : ScatterFit m width (ArrayType.size dst)) : Ks :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w) 0 dst rfl).1

/-- `dst` with `a` times the blocks of `src` added at the block positions of the table `map`, in place: for
`k = 0, 1, …` in order, `dst[map[k] * width + j] := a * src[k * width + j] + dst[map[k] * width + j]` for
`j < width`. A position that the table hits twice accumulates in table order. -/
@[inline] def scatterAddBlocks [Mul K] [Add K] (a : K) (src : Ks) (m width : Nat) (map : Store ι)
    (hmap_size : IndexInteger.size map = m) (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
    (hfit : ScatterFit m width (ArrayType.size dst)) : Ks :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w) 0 dst rfl).1

end ArrayType

end NumLean
