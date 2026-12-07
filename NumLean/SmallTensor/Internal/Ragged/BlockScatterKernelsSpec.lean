/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Ragged.BlockScatterKernels
public import NumLean.SmallTensor.Internal.Ragged.BlockKernelsSpec

/-!
# What the kernel of `Ragged.scatterAddBlockMatVec` computes

On the store `sp` of the table of the offsets of a ragged tensor `xs` of small matrices and the store `sx` of the table
of a lookup map `map` (linked by `hlp` and `hlx`), the block `j` of the result of `blockScatterKernel` with the load
`blockScatterLoad m n scale.data` and the step `blockScatterStep m n xs.values.data` from `dst.data` is
`Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k => if map.get k = j then acc' +
(SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[j]` (`getElem_blockScatterKernel`): the output
block `j` receives its additions in increasing position, from the block `j` of `dst`, the accumulator on the left, for
every scalar with `Zero`, `Add` and `Mul`. No distinctness of the table entries is used.

The output is observed block by block, as the tensor of small vectors on its store, with the links of the gather kernel
(`BlockKernelsSpec.lean`: `ureadFlat_eq_getElem`, `getElem_uwriteFlat_block`):

* `get_blockScatterStep`: the component law of the step, from the reads and writes at a `USize` offset
  (`SmallTensor.getElem_ureadFlat`, `SmallTensor.get_uwriteFlat`): the block `j` of the output becomes
  `acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` and `v` the blocks read, and every other position is
  unchanged;
* `blockScatterLoad_eq_getElem`: the load of the segment `s` is `scale[s]`;
* `getElem_blockScatterStep`: the step at the position `k` and the index `j'` adds
  `(transpose xs.values[k]).matVecMul xo` to the block `j'` and leaves the other blocks alone;
* `getElem_blockScatterKernel`: the kernel is the segment walk (`Tensor/Internal/Offsets/Walk.lean`) with the load
  `blockScatterLoad`, so by its scatter form `obs_segmentWalk_eq_foldl_foldSegment`, with `getElem_blockScatterStep` and
  `blockScatterLoad_eq_getElem` as the step lemma (the slot of a step is its table entry), the block `j` of the result is
  the fold of the scatter form from the block `j` of `dst`; the fit of the sizes is its hypothesis.

The statements take the ragged tensor `xs` and the lookup map `map` apart, as the gather kernel does.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m n nSegments nd nValues : Nat}

/-- The load of the scatter kernel at the segment `s` is the entry `s` of `scale`. -/
theorem blockScatterLoad_eq_getElem (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (hfit : SegmentBlockFit nSegments nd nValues m n) (s : USize) (hs : s.toNat < nSegments) :
    blockScatterLoad m n (nd := nd) (nValues := nValues) scale.data scale.size_data hfit s hs =
      scale[(⟨s.toNat, hs⟩ : Fin nSegments)] :=
  ureadFlat_eq_getElem scale s hs
    (by rw [scale.size_data]; exact (USize.toNat_mul_toUSize_block s m nSegments hs (by have := hfit.2.2.2.1; omega)).2)
    (by rw [scale.size_data]; exact hfit.2.2.2.1)

variable [Zero R] [Add R] [Mul R]

omit [HasDefaultFlatRepr R Ks] in
/-- **The law of the scatter block step.** Position `q` of the output after the step at `(k, j)` with the block `xo` of
`scale` is, in the block `j` (`j * n ≤ q < j * n + n`), component `q - j * n` of
`acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the block `j` of the output and `v` the block `k` of the
values, both read before the write; every other position is unchanged. -/
theorem get_blockScatterStep (m n : Nat) {nSegments nd nValues : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nValues * (m * n)) (hfit : SegmentBlockFit nSegments nd nValues m n)
    (k j : USize) (hk : k.toNat < nValues) (hj : j.toNat < nd) (xo : SmallTensor R h(m)) (out : Ks)
    (hout : ArrayType.size out = nd * n) (q : Nat) (hq : q < nd * n) :
    ArrayType.get (blockScatterStep m n vals hvals hfit k j hk hj xo out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nd * n)]; exact hq) =
      if hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n then
        ((SmallTensor.ureadFlat out (j * n.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block j n nd hj (by have := hfit.2.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)) +
          (SmallTensor.transpose (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nValues hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n))).matVecMul xo)[
            (⟨q - j.toNat * n, by omega⟩ : Fin n)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block j n nd hj (by have := hfit.2.2.2.2.1; omega)).1
  simp only [blockScatterStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

/-- **The scatter block step on the blocks of the output.** On the values of `xs`, the step at the position `k` and the
index `j'` with the block `xo` adds `(transpose xs.values[k]).matVecMul xo` to the block `j'` of the output, read as a
tensor of small vectors, and leaves the other blocks alone. -/
theorem getElem_blockScatterStep (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (hfit : SegmentBlockFit nSegments nd nValues m n) (k j' : USize) (hk : k.toNat < nValues)
    (hj : j'.toNat < nd) (xo : SmallTensor R h(m)) (out : Ks) (hout : ArrayType.size out = nd * n)
    (q : Fin nd) :
    (⟨(blockScatterStep m n xs.values.data xs.values.size_data hfit k j' hk hj xo out hout).1,
        by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nd * n)]; rfl⟩ :
        Tensor (SmallTensor R h(n)) (Fin nd))[q] =
      if j'.toNat = q.1 then
        (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nd))[q] +
          (SmallTensor.transpose xs.values[(⟨k.toNat, hk⟩ : Fin nValues)]).matVecMul xo
      else (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nd))[q] := by
  simp only [blockScatterStep]
  rw [getElem_uwriteFlat_block out hout j' hj]
  by_cases hqj : j'.toNat = q.1
  · rw [ite_eq_left hqj, ite_eq_left hqj]
    have eacc := ureadFlat_eq_getElem (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nd)) j' hj
    rw [show (⟨j'.toNat, hj⟩ : Fin nd) = q from Fin.ext hqj] at eacc
    have ev : ∀ h1 h2, (SmallTensor.ureadFlat xs.values.data (k * (m * n).toUSize) h1 h2 : SmallTensor R h(m, n)) =
        xs.values[(⟨k.toNat, hk⟩ : Fin nValues)] := fun h1 h2 => ureadFlat_eq_getElem xs.values k hk h1 h2
    erw [eacc, ev]
  · rw [ite_eq_right hqj, ite_eq_right hqj]

/-- **The block scatter kernel adds in the order of the fold.** On the store `sp` of the table of `xs.offsets` and the
store `sx` of the table of `map` (linked by `hlp` and `hlx`), the block `j` of the result `y` of `blockScatterKernel` with
the load of `scale` and the scatter step of the values of `xs`, read as a tensor of small vectors, is the fold over the
segments `s` of `xs.offsets.foldSegment s` of `acc + (SmallTensor.transpose xs.values[k]).matVecMul scale[s]` at the
positions `k` with `map.get k = j`, from the block `j` of `dst`: the additions to the block `j` happen in increasing
position, the accumulator on the left, with the transpose and small product. `hb` is any proof. -/
theorem getElem_blockScatterKernel (hfit : SegmentBlockFit nSegments nd nValues m n)
    (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues) (map : LookupMap nValues nd) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < nd)
    (scale : Tensor (SmallTensor R h(m)) (Fin nSegments)) (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    {y : { y : Ks // ArrayType.size y = nd * n }}
    (hy : blockScatterKernel hfit sp hp sx hx hb (blockScatterLoad m n scale.data scale.size_data)
      (blockScatterStep m n xs.values.data xs.values.size_data) dst.data dst.size_data = y) (j : Fin nd) :
    (⟨y.1, y.2⟩ : Tensor (SmallTensor R h(n)) (Fin nd))[j] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[j] := by
  subst hy
  unfold blockScatterKernel
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (IndexInteger.uget sx k hk)).toNat < nd :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  -- the walk: its state, its load (the block `scale[s]`), its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nd * n }
  let ld := blockScatterLoad m n (nd := nd) scale.data scale.size_data hfit
  let stp := blockScatterStep m n xs.values.data xs.values.size_data hfit
  let step : (k j : USize) → k.toNat < nValues → j.toNat < nd → SmallTensor R h(m) → σ → σ :=
    fun k j hk hj xo s => stp k j hk hj xo s.1 s.2
  let obs : Fin nd → σ → SmallTensor R h(n) := fun q s =>
    (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(n)) (Fin nd))[q]
  let s0 : σ := ⟨dst.data, dst.size_data⟩
  -- one step adds its product to the block of its table entry
  have hstep : ∀ (o' : Fin nSegments) (k : Fin nValues) (s : σ) (q : Fin nd),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2.1)
        (ld o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nSegments.toUSize.toNat_lt_size))) s) =
        if map.get k = q then obs q s + (SmallTensor.transpose xs.values[k]).matVecMul scale[o'] else obs q s := by
    intro o' k s q
    have hj' : (map.get k).1.toUSize.toNat = (map.get k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get k).2 hfit.2.2.1)
    have ek : (⟨k.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size)⟩ :
        Fin nValues) = k := Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1))
    have eo : (⟨o'.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nSegments.toUSize.toNat_lt_size)⟩ :
        Fin nSegments) = o' := Fin.ext (USize.toNat_toUSize_of_lt _ (by have := o'.2; have := hfit.1; omega))
    simp only [obs, step, stp, ld]
    rw [getElem_blockScatterStep, blockScatterLoad_eq_getElem scale hfit, ek, eo]
    by_cases h : map.get k = q
    · rw [ite_eq_left (by rw [hj', h]), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (Fin.ext (hj'.symm.trans e))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldl_foldSegment xs.offsets map sp hp sx hx hlp hlx hb' ld step
    (ns := nSegments.toUSize) (nx := nValues.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc s k => acc + (SmallTensor.transpose xs.values[k]).matVecMul scale[s]) hstep s0 j
  -- the start output is `dst`
  have h0j : obs j s0 = dst[j] := rfl
  rw [h0j] at key
  exact key
end Tensor.Ragged.Internal

end NumLean
