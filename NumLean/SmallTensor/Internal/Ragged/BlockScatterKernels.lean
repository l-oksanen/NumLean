/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Ragged.BlockKernels

/-!
# The kernel of `Ragged.scatterAddBlockMatVec`: a scaled block scatter-add, segment by segment

`xs.scatterAddBlockMatVec map scale dst` (`SmallTensor/Ragged.lean`), for a ragged tensor `xs` of small matrices
`R^⟦m, n⟧`, `scale : R^⟦m⟧^[nSegments]` and `dst : R^⟦n⟧^[nd]`, adds into the blocks of `dst`, one segment after the
other, the transposed values times the block of `scale` of their segment: the product of a block sparse row (BSR)
matrix with a vector of blocks from the left (`x *ᵥ A`), which sums over the stored blocks of one column, which a CSR
matrix does not store together. As for the scatter with scalar values (`Tensor/Internal/Ragged/ScatterKernels.lean`), it
is a scatter-add. For the segments `s` in increasing order, the block `xo = scale[s]` is read once, then for the
positions `k` of the segment, in order, the block of `dst` at `idx[k] * n` is updated in place:
`out := out + (SmallTensor.transpose v).matVecMul xo`, with `v` the block `k` of the values and the accumulator on the
left. An output block so receives its additions in increasing position, from `dst`: the order of the scatter
observation of the walk, so at `Float64` the kernel gives the bits of the formula (`scatterAddBlockMatVecFormula`,
`BlockScatterDispatch.lean`). Two segments that hold the same entry of the table add into the same output block one
after the other.

## Structure

As the gather kernel of the block product (`BlockKernels.lean`):

* the loops are the segment walk (`Tensor.Offsets.Internal.segmentWalkStart`, `Tensor/Internal/Offsets/Walk.lean`): the
  segments, the offsets in an `[IndexInteger ι]` store, the end of each segment clamped to `nValues`, the block
  `scale[s]` loaded once per segment (`load`, `blockScatterLoad`), and the positions of a segment, the output threaded
  through them (written in place when `dst` is exclusive);
* `blockScatterKernel`: over `[IndexInteger ι] [IndexInteger κ]`, from the data of `dst`, under the hypothesis that the
  sizes fit a `USize` (`SegmentBlockFit` of the gather kernel, with `nSegments * m` the scalars of `scale` and `nd * n`
  those of the output). The test is the caller's (`BlockScatterDispatch.lean`) and not an `Option` result: a kernel that
  returns `none` leaves the caller holding `dst` for its fallback, so the call keeps a second reference alive and the
  update copies (see `Tensor/Internal/Ragged/ScatterKernels.lean`).

What it computes is `BlockScatterKernelsSpec.lean`, and its dispatch on the storages of the offsets and of the table is
`BlockScatterDispatch.lean`.

The shape reaches the loops as in the gather kernel. The loops take the load of `scale[s]` and the block step
`(k, j, xo, out) ↦ out'` as function arguments, which the specialiser compiles into them, and
`scatterAddBlockMatVec` (`BlockScatterDispatch.lean`) and the tier-1 `Ragged.scatterAddBlockMatVec` are `@[inline]`. At a
call with a literal shape the step is straight-line scalar code at a covered shape (`SmallTensor.ureadFlat`, `transpose`
and `matVecMul`, `SmallTensor.uwriteFlat`). `scale[s]` is passed from the segment loop to the inner loop as a small
tensor: one small tensor per segment, none per value.

## The reads and writes

The step reads the values and the output, and writes the output, and `load` (`blockScatterLoad`) reads `scale`, all with
the proof of their bounds, as in the gather kernel: the size test (`SegmentBlockFit`) reaches them as a proof argument,
and the loops give `k < nValues` (the segment ends are clamped), `j < nd` (the bound `hb` of the table), `s < nSegments`
(the loop test) and the size of the output. The step returns the output with its size. The component law of the step is
`get_blockScatterStep` (`BlockScatterKernelsSpec.lean`). No access is checked per element and the body never panics. The
bound of the table is the hypothesis `hb` of the kernel; the dispatch derives it from `map.bounded` through the link of
the store.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

section Loops

variable {R Ks X : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The output of the transposed block product, `nd` blocks of `n` scalars: the segment walk (`segmentWalkStart`) from the
data `dst` of the start, `load s` the block of `scale` of the segment `s` and `step` adding the product of the
transposed block `k` of the values with it to the block `j` of the output. `sp` holds the offsets, `sx` the index table,
whose entries are below `nd` (`hb`). The load and the step get the size test `hfit` as a proof. In place when `dst` is
exclusive. -/
@[specialize] def blockScatterKernel {nSegments nd nValues : Nat} (hfit : SegmentBlockFit nSegments nd nValues m n)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nd)
    (load : SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → X)
    (step : SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      X → (out : Ks) → ArrayType.size out = nd * n → { y : Ks // ArrayType.size y = nd * n })
    (dst : Ks) (hdst : ArrayType.size dst = nd * n) : { y : Ks // ArrayType.size y = nd * n } :=
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  segmentWalkStart sp sx hx
    (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
    (load hfit) (fun k j hk hj xo s => step hfit k j hk hj xo s.1 s.2)
    nSegments.toUSize nValues.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno)
    (by rw [hnx, hx]) ⟨dst, hdst⟩

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- The block step of `xs.scatterAddBlockMatVec map scale dst` on the flat store of the values (`nValues` blocks of
`m * n` scalars): the block `j` of the output, at `j * n`, becomes `acc + (SmallTensor.transpose v).matVecMul xo`, with
`acc` the block there and `v` the block `k` of the values (at `k * (m * n)`). The offsets per block are computed once.
The caller gives the size test (`SegmentBlockFit`) and the loops give `k < nValues`, `j < nd` and the size of the output,
so every read and write is in range and the `USize` offsets are exact. -/
@[inline] def blockScatterStep (m n : Nat) {nSegments nd nValues : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nValues * (m * n)) :
    SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nd * n →
      { y : Ks // ArrayType.size y = nd * n } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  fun hfit k j hk hj xo out hout =>
    let v : SmallTensor R h(m, n) := SmallTensor.ureadFlat vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nValues hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let base := j * nu
    have hbase : base.toNat + n ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block j n nd hj (by have := hfit.2.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.2.1
    let acc : SmallTensor R h(n) := SmallTensor.ureadFlat out base hbase hs
    ⟨SmallTensor.uwriteFlat out base (acc + (SmallTensor.transpose v).matVecMul xo) hbase hs,
      (SmallTensor.size_uwriteFlat out base _ hbase hs).trans hout⟩

/-- The load of the scatter kernel: the block `s` of `scale` (`nSegments` blocks of `m` scalars), at `s * m`. The caller
gives the size test and the loop gives `s < nSegments`. -/
@[inline] def blockScatterLoad (m n : Nat) {nSegments nd nValues : Nat} (xs : Ks)
    (hxs : ArrayType.size xs = nSegments * m) :
    SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → SmallTensor R h(m) :=
  let mu := m.toUSize
  fun hfit s hs => SmallTensor.ureadFlat xs (s * mu)
    (by rw [hxs]; exact (USize.toNat_mul_toUSize_block s m nSegments hs (by have := hfit.2.2.2.1; omega)).2)
    (by rw [hxs]; exact hfit.2.2.2.1)

end Step

end Tensor.Ragged.Internal

end NumLean
