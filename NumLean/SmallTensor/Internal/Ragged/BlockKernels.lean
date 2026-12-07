/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.HasFlatReprLemmas
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.Tensor.Internal.Offsets.Walk

/-!
# The kernel of `Ragged.segmentGatherBlockMatVec`: gather, block product and segmented sum in one pass

`xs.segmentGatherBlockMatVec map x` (`SmallTensor/Ragged.lean`), for a ragged tensor `xs` of small matrices
`R^⟦m, n⟧` and `x : R^⟦n⟧^[nx]`, is a gather of the blocks of `x` through `map`, one small product
`v.matVecMul xb` per value, and a sum over each segment of the offsets: the product of a block sparse row (BSR)
matrix with a vector of blocks. As in the segmented reduction with scalar values
(`Tensor/Internal/Ragged/DotKernels.lean`), the kernel does the three in one pass over the offsets: neither the
gathered blocks (`nValues * n` scalars) nor the products (`nValues * m`) are stored. A batched GEMV would store both.

The values are the flat storage of `xs.values`, block `k` at `k * (m * n)`, row-major
(`SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat`), and the blocks of `x` are those of `x.data`, block `j` at
`j * n`. Block `o` of the output, at `o * m`, is the accumulator of the segment `o`: it starts at `0` and every value
of the segment adds `v.matVecMul xb` to it, in place, in increasing position: the additions of the fold
(`Offsets.foldSegment`, from `0`, the accumulator on the left, the small product of NumLean). At `Float64` the kernel
gives the bits of the fold.

## Structure

* the loops are the segment walk (`Tensor.Offsets.Internal.segmentWalkStart`, `Tensor/Internal/Offsets/Walk.lean`):
  the segments, the offsets in an `[IndexInteger ι]` store and the end of each segment clamped to `nValues`, and the
  positions of a segment, each applying the block step to the output; `load o` is the segment `o` with its bound,
  which the block step takes;
* `segmentGatherBlockMatVecKernel`: over `[IndexInteger ι] [IndexInteger κ]`, the fresh output of zeros, `none` where
  `nSegments * m`, `nx * n` or `nValues * (m * n)` does not fit a `USize` (`SegmentBlockFit`);
* the dispatch is in `BlockDispatch.lean` (`segmentGatherBlockMatVec`: two nested `withStorage`, each function one
  call, with the cold formula `segmentGatherBlockMatVecFormula`), and the specification in `BlockKernelsSpec.lean`
  (`getElem_segmentGatherBlockMatVecKernel`).

## The block step reaches the loops with the shape

The shape `(m, n)` is a `Nat`, which the specialiser does not specialise on. So the loops do not know the shape: they
take the block step, a function `(k, j, o, out) ↦ out'`, as an argument, and the specialiser compiles a copy of them
for each step they are applied to. `blockStep` builds it and the dispatch `segmentGatherBlockMatVec`
(`BlockDispatch.lean`), which applies it, is `@[inline]`, as is `Ragged.segmentGatherBlockMatVec` that calls it: at a
call with a literal shape the step is built with the literal, and the small tensors of the step fold to straight-line
scalar code at a covered shape (`SmallTensor.ofFn` of loads, the unrolled `matVecMul`, one store per component,
`SmallTensor.uwriteFlat`). At a variable shape the step dispatches on the shape at run time. A caller at a concrete
scalar should call the product at a literal shape: with a variable shape, the step built at the concrete scalar is the
dispatch over every covered shape for every component, which the code generator does not finish.

## The reads and writes

The step reads the values, `x` and the output, and writes the output, with `ArrayType.uget`/`uset` at `USize` offsets
(`SmallTensor.ureadFlat`, `SmallTensor.uwriteFlat`), each with the proof of its bound: there is no `lcProof` in the
step. The kernel's size test (`SegmentBlockFit`: `nValues * (m * n)`, `nx * n` and `nSegments * m` fit a `USize`)
reaches the step as a proof argument, and the loops give `k < nValues` (the segment ends are clamped), `j < nx` (the
bound `hb` of the index table) and `o < nSegments` (the loop test), with the size of the output; so the `USize`
offsets are the `Nat` offsets, and every read and write is in range. Every write is an `ArrayType.uset`, so the step
keeps the size of the output, which it returns with the output. The component laws of the reads, the writes and the
step are in `BlockKernelsSpec.lean`. No read is checked per element and the body never panics.

The dispatch gives `hb`, the bound of the index table, from `map.bounded` through the link of the store
(`IndexArray.Internal.toNat_uget_lt_of_entry_lt`); where the kernel gives `none` it falls back to the formula.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

/-- The sizes that the loops and the block step form as `USize`s fit: the offsets, the blocks of the values, the
blocks of `x`, and the scalars of the output (`nSegments * m`), of `x` (`nx * n`) and of the values
(`nValues * (m * n)`). -/
def SegmentBlockFit (nSegments nx nValues m n : Nat) : Prop :=
  nSegments + 1 < USize.size ∧ nValues < USize.size ∧ nx < USize.size ∧ nSegments * m < USize.size ∧
    nx * n < USize.size ∧ nValues * (m * n) < USize.size

instance (nSegments nx nValues m n : Nat) : Decidable (SegmentBlockFit nSegments nx nValues m n) := by
  unfold SegmentBlockFit; infer_instance

section Loops

variable {R Ks : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The output of the segmented block product, `nSegments` blocks of `m` scalars: the segment walk
(`segmentWalkStart`) from a fresh output of zeros, `load o := o` (the segment, with its bound) and `step` adding the
product of the block `k` of the values with the block `j` of `x` to the block `o` of the output. `sp` holds the
offsets, `sx` the index table, whose entries are below `nx` (`hb`). The step gets the size test as a proof. `none`
where a size does not fit a `USize`. -/
@[specialize] def segmentGatherBlockMatVecKernel [Zero R] {nSegments nx nValues : Nat} (m n : Nat) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nx)
    (step : SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues → j.toNat < nx →
      o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m }) :
    Option { y : Ks // ArrayType.size y = nSegments * m } :=
  if hfit : SegmentBlockFit nSegments nx nValues m n then
    have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
    some (segmentWalkStart sp sx hx
      (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
      (fun o ho => (⟨o, ho⟩ : { o : USize // o.toNat < nSegments }))
      (fun k j hk hj o s => step hfit k j o.1 hk hj o.2 s.1 s.2)
      nSegments.toUSize nValues.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno)
      (by rw [hnx, hx]) ⟨ArrayType.replicate (nSegments * m) 0, ArrayType.size_replicate _ _⟩)
  else
    none

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]

variable [Zero R] [Add R] [Mul R]

/-- The block step of `xs.segmentGatherBlockMatVec map x` on the flat stores of the values (`nValues` blocks of
`m * n` scalars) and of `x` (`nx` blocks of `n`): the block `o` of the output, at `o * m`, becomes
`acc + v.matVecMul xb`, with `acc` the block there, `v` the block `k` of the values (at `k * (m * n)`) and `xb` the
block `j` of `x` (at `j * n`). The offsets per block are computed once. The kernel gives the size test
(`SegmentBlockFit`) and the loops give `k < nValues`, `j < nx`, `o < nSegments` and the size of the output, so every
read and write is in range and the `USize` offsets are exact. -/
@[inline] def blockStep (m n : Nat) {nSegments nx nValues : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nValues * (m * n)) (hxs : ArrayType.size xs = nx * n) :
    SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues → j.toNat < nx →
      o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  let mu := m.toUSize
  fun hfit k j o hk hj ho out hout =>
    let v : SmallTensor R h(m, n) := SmallTensor.ureadFlat vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nValues hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let xb : SmallTensor R h(n) := SmallTensor.ureadFlat xs (j * nu)
      (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nx hj (by have := hfit.2.2.2.2.1; omega)).2)
      (by rw [hxs]; exact hfit.2.2.2.2.1)
    let base := o * mu
    have hbase : base.toNat + m ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block o m nSegments ho (by have := hfit.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.1
    let acc : SmallTensor R h(m) := SmallTensor.ureadFlat out base hbase hs
    ⟨SmallTensor.uwriteFlat out base (acc + v.matVecMul xb) hbase hs,
      (SmallTensor.size_uwriteFlat out base _ hbase hs).trans hout⟩

end Step

end Tensor.Ragged.Internal

end NumLean
