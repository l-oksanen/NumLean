module

public import NumLean.SmallTensor.Internal.HasFlatReprLemmas
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.Sparse.CsrMatrix
public import NumLean.Tensor.Internal.Compressed.SegmentLoop

/-!
# The row kernel of the block product: gather, block product and segmented sum in one pass

`A *ᵥ x` for `A : CsrMatrix (SmallTensor R h(m, n)) I J` and `x : Tensor (SmallTensor R h(n)) J` is
a gather of the blocks of `x` at the column indices, one small product `v.matVecMul xb` per stored
block, and a segmented sum over the row pointers. As in the product with scalar entries
(`Internal/SparseMatrixProduct/Kernels.lean`), the kernel does the three in one pass over the pointers:
neither the gathered blocks (`nnz * n` scalars) nor the products (`nnz * m`) are stored. A batched
GEMV would store both.

The values are the flat storage of `A.values`, block `k` at `k * (m * n)`, row-major
(`SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat`), and the blocks of `x` are those of `x.data`, block `j` at
`j * n`. Block `o` of the output, at `o * m`, is the accumulator of the row `o`: it starts at `0` and every
stored block of the row adds `v.matVecMul xb` to it, in place, in stored order: the additions of the
fold (`CompressedLayout.foldSegment`, from `0`, the accumulator on the left, the small product of
NumLean). At `Float64` the kernel gives the bits of the fold.

## Structure

* the loops are the segment walk (`CompressedPattern.Internal.segmentWalk`,
  `Tensor/Internal/Compressed/SegmentLoop.lean`): the segments, the pointers in an `[IndexInteger ι]` store and
  the end of each segment clamped to `nnz`, and the stored positions of a segment, each applying the block
  step to the output; `load o` is the segment `o` with its bound, which the block step takes;
* `blockProductKernel`: over `[IndexInteger ι] [IndexInteger κ]`, the fresh output of zeros, `none` where
  `nOuter * m`, `nInner * n` or `nnz * (m * n)` does not fit a `USize` (`BlockProductFit`);
* the dispatch is in `RowDispatch.lean` (`blockProduct`: two nested `withStorage`, each function one
  call, with the cold formula `blockProductFormula`), and the specification in `KernelsSpec.lean`
  (`getElem_blockProductKernel`).

## The block step reaches the loops with the shape

The shape `(m, n)` is a `Nat`, which the specialiser does not specialise on. So the loops do not know
the shape: they take the block step, a function `(k, j, o, out) ↦ out'`, as an argument, and the
specialiser compiles a copy of them for each step they are applied to. `blockStep` builds it and
`blockProduct` (`RowDispatch.lean`), which applies it, is `@[inline]`, as is
`CsrMatrix.blockMatVecMulImpl` (the run-time body of `CsrMatrix.blockMatVecMul`): at a call with a literal shape the step is built with the literal, and the
small tensors of the step fold to
straight-line scalar code at a covered shape (`SmallTensor.ofFn` of loads, the unrolled
`matVecMul`, one store per component, `SmallTensor.uwriteFlat`). At a variable shape the step dispatches on the shape
at run time. A caller at a concrete scalar should call the product at a literal shape: with a variable
shape, the step built at the concrete scalar is the dispatch over every covered shape for every
component, which the code generator does not finish.

## The reads and writes

The step reads the values, `x` and the output, and writes the output, with `ArrayType.uget`/`uset` at
`USize` offsets (`SmallTensor.ureadFlat`, `SmallTensor.uwriteFlat`), each with the proof of its bound: there is no `lcProof` in
the step. The kernel's size test (`BlockProductFit`: `nnz * (m * n)`, `nInner * n` and `nOuter * m` fit a
`USize`) reaches the step as a proof argument, and the loops give `k < nnz` (the segment ends are clamped),
`j < nInner` (the bound `hb` of the indices) and `o < nOuter` (the loop test), with the size of the output;
so the `USize` offsets are the `Nat` offsets, and every read and write is in range. Every write is an
`ArrayType.uset`, so the step keeps the size of the output, which it returns with the output. The component
laws of the reads, the writes and the step are in `StepSpec.lean`. No read is checked per element and the
body never panics.

The dispatch (`blockProduct`) gives `hb`, the bound of the indices, from `pattern.bounded` through the link
of the store (`IndexArray.Internal.toNat_uget_lt_of_entry_lt`).

## The body

`CsrMatrix.blockMatVecMulImpl`, the run-time body of `CsrMatrix.blockMatVecMul` (`@[csimp]`), is one call of `blockProduct` (`RowDispatch.lean`), which runs
`blockProduct` on the layout, `x` read as a `Tensor _ (Fin nJ)` (no copy); where the kernel gives `none` the
dispatch falls back to the formula.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

/-- The sizes that the loops and the block step form as `USize`s fit: the pointers, the stored blocks,
the columns, and the scalars of the output (`nOuter * m`), of `x` (`nInner * n`) and of the values
(`nnz * (m * n)`). -/
def BlockProductFit (nOuter nInner nnz m n : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nnz < USize.size ∧ nInner < USize.size ∧ nOuter * m < USize.size ∧
    nInner * n < USize.size ∧ nnz * (m * n) < USize.size

instance (nOuter nInner nnz m n : Nat) : Decidable (BlockProductFit nOuter nInner nnz m n) := by
  unfold BlockProductFit; infer_instance

section Loops

variable {R Ks : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The output of the block product, `nOuter` blocks of `m` scalars: the segment walk (`segmentWalkStart`)
from a fresh output of zeros, `load o := o` (the segment, with its bound) and `step` adding the product of the
stored block `k` with the block `j` of `x` to the block `o` of the output. `sp` holds the pointers, `sx` the
indices, which are below `nInner` (`hb`). The step gets the size test as a proof. `none` where a size does not
fit a `USize`. -/
@[specialize] def blockProductKernel [Zero R] {nOuter nInner nnz : Nat} (m n : Nat) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (step : BlockProductFit nOuter nInner nnz m n → (k j o : USize) → k.toNat < nnz → j.toNat < nInner →
      o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m }) :
    Option { y : Ks // ArrayType.size y = nOuter * m } :=
  if hfit : BlockProductFit nOuter nInner nnz m n then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    some (segmentWalkStart sp sx hx
      (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
      (fun o ho => (⟨o, ho⟩ : { o : USize // o.toNat < nOuter }))
      (fun k j hk hj o s => step hfit k j o.1 hk hj o.2 s.1 s.2)
      nOuter.toUSize nnz.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno)
      (by rw [hnx, hx]) ⟨ArrayType.replicate (nOuter * m) 0, ArrayType.size_replicate _ _⟩)
  else
    none

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]

variable [Zero R] [Add R] [Mul R]

/-- The block step of `A *ᵥ x` on the flat stores of the values (`nnz` blocks of `m * n` scalars) and of
`x` (`nInner` blocks of `n`): the block `o` of the output, at `o * m`, becomes `acc + v.matVecMul xb`,
with `acc` the block there, `v` the stored block `k` (at `k * (m * n)`) and `xb` the block `j` of `x` (at
`j * n`). The offsets per block are computed once. The kernel gives the size test (`BlockProductFit`)
and the loops give `k < nnz`, `j < nInner`, `o < nOuter` and the size of the output, so every read and
write is in range and the `USize` offsets are exact. -/
@[inline] def blockStep (m n : Nat) {nOuter nInner nnz : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hxs : ArrayType.size xs = nInner * n) :
    BlockProductFit nOuter nInner nnz m n → (k j o : USize) → k.toNat < nnz → j.toNat < nInner →
      o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  let mu := m.toUSize
  fun hfit k j o hk hj ho out hout =>
    let v : SmallTensor R h(m, n) := SmallTensor.ureadFlat vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let xb : SmallTensor R h(n) := SmallTensor.ureadFlat xs (j * nu)
      (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
      (by rw [hxs]; exact hfit.2.2.2.2.1)
    let base := o * mu
    have hbase : base.toNat + m ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.1
    let acc : SmallTensor R h(m) := SmallTensor.ureadFlat out base hbase hs
    ⟨SmallTensor.uwriteFlat out base (acc + v.matVecMul xb) hbase hs,
      (SmallTensor.size_uwriteFlat out base _ hbase hs).trans hout⟩

end Step

end CompressedLayout.Internal

end NumLean
