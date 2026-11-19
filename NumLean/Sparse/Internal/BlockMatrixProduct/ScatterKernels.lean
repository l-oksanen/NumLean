module

public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels

/-!
# The column kernel of the block product: a scaled block scatter-add, row by row

`x *ᵥ A` for `x : Tensor (SmallTensor R h(m)) I` and `A : CsrMatrix (SmallTensor R h(m, n)) I J` sums over the stored
blocks of one column, which a CSR matrix does not store together. As for the products with scalar entries
(`Internal/SparseMatrixProduct/ScatterKernels.lean`), it is a scatter-add. The output, `nInner` blocks of
`n` scalars, starts at `0`. For the rows `o` in increasing order, the block `xo = x[o]` is read once, then
for the stored positions `k` of the row, in order, the output block at `idx[k] * n` is updated in place:
`out := out + (SmallTensor.transpose v).matVecMul xo`, with `v` the stored block `k` and the accumulator on the
left. An output block so receives its additions in increasing stored position, from `0`: the order of
`CompressedLayout.foldInner`, so at `Float64` the kernel gives the bits of the formula
(`blockScatterFormula`, `ScatterDispatch.lean`). Two rows that store the same column add into the same output block one after the
other.

## Structure

As the row kernel of the block product (`Kernels.lean`):

* the loops are the segment walk (`CompressedPattern.Internal.segmentWalk`,
  `Tensor/Internal/Compressed/SegmentLoop.lean`): the rows, the pointers in an `[IndexInteger ι]` store, the
  end of each row clamped to `nnz`, the block `x[o]` loaded once per row (`load`, `blockScatterLoad`), and the
  stored positions of a row, the output threaded through them (written in place: it is fresh, so exclusive);
* `blockScatterKernel`: over `[IndexInteger ι] [IndexInteger κ]`, the fresh output of zeros, `none` where a
  size does not fit a `USize` (`BlockProductFit` of the row kernel, with `nOuter * m` the scalars of `x`
  and `nInner * n` those of the output).

What it computes is `ScatterKernelsSpec.lean`, and its dispatch on the storages of a layout is
`ScatterDispatch.lean`.

The shape reaches the loops as in the row kernel. The loops take the load of `x[o]` and the block step
`(k, j, xo, out) ↦ out'` as function arguments, which the specialiser compiles into them, and
`blockScatter` (`ScatterDispatch.lean`) and the tier-1 `blockVecMatMul` are `@[inline]`. At a call with a literal shape the
step is straight-line scalar code at a covered shape (`SmallTensor.ureadFlat`, `transpose` and
`matVecMul`, `SmallTensor.uwriteFlat`). `x[o]` is passed from the row loop to the inner loop as a small tensor: one
small tensor per row, none per stored block.

## The reads and writes

The step reads the values and the output, and writes the output, and `load` (`blockScatterLoad`) reads `x`,
all with the proof of their bounds, as in the row kernel: the size test (`BlockProductFit`) reaches them as a
proof argument, and the loops give `k < nnz` (the row ends are clamped), `j < nInner` (the bound `hb` of the
indices), `o < nOuter` (the loop test) and the size of the output. The step returns the output with its
size. The component law of the step is `get_blockScatterStep` (`StepSpec.lean`). No access is
checked per element and the body never panics. The bound of the indices is the hypothesis `hb` of the kernel;
the dispatch derives it from the `Bounded` field of the pattern through the link of the store.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

section Loops

variable {R Ks X : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The output of the transposed block product, `nInner` blocks of `n` scalars: the segment walk
(`segmentWalkStart`) from a fresh output of zeros, `load o` the block of `x` of the row `o` and `step` adding
the product of the transposed stored block `k` with it to the block `j` of the output. `sp` holds the
pointers, `sx` the indices, which are below `nInner` (`hb`). The load and the step get the size test as a
proof. `none` where a size does not fit a `USize` (`BlockProductFit`). -/
@[specialize] def blockScatterKernel [Zero R] {nOuter nInner nnz : Nat} (m n : Nat) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (load : BlockProductFit nOuter nInner nnz m n → (o : USize) → o.toNat < nOuter → X)
    (step : BlockProductFit nOuter nInner nnz m n → (k j : USize) → k.toNat < nnz → j.toNat < nInner →
      X → (out : Ks) → ArrayType.size out = nInner * n → { y : Ks // ArrayType.size y = nInner * n }) :
    Option { y : Ks // ArrayType.size y = nInner * n } :=
  if hfit : BlockProductFit nOuter nInner nnz m n then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    some (segmentWalkStart sp sx hx
      (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
      (load hfit) (fun k j hk hj xo s => step hfit k j hk hj xo s.1 s.2)
      nOuter.toUSize nnz.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno)
      (by rw [hnx, hx]) ⟨ArrayType.replicate (nInner * n) 0, ArrayType.size_replicate _ _⟩)
  else
    none

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- The block step of `x *ᵥ A` on the flat store of the values (`nnz` blocks of `m * n` scalars): the
block `j` of the output, at `j * n`, becomes `acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the
block there and `v` the stored block `k` (at `k * (m * n)`). The offsets per block are computed once. The
kernel gives the size test (`BlockProductFit`) and the loops give `k < nnz`, `j < nInner` and the size of
the output, so every read and write is in range and the `USize` offsets are exact. -/
@[inline] def blockScatterStep (m n : Nat) {nOuter nInner nnz : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) :
    BlockProductFit nOuter nInner nnz m n → (k j : USize) → k.toNat < nnz → j.toNat < nInner →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  fun hfit k j hk hj xo out hout =>
    let v : SmallTensor R h(m, n) := SmallTensor.ureadFlat vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let base := j * nu
    have hbase : base.toNat + n ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.2.1
    let acc : SmallTensor R h(n) := SmallTensor.ureadFlat out base hbase hs
    ⟨SmallTensor.uwriteFlat out base (acc + (SmallTensor.transpose v).matVecMul xo) hbase hs,
      (SmallTensor.size_uwriteFlat out base _ hbase hs).trans hout⟩

/-- The load of the scatter kernel: the block `o` of `x` (`nOuter` blocks of `m` scalars), at `o * m`. The
kernel gives the size test and the loop gives `o < nOuter`. -/
@[inline] def blockScatterLoad (m n : Nat) {nOuter nInner nnz : Nat} (xs : Ks)
    (hxs : ArrayType.size xs = nOuter * m) :
    BlockProductFit nOuter nInner nnz m n → (o : USize) → o.toNat < nOuter → SmallTensor R h(m) :=
  let mu := m.toUSize
  fun hfit o ho => SmallTensor.ureadFlat xs (o * mu)
    (by rw [hxs]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
    (by rw [hxs]; exact hfit.2.2.2.1)

end Step

end CompressedLayout.Internal

end NumLean
