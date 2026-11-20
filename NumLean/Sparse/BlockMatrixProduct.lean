module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Sparse.Internal.BlockMatrixProduct.Expand
public import NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Spec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch

/-!
# Products of a block matrix with a vector of small vectors

A block matrix is a `CsrMatrix (SmallTensor R h(m, n)) I J`: a sparse matrix whose stored entries are small
`m × n` matrices. There is no separate block format: a tensor of small tensors is stored flat, so the values array
has the block sparse row layout. With `A : CsrMatrix (SmallTensor R h(m, n)) I J`:

| | | |
|---|---|---|
| `A *ᵥ x` | `x : Tensor (SmallTensor R h(n)) J` | `Tensor (SmallTensor R h(m)) I`, entry `i` is `∑ j, A[i, j].matVecMul x[j]` (`Lemmas.getElem_blockMatVecMul`) |
| `x *ᵥ A` | `x : Tensor (SmallTensor R h(m)) I` | `Tensor (SmallTensor R h(n)) J`, entry `j` is `∑ i, (SmallTensor.transpose A[i, j]).matVecMul x[i]` (`Lemmas.getElem_blockVecMatMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/BlockMatrixProductLemmas.lean`. The definitions `blockMatVecMul` and `blockVecMatMul` are the folds over the
stored blocks, `foldSegment` for `A *ᵥ x` (the block products of a row, added in stored order from `0`) and
`foldInner` for `x *ᵥ A` (added in increasing stored position), with the accumulator on the left and the stored
scalar the left factor of every scalar product; they need only `Zero`, `Add` and `Mul` on the scalars. The fold
forms `Lemmas.getElem_blockMatVecMul_eq_foldSegment` and `Lemmas.getElem_blockVecMatMul_eq_foldInner` state this for
every `R`, floats included. Compiled code runs `blockMatVecMulImpl`, a row kernel, and `blockVecMatMulImpl`, a
scatter kernel (`@[csimp]`; `Internal/BlockMatrixProduct/`), one pass each over the stored blocks, with the same
additions in the same order. The run-time bodies are inlined so that the shape reaches the loops: call the products
at a literal shape.

`A.expandBlocks : CsrMatrix R (I × Fin m) (J × Fin n)` is the scalar matrix of the blocks (`ofCoo` of
`A.scalarEntries`): its entry `((i, a), (j, b))` is the component `(a, b)` of the block `A[i, j]`
(`Lemmas.getElem_expandBlocks`), and over a commutative ring the products agree with the scalar products of
`A.expandBlocks` on the flattened vectors (`Lemmas.toDense_expandBlocks_blockMatVecMul`, …); the additions are in
different orders, so these are not facts about `Float64`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI]
  [IndexType J nJ] {m n : Nat}

namespace CsrMatrix

/-! ### Proof obligations

The side condition of `scalarEntries`: the position of a scalar of a block is below the scalar count. -/

/-- The row-major position of `((i, a), (j, b))` in `(I × Fin m) × (J × Fin n)`, for the block at the linear
position `p = toFin j + nJ * toFin i` and `e = k * (m * n) + a * n + b`, is below `nI * m * (nJ * n)`. -/
theorem Lemmas.scalarEntries_lt (A : CsrMatrix (SmallTensor R h(m, n)) I J) (e : Fin (A.nnz * (m * n))) :
    (e.modNat.modNat.1 + n * (A.pattern.toLinear.indices[e.divNat] % nJ)) +
      (nJ * n) * (e.modNat.divNat.1 + m * (A.pattern.toLinear.indices[e.divNat] / nJ)) < nI * m * (nJ * n) :=
  NumLean.Internal.blockPosition_lt (A.pattern.toLinear.bounded _) e.modNat.divNat.2 e.modNat.modNat.2

/-- The scalars of the blocks of `A` as a `CooTensor` over `(I × Fin m) × (J × Fin n)`, in block order: the
entry `e = k * (m * n) + a * n + b` is the component `(a, b)` of the stored block `k`, at the row-major position
of `((i, a), (j, b))`, `(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))` for the linear position `p` of the
block (`CompressedPattern.toLinear`). The values are the flat view of `A.values` (`Tensor.flat`, the block sparse
row layout), without a copy. -/
def scalarEntries (A : CsrMatrix (SmallTensor R h(m, n)) I J) : CooTensor R ((I × Fin m) × (J × Fin n)) :=
  let p := A.pattern.toLinear.indices
  ⟨A.nnz * (m * n),
    IndexArray.ofFn (nI * m * (nJ * n))
      (fun e => (e.modNat.modNat.1 + n * (p[e.divNat] % nJ)) +
        (nJ * n) * (e.modNat.divNat.1 + m * (p[e.divNat] / nJ)))
      (Lemmas.scalarEntries_lt A),
    IndexArray.Lemmas.bounded_ofFn _ _ _, (Tensor.flat A.values : Tensor R (Fin (A.nnz * (m * n))))⟩

/-- The scalar matrix of the blocks of `A`: the entry `((i, a), (j, b))` is the component `(a, b)`
of the block at `(i, j)`, stored where the block is. It has no kernel of its own: it is `ofCoo` of
the scalar entries in block order (`scalarEntries`), a composition of `ofCoo`'s kernels, like
`dot` of a sparse vector. The cost is a sort of `nnz * m * n` positions, so it is meant for
specifications and tests, not for hot paths. -/
def expandBlocks [Zero R] [Add R] (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    CsrMatrix R (I × Fin m) (J × Fin n) :=
  ofCoo A.scalarEntries

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x` of a block matrix with a vector of small vectors: entry `i` adds the small
products `v.matVecMul x[j]` over the stored blocks `v` of the row `i`, in stored order
(`foldSegment`), from `0`, with the accumulator on the left. Each block product is
`SmallTensor.matVecMul`, whose sums are left-associated (`unrolledSum`), and the stored scalar is the
left factor of every scalar product, `v[a, b] * x[j][b]`, as in the products with scalar entries
(`CsrMatrix.matVecMul`). Compiled code runs `blockMatVecMulImpl` (`Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`),
the row kernel, with the same additions, so the same bits at `Float64`. The sum over all columns is
`Lemmas.getElem_blockMatVecMul`, this order `Lemmas.getElem_blockMatVecMul_eq_foldSegment`. -/
def blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)]

/-- The run-time body of `blockMatVecMul` (`Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`): the block row kernel on
the layout, the blocks of `x` gathered by column, one block product per stored block and the sum over the row, in
one pass with the accumulator in the output; `x` is read as a `Tensor _ (Fin nJ)` (no copy). It is inlined into
the caller, so that the shape reaches the loop: call the product at a literal shape. At a concrete scalar and a
variable shape, the code generator does not finish (`SmallTensor.matVecMul` at a concrete scalar). -/
@[inline] def blockMatVecMulImpl (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  (CompressedLayout.Internal.blockProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds the small products `(SmallTensor.transpose v).matVecMul x[i]`
over the stored blocks `v` of the column `j`, in increasing stored position (`foldInner`), from `0`,
with the accumulator on the left. The scalar products are `v[a, b] * x[i][a]`: the stored scalar is
on the left, as in `blockMatVecMul`. Compiled code runs `blockVecMatMulImpl`
(`Lemmas.blockVecMatMul_eq_blockVecMatMulImpl`), the scatter kernel. The sum over all rows is
`Lemmas.getElem_blockVecMatMul`, this order `Lemmas.getElem_blockVecMatMul_eq_foldInner`. -/
def blockVecMatMul (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  Tensor.ofFn fun j => A.layout.foldInner (toFin j) 0 fun acc i v =>
    acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)]

/-- The run-time body of `blockVecMatMul` (`Lemmas.blockVecMatMul_eq_blockVecMatMulImpl`): the block scatter kernel
on the layout; for the rows in order, the block `x[i]` read once, and each stored block `v` of the row adding
`(SmallTensor.transpose v).matVecMul x[i]` in place to the output block of its column, so an output block receives
its additions in increasing stored position, from `0`, the order of `foldInner`. As for `blockMatVecMulImpl`, it is
inlined into the caller: call the product at a literal shape. -/
@[inline] def blockVecMatMulImpl (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  (CompressedLayout.Internal.blockScatter A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-! ### Proof obligations

The block kernels compute the folds. -/

/-- Compiled code runs `blockMatVecMul` as `blockMatVecMulImpl`. -/
@[csimp] theorem Lemmas.blockMatVecMul_eq_blockMatVecMulImpl : @blockMatVecMul = @blockMatVecMulImpl := by
  funext R Rs _ Ks _ _ I J nI nJ _ _ m n _ _ _ A x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [blockMatVecMul, blockMatVecMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_blockProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `blockVecMatMul` as `blockVecMatMulImpl`. -/
@[csimp] theorem Lemmas.blockVecMatMul_eq_blockVecMatMulImpl : @blockVecMatMul = @blockVecMatMulImpl := by
  funext R Rs _ Ks _ _ I J nI nJ _ _ m n _ _ _ x A
  refine Tensor.Lemmas.ext fun j => ?_
  rw [blockVecMatMul, blockVecMatMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_blockScatter]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

instance : VMul (CsrMatrix (SmallTensor R h(m, n)) I J) (Tensor (SmallTensor R h(n)) J)
    (Tensor (SmallTensor R h(m)) I) := ⟨blockMatVecMul⟩

instance : VMul (Tensor (SmallTensor R h(m)) I) (CsrMatrix (SmallTensor R h(m, n)) I J)
    (Tensor (SmallTensor R h(n)) J) := ⟨blockVecMatMul⟩

attribute [irreducible] blockMatVecMul

attribute [irreducible] blockVecMatMul

end Product

end CsrMatrix

end NumLean
