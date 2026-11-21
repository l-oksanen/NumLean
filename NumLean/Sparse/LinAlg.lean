module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Tensor.LinAlgLemmas
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Index.Internal.FlatPosition
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.Ragged

/-!
# Products of sparse matrices

Products of `CsrMatrix` and `CscMatrix` with dense tensors, each written `*ᵥ` (`VMul`), in two sections:

* **Products with scalar entries.** `matVecMul`, `vecMatMul` and `matMul` of `CsrMatrix R I J` and `CscMatrix R I J`:
  `A *ᵥ x`, `x *ᵥ A` and `A *ᵥ B`.
* **Block products.** For `A : CsrMatrix R^⟦m, n⟧ I J`: `blockMatVecMul` and `blockVecMatMul`
  (`A *ᵥ x` and `x *ᵥ A` on vectors of small vectors), and `expandBlocks`, the scalar matrix of the blocks (with
  `scalarEntries`, the entries it is built from).

Each product is one call of a segmented operation of a ragged tensor on the layout read as one
(`CompressedLayout.toRagged`: the values and the pointers), with the indices as the lookup map and the dense operand
read over `Fin` (`Tensor.reindex`, no copy). A product over the segments (`CsrMatrix.matVecMul`, `matMul`,
`blockMatVecMul`, `CscMatrix.vecMatMul`) is a segmented reduction with a gathered operand
(`Tensor.Ragged.segmentGatherDot`, `segmentGatherRowsDot`, `segmentGatherBlockMatVec`); a product over the inner
indices (`CsrMatrix.vecMatMul`, `blockVecMatMul`, `CscMatrix.matVecMul`, `matMul`) is a scaled scatter-add into a
fresh zero tensor (`Tensor.Ragged.scatterAddScaled`, `scatterAddScaledRows`, `scatterAddBlockMatVec`). The products are
`@[inline]`, so that the operation is specialised in the caller and a literal block shape reaches the block loops.

The headline laws are the sums, for a commutative ring: `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul`,
`getElem_blockMatVecMul`, `getElem_blockVecMatMul`; then the folds for every scalar type, floats included
(`getElem_…_eq_foldSegment`, `…_eq_foldInner`, which fix the order of the additions). The theorems are in
`Sparse/LinAlgLemmas.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`, derived from the laws of the segmented
operations (`Tensor.Lemmas.Ragged`). The proof obligation kept here is `Lemmas.scalarEntries_lt` (the position bound
of `scalarEntries`).
-/

@[expose] public section

namespace NumLean

universe v w

/-! ## Products with scalar entries

For a `CsrMatrix R I J` or a `CscMatrix R I J` with scalar entries `R` there are three products with dense
tensors, each written `*ᵥ` (`VMul`):

| | | |
|---|---|---|
| `A *ᵥ x` | `x : Tensor R J` | `Tensor R I`, entry `i` is `∑ j, A[i, j] * x[j]` (`Lemmas.getElem_matVecMul`) |
| `x *ᵥ A` | `x : Tensor R I` | `Tensor R J`, entry `j` is `∑ i, x[i] * A[i, j]` (`Lemmas.getElem_vecMatMul`) |
| `A *ᵥ B` | `B : R^[J, L]` | `R^[I, L]`, entry `(i, l)` is `∑ j, A[i, j] * B[j, l]` (`Lemmas.getElem_matMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/LinAlgLemmas.lean`. Each product is one call of a segmented operation of the layout read as a ragged tensor
(`CompressedLayout.toRagged`), with `Zero`, `Add` and `Mul` on the entries only, and it adds in a fixed order: the
product over one segment (`CsrMatrix.matVecMul`, `matMul`, `CscMatrix.vecMatMul`, by `Tensor.Ragged.segmentGatherDot`
and `segmentGatherRowsDot`) adds the stored entries of the row (or column) in stored order, from `0`; the product over
one inner index (`CsrMatrix.vecMatMul`, `CscMatrix.matVecMul`, `matMul`, by `Tensor.Ragged.scatterAddScaled` and
`scatterAddScaledRows` into a zero tensor) adds them in increasing stored position, from `0`. The fold forms
`Lemmas.getElem_…_eq_foldSegment`/`_eq_foldInner` state this for every `R`, floats included, and
`Lemmas.toDense_matVecMul`, `vecMatMul_toDense`, `toDense_matMul` relate the products to the dense ones. The value is
the left factor of every product, `v * x[·]`.
-/

section ScalarProducts

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

namespace CsrMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in stored order, from `0`
(sum `Lemmas.getElem_matVecMul`, this order `Lemmas.getElem_matVecMul_eq_foldSegment`). It is the segmented reduction
of the layout with `x` gathered through the column indices (`Tensor.Ragged.segmentGatherDot`); `x` is read as a
`R^[nJ]` and not copied. -/
@[inline] def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (A.layout.toRagged.segmentGatherDot A.pattern.indices (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in increasing stored
position (row by row), from `0` (sum `Lemmas.getElem_vecMatMul`, this order `Lemmas.getElem_vecMatMul_eq_foldInner`).
It is the scatter-add of the values of the layout, each scaled by the entry of `x` at its row, into a zero tensor
(`Tensor.Ragged.scatterAddScaled`); `x` is not copied. -/
@[inline] def vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  (A.layout.toRagged.scatterAddScaled A.pattern.indices (x.reindex (J := Fin nI) rfl)
    (Tensor.replicate 0)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries of the row
`i`, in stored order, from `0` (sum `Lemmas.getElem_matMul`, this order `Lemmas.getElem_matMul_eq_foldSegment`). It is
the segmented reduction with the rows of `B` gathered through the column indices (`Tensor.Ragged.segmentGatherRowsDot`);
`B` is read as a `R^[nJ, nL]` and not copied. -/
@[inline] def matMul (A : CsrMatrix R I J) (B : R^[J, L]) : R^[I, L] :=
  (A.layout.toRagged.segmentGatherRowsDot A.pattern.indices (B.reindex (J := Fin nJ × Fin nL) rfl)).reindex rfl

instance : VMul (CsrMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CsrMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CsrMatrix R I J) (R^[J, L]) (R^[I, L]) := ⟨matMul⟩

attribute [irreducible] matVecMul

attribute [irreducible] vecMatMul

attribute [irreducible] matMul

end Product

end CsrMatrix

namespace CscMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in increasing stored
position (column by column), from `0` (sum `Lemmas.getElem_matVecMul`, this order
`Lemmas.getElem_matVecMul_eq_foldInner`). It is the scatter-add of the values of the layout, each scaled by the entry
of `x` at its column, into a zero tensor (`Tensor.Ragged.scatterAddScaled`); `x` is not copied. -/
@[inline] def matVecMul (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (A.layout.toRagged.scatterAddScaled A.pattern.indices (x.reindex (J := Fin nJ) rfl)
    (Tensor.replicate 0)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in stored order, from
`0` (sum `Lemmas.getElem_vecMatMul`, this order `Lemmas.getElem_vecMatMul_eq_foldSegment`). It is the segmented
reduction of the layout with `x` gathered through the row indices (`Tensor.Ragged.segmentGatherDot`), a column being a
segment; `x` is not copied. -/
@[inline] def vecMatMul (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  (A.layout.toRagged.segmentGatherDot A.pattern.indices (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries of the row
`i`, in increasing stored position (column by column), from `0` (sum `Lemmas.getElem_matMul`, this order
`Lemmas.getElem_matMul_eq_foldInner`). It is the scatter-add of the values of the layout, each scaling the row of `B`
at its column, into a zero matrix (`Tensor.Ragged.scatterAddScaledRows`); `B` is read as a `R^[nJ, nL]` and not
copied. -/
@[inline] def matMul (A : CscMatrix R I J) (B : R^[J, L]) : R^[I, L] :=
  (A.layout.toRagged.scatterAddScaledRows A.pattern.indices (B.reindex (J := Fin nJ × Fin nL) rfl)
    (Tensor.replicate 0)).reindex rfl

instance : VMul (CscMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CscMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CscMatrix R I J) (R^[J, L]) (R^[I, L]) := ⟨matMul⟩

attribute [irreducible] matVecMul

attribute [irreducible] vecMatMul

attribute [irreducible] matMul

end Product

end CscMatrix

end ScalarProducts

/-! ## Block products

A block matrix is a `CsrMatrix R^⟦m, n⟧ I J`: a sparse matrix whose stored entries are small
`m × n` matrices. There is no separate block format: a tensor of small tensors is stored flat, so the values array
has the block sparse row layout. With `A : CsrMatrix R^⟦m, n⟧ I J`:

| | | |
|---|---|---|
| `A *ᵥ x` | `x : R^⟦n⟧^[J]` | `R^⟦m⟧^[I]`, entry `i` is `∑ j, A[i, j].matVecMul x[j]` (`Lemmas.getElem_blockMatVecMul`) |
| `x *ᵥ A` | `x : R^⟦m⟧^[I]` | `R^⟦n⟧^[J]`, entry `j` is `∑ i, (SmallTensor.transpose A[i, j]).matVecMul x[i]` (`Lemmas.getElem_blockVecMatMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/LinAlgLemmas.lean`. `blockMatVecMul` is the segmented block product of the layout with the blocks of `x`
gathered through the column indices (`Tensor.Ragged.segmentGatherBlockMatVec`, the block products of a row added in
stored order from `0`), and `blockVecMatMul` the scatter-add of the transposed block products into a zero tensor
(`Tensor.Ragged.scatterAddBlockMatVec`, added in increasing stored position), with the accumulator on the left and
the stored scalar the left factor of every scalar product; they need only `Zero`, `Add` and `Mul` on the scalars. The
fold forms `Lemmas.getElem_blockMatVecMul_eq_foldSegment` and `Lemmas.getElem_blockVecMatMul_eq_foldInner` state this
for every `R`, floats included. The products are inlined so that the shape reaches the loops: call them at a literal
shape.

`A.expandBlocks : CsrMatrix R (I × Fin m) (J × Fin n)` is the scalar matrix of the blocks (`ofCoo` of
`A.scalarEntries`): its entry `((i, a), (j, b))` is the component `(a, b)` of the block `A[i, j]`
(`Lemmas.getElem_expandBlocks`), and over a commutative ring the products agree with the scalar products of
`A.expandBlocks` on the flattened vectors (`Lemmas.toDense_expandBlocks_blockMatVecMul`, …); the additions are in
different orders, so these are not facts about `Float64`.
-/

section BlockProduct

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
theorem Lemmas.scalarEntries_lt (A : CsrMatrix R^⟦m, n⟧ I J) (e : Fin (A.nnz * (m * n))) :
    (e.modNat.modNat.1 + n * (A.pattern.toLinear.indices.table[e.divNat] % nJ)) +
      (nJ * n) * (e.modNat.divNat.1 + m * (A.pattern.toLinear.indices.table[e.divNat] / nJ)) < nI * m * (nJ * n) :=
  NumLean.Internal.blockPosition_lt (A.pattern.toLinear.indices.bounded _) e.modNat.divNat.2 e.modNat.modNat.2

/-- The scalars of the blocks of `A` as a `CooTensor` over `(I × Fin m) × (J × Fin n)`, in block order: the
entry `e = k * (m * n) + a * n + b` is the component `(a, b)` of the stored block `k`, at the row-major position
of `((i, a), (j, b))`, `(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))` for the linear position `p` of the
block (`CompressedPattern.toLinear`). The values are the flat view of `A.values` (`Tensor.flat`, the block sparse
row layout), without a copy. -/
def scalarEntries (A : CsrMatrix R^⟦m, n⟧ I J) : CooTensor R ((I × Fin m) × (J × Fin n)) :=
  let p := A.pattern.toLinear.indices.table
  ⟨A.nnz * (m * n),
    ⟨IndexArray.ofFn (nI * m * (nJ * n))
      (fun e => (e.modNat.modNat.1 + n * (p[e.divNat] % nJ)) +
        (nJ * n) * (e.modNat.divNat.1 + m * (p[e.divNat] / nJ)))
      (Lemmas.scalarEntries_lt A),
    IndexArray.Lemmas.bounded_ofFn _ _ _⟩, (Tensor.flat A.values : R^[A.nnz * (m * n)])⟩

/-- The scalar matrix of the blocks of `A`: the entry `((i, a), (j, b))` is the component `(a, b)`
of the block at `(i, j)`, stored where the block is. It has no kernel of its own: it is `ofCoo` of
the scalar entries in block order (`scalarEntries`), a composition of `ofCoo`'s kernels, like
`dot` of a sparse vector. The cost is a sort of `nnz * m * n` positions, so it is meant for
specifications and tests, not for hot paths. -/
def expandBlocks [Zero R] [Add R] (A : CsrMatrix R^⟦m, n⟧ I J) :
    CsrMatrix R (I × Fin m) (J × Fin n) :=
  ofCoo A.scalarEntries

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x` of a block matrix with a vector of small vectors: entry `i` adds the small products
`v.matVecMul x[j]` over the stored blocks `v` of the row `i`, in stored order, from `0`, with the accumulator on the
left. Each block product is `SmallTensor.matVecMul`, whose sums are left-associated (`unrolledSum`), and the stored
scalar is the left factor of every scalar product, `v[a, b] * x[j][b]`, as in the products with scalar entries
(`CsrMatrix.matVecMul`). It is the segmented block product of the layout with the blocks of `x` gathered through the
column indices (`Tensor.Ragged.segmentGatherBlockMatVec`); `x` is read as a tensor of blocks over `Fin nJ` (no copy).
It is inlined into the caller, so that the shape reaches the loop: call the product at a literal shape. At a concrete
scalar and a variable shape, the code generator does not finish (`SmallTensor.matVecMul` at a concrete scalar). The sum
over all columns is `Lemmas.getElem_blockMatVecMul`, this order `Lemmas.getElem_blockMatVecMul_eq_foldSegment`. -/
@[inline] def blockMatVecMul (A : CsrMatrix R^⟦m, n⟧ I J) (x : R^⟦n⟧^[J]) : R^⟦m⟧^[I] :=
  (A.layout.toRagged.segmentGatherBlockMatVec A.pattern.indices (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds the small products `(SmallTensor.transpose v).matVecMul x[i]` over the stored
blocks `v` of the column `j`, in increasing stored position, from `0`, with the accumulator on the left. The scalar
products are `v[a, b] * x[i][a]`: the stored scalar is on the left, as in `blockMatVecMul`. It is the scatter-add of the
transposed block products, each with the block of `x` at its row, into a zero tensor
(`Tensor.Ragged.scatterAddBlockMatVec`). The zero tensor is one fill of the flat scalars (`Tensor.ofFlat` of
`Tensor.replicate 0`, `Tensor.Lemmas.getElem_ofFlat_replicate_zero`): `Tensor.replicate 0` of small tensors fills block
by block, which costs as much as the product. As for `blockMatVecMul`, it is inlined into the caller: call the product
at a literal shape. The sum over all rows is `Lemmas.getElem_blockVecMatMul`, this order
`Lemmas.getElem_blockVecMatMul_eq_foldInner`. -/
@[inline] def blockVecMatMul (x : R^⟦m⟧^[I]) (A : CsrMatrix R^⟦m, n⟧ I J) : R^⟦n⟧^[J] :=
  (A.layout.toRagged.scatterAddBlockMatVec A.pattern.indices (x.reindex (J := Fin nI) rfl)
    (Tensor.ofFlat (X := R^⟦n⟧) (I := Fin nJ) (Tensor.replicate (0 : R)))).reindex rfl

instance : VMul (CsrMatrix R^⟦m, n⟧ I J) (R^⟦n⟧^[J])
    (R^⟦m⟧^[I]) := ⟨blockMatVecMul⟩

instance : VMul (R^⟦m⟧^[I]) (CsrMatrix R^⟦m, n⟧ I J)
    (R^⟦n⟧^[J]) := ⟨blockVecMatMul⟩

attribute [irreducible] blockMatVecMul

attribute [irreducible] blockVecMatMul

end Product

end CsrMatrix

end BlockProduct

end NumLean
