module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Tensor.LinAlgLemmas
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Index.Internal.FlatPosition
public import NumLean.SmallTensor.Convert
public import NumLean.Sparse.Internal.SparseMatrixProduct.Spec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.Spec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch

/-!
# Products of sparse matrices

Products of `CsrMatrix` and `CscMatrix` with dense tensors, each written `*ᵥ` (`VMul`), in two sections:

* **Products with scalar entries.** `matVecMul`, `vecMatMul` and `matMul` of `CsrMatrix R I J` and `CscMatrix R I J`:
  `A *ᵥ x`, `x *ᵥ A` and `A *ᵥ B`, folds over the stored entries of one segment or one inner index of the layout.
* **Block products.** For `A : CsrMatrix (SmallTensor R h(m, n)) I J`: `blockMatVecMul` and `blockVecMatMul`
  (`A *ᵥ x` and `x *ᵥ A` on vectors of small vectors), and `expandBlocks`, the scalar matrix of the blocks (with
  `scalarEntries`, the entries it is built from).

The headline laws are the sums, for a commutative ring: `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul`,
`getElem_blockMatVecMul`, `getElem_blockVecMatMul`; then the folds for every scalar type, floats included
(`getElem_…_eq_foldSegment`, `…_eq_foldInner`, which fix the order of the additions). The theorems are in
`Sparse/LinAlgLemmas.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`. The `@[csimp]` lemmas that make compiled
code run the `…Impl` (the row and scatter kernels of `Internal/SparseMatrixProduct/` and
`Internal/BlockMatrixProduct/`) stay here, in the `Proof obligations` blocks after the definitions.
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
| `A *ᵥ B` | `B : Tensor R (J × L)` | `Tensor R (I × L)`, entry `(i, l)` is `∑ j, A[i, j] * B[j, l]` (`Lemmas.getElem_matMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/LinAlgLemmas.lean`. Each product is defined as a fold over the stored entries of one
segment or one inner index of the layout (`CompressedLayout.foldSegment`, `foldInner`), with `Zero`, `Add` and
`Mul` on the entries only, and the fold fixes the order of the additions: the product over one segment
(`CsrMatrix.matVecMul`, `matMul`, `CscMatrix.vecMatMul`) adds the stored entries of the row (or column) in stored
order, the product over one inner index (`CsrMatrix.vecMatMul`, `CscMatrix.matVecMul`, `matMul`) adds them in
increasing stored position. The fold forms `Lemmas.getElem_…_eq_foldSegment`/`_eq_foldInner` state this for every
`R`, floats included, and `Lemmas.toDense_matVecMul`, `vecMatMul_toDense`, `toDense_matMul` relate the products to
the dense ones. Compiled code runs the `…Impl` of each product (`@[csimp]`), the row kernel or the scatter kernel
of `Internal/SparseMatrixProduct/`, which compute the same bits as the folds.
-/

section ScalarProducts

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

namespace CsrMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in stored
order, from `0` (sum `Lemmas.getElem_matVecMul`, this order `Lemmas.getElem_matVecMul_eq_foldSegment`). Compiled code runs `matVecMulImpl`, the row kernel
(`Lemmas.matVecMul_eq_matVecMulImpl`). -/
def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]

/-- The run-time body of `matVecMul` (`Lemmas.matVecMul_eq_matVecMulImpl`): the row kernel on the layout, the size
rules of the pointers and of the indices and a match on each storage, then one pass over the pointers that
gathers `x`, multiplies and sums in a loop per segment, with the additions of the fold; `x` is read as a
`Tensor R (Fin nJ)` and not copied. -/
@[inline] def matVecMulImpl (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (CompressedLayout.Internal.segmentProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in
increasing stored position (segment by segment), from `0` (sum `Lemmas.getElem_vecMatMul`, this order `Lemmas.getElem_vecMatMul_eq_foldInner`). Compiled code runs
`vecMatMulImpl`, the scatter kernel (`Lemmas.vecMatMul_eq_vecMatMulImpl`). -/
def vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  Tensor.ofFn fun j => A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)]

/-- The run-time body of `vecMatMul` (`Lemmas.vecMatMul_eq_vecMatMulImpl`): the scatter kernel on the layout, the
size rules and a match on each storage, then the rows in order, each scattering `v * x[i]` into a fresh output in
place, so an output entry receives its additions in that order; `x` is not copied. -/
@[inline] def vecMatMulImpl (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  (CompressedLayout.Internal.scatterProduct A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in stored order, from `0` (sum `Lemmas.getElem_matMul`, this order `Lemmas.getElem_matMul_eq_foldSegment`). Compiled code runs `matMulImpl`, the row
kernel with a loop over the columns of `B` (`Lemmas.matMul_eq_matMulImpl`). -/
def matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  Tensor.ofFn fun il =>
    A.layout.foldSegment (toFin il.1) 0 fun acc j v => acc + v * B[(fromFin j : J), il.2]

/-- The run-time body of `matMul` (`Lemmas.matMul_eq_matMulImpl`): the row kernel with a loop over the columns of
`B`, the size rules and a match on each storage, then one pass over the pointers, each stored entry adding
`v * B[j, ·]` to a row of the output in place; `B` is read as a `Tensor R (Fin (nJ * nL))` and not copied. -/
@[inline] def matMulImpl (A : CsrMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  (CompressedLayout.Internal.rowMatrix A.layout (B.reindex (J := Fin (nJ * nL)) rfl)).reindex rfl

/-! ### Proof obligations

The kernels compute the folds. -/

/-- Compiled code runs `matVecMul` as `matVecMulImpl`. -/
@[csimp] theorem Lemmas.matVecMul_eq_matVecMulImpl : @matVecMul = @matVecMulImpl := by
  funext R Rs _ _ I J nI nJ _ _ _ _ _ A x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [matVecMul, matVecMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_segmentProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `vecMatMul` as `vecMatMulImpl`. -/
@[csimp] theorem Lemmas.vecMatMul_eq_vecMatMulImpl : @vecMatMul = @vecMatMulImpl := by
  funext R Rs _ _ I J nI nJ _ _ _ _ _ x A
  refine Tensor.Lemmas.ext fun j => ?_
  rw [vecMatMul, vecMatMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_scatterProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `matMul` as `matMulImpl`. -/
@[csimp] theorem Lemmas.matMul_eq_matMulImpl : @matMul = @matMulImpl := by
  funext R Rs _ _ I J L nI nJ nL _ _ _ _ _ _ A B
  refine Tensor.Lemmas.ext fun il => ?_
  obtain ⟨i, l⟩ := il
  rw [matMul, matMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    IndexType.toFin_pair i l, CompressedLayout.Internal.getElem_rowMatrix]
  congr 1
  funext acc j v
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  have e : (⟨j.1 * nL + (toFin l).1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 (toFin l).2⟩ :
      Fin (nJ * nL)) = toFin ((fromFin j : J), l) := by
    rw [IndexType.toFin_pair]
    simp only [IndexType.toFin_fromFin]
  rw [e, IndexType.fromFin_toFin]

instance : VMul (CsrMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CsrMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CsrMatrix R I J) (Tensor R (J × L)) (Tensor R (I × L)) := ⟨matMul⟩

attribute [irreducible] matVecMul

attribute [irreducible] vecMatMul

attribute [irreducible] matMul

end Product

end CsrMatrix

namespace CscMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in
increasing stored position (column by column), from `0` (sum `Lemmas.getElem_matVecMul`, this order `Lemmas.getElem_matVecMul_eq_foldInner`). Compiled code runs
`matVecMulImpl`, the scatter kernel (`Lemmas.matVecMul_eq_matVecMulImpl`). -/
def matVecMul (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Tensor.ofFn fun i => A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]

/-- The run-time body of `matVecMul` (`Lemmas.matVecMul_eq_matVecMulImpl`): the scatter kernel on the layout, the
columns in order, each scattering `v * x[j]` into a fresh output in place, so an output entry receives its
additions in that order; `x` is not copied. -/
@[inline] def matVecMulImpl (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (CompressedLayout.Internal.scatterProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in
stored order, from `0` (sum `Lemmas.getElem_vecMatMul`, this order `Lemmas.getElem_vecMatMul_eq_foldSegment`). Compiled code runs `vecMatMulImpl`, the row kernel on the
columns (`Lemmas.vecMatMul_eq_vecMatMulImpl`). -/
def vecMatMul (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  Tensor.ofFn fun j => A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)]

/-- The run-time body of `vecMatMul` (`Lemmas.vecMatMul_eq_vecMatMulImpl`): the row kernel on the layout, a column
being a segment, so the run is that of `CsrMatrix.matVecMulImpl`, with the additions of the fold. -/
@[inline] def vecMatMulImpl (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  (CompressedLayout.Internal.segmentProduct A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in increasing stored position (column by column), from `0` (sum `Lemmas.getElem_matMul`, this order `Lemmas.getElem_matMul_eq_foldInner`). Compiled
code runs `matMulImpl`, the scatter kernel with a loop over the columns of `B` (`Lemmas.matMul_eq_matMulImpl`). -/
def matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  Tensor.ofFn fun il =>
    A.layout.foldInner (toFin il.1) 0 fun acc j v => acc + v * B[(fromFin j : J), il.2]

/-- The run-time body of `matMul` (`Lemmas.matMul_eq_matMulImpl`): the scatter kernel with a loop over the columns
of `B`, the columns of `A` in order, each adding `v * B[j, ·]` to the row of its stored index in a fresh output in
place; `B` is not copied. -/
@[inline] def matMulImpl (A : CscMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  (CompressedLayout.Internal.scatterMatrix A.layout (B.reindex (J := Fin (nJ * nL)) rfl)).reindex rfl

/-! ### Proof obligations

The kernels compute the folds. -/

/-- Compiled code runs `matVecMul` as `matVecMulImpl`. -/
@[csimp] theorem Lemmas.matVecMul_eq_matVecMulImpl : @matVecMul = @matVecMulImpl := by
  funext R Rs _ _ I J nI nJ _ _ _ _ _ A x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [matVecMul, matVecMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_scatterProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `vecMatMul` as `vecMatMulImpl`. -/
@[csimp] theorem Lemmas.vecMatMul_eq_vecMatMulImpl : @vecMatMul = @vecMatMulImpl := by
  funext R Rs _ _ I J nI nJ _ _ _ _ _ x A
  refine Tensor.Lemmas.ext fun j => ?_
  rw [vecMatMul, vecMatMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_segmentProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `matMul` as `matMulImpl`. -/
@[csimp] theorem Lemmas.matMul_eq_matMulImpl : @matMul = @matMulImpl := by
  funext R Rs _ _ I J L nI nJ nL _ _ _ _ _ _ A B
  refine Tensor.Lemmas.ext fun il => ?_
  obtain ⟨i, l⟩ := il
  rw [matMul, matMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    IndexType.toFin_pair i l, CompressedLayout.Internal.getElem_scatterMatrix]
  congr 1
  funext acc j v
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  have e : (⟨j.1 * nL + (toFin l).1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 (toFin l).2⟩ :
      Fin (nJ * nL)) = toFin ((fromFin j : J), l) := by
    rw [IndexType.toFin_pair]
    simp only [IndexType.toFin_fromFin]
  rw [e, IndexType.fromFin_toFin]

instance : VMul (CscMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CscMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CscMatrix R I J) (Tensor R (J × L)) (Tensor R (I × L)) := ⟨matMul⟩

attribute [irreducible] matVecMul

attribute [irreducible] vecMatMul

attribute [irreducible] matMul

end Product

end CscMatrix

end ScalarProducts

/-! ## Block products

A block matrix is a `CsrMatrix (SmallTensor R h(m, n)) I J`: a sparse matrix whose stored entries are small
`m × n` matrices. There is no separate block format: a tensor of small tensors is stored flat, so the values array
has the block sparse row layout. With `A : CsrMatrix (SmallTensor R h(m, n)) I J`:

| | | |
|---|---|---|
| `A *ᵥ x` | `x : Tensor (SmallTensor R h(n)) J` | `Tensor (SmallTensor R h(m)) I`, entry `i` is `∑ j, A[i, j].matVecMul x[j]` (`Lemmas.getElem_blockMatVecMul`) |
| `x *ᵥ A` | `x : Tensor (SmallTensor R h(m)) I` | `Tensor (SmallTensor R h(n)) J`, entry `j` is `∑ i, (SmallTensor.transpose A[i, j]).matVecMul x[i]` (`Lemmas.getElem_blockVecMatMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/LinAlgLemmas.lean`. The definitions `blockMatVecMul` and `blockVecMatMul` are the folds over the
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

end BlockProduct

end NumLean
