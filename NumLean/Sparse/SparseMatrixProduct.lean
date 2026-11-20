module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Tensor.LinAlgLemmas
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Sparse.Internal.SparseMatrixProduct.Spec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch

/-!
# Products of a sparse matrix with scalar entries and a dense tensor

For a `CsrMatrix R I J` or a `CscMatrix R I J` with scalar entries `R` there are three products with dense
tensors, each written `*ᵥ` (`VMul`):

| | | |
|---|---|---|
| `A *ᵥ x` | `x : Tensor R J` | `Tensor R I`, entry `i` is `∑ j, A[i, j] * x[j]` (`Lemmas.getElem_matVecMul`) |
| `x *ᵥ A` | `x : Tensor R I` | `Tensor R J`, entry `j` is `∑ i, x[i] * A[i, j]` (`Lemmas.getElem_vecMatMul`) |
| `A *ᵥ B` | `B : Tensor R (J × L)` | `Tensor R (I × L)`, entry `(i, l)` is `∑ j, A[i, j] * B[j, l]` (`Lemmas.getElem_matMul`) |

The sums are over a commutative ring and are the headline laws, the first theorems of
`Sparse/SparseMatrixProductLemmas.lean`. Each product is defined as a fold over the stored entries of one
segment or one inner index of the layout (`CompressedLayout.foldSegment`, `foldInner`), with `Zero`, `Add` and
`Mul` on the entries only, and the fold fixes the order of the additions: the product over one segment
(`CsrMatrix.matVecMul`, `matMul`, `CscMatrix.vecMatMul`) adds the stored entries of the row (or column) in stored
order, the product over one inner index (`CsrMatrix.vecMatMul`, `CscMatrix.matVecMul`, `matMul`) adds them in
increasing stored position. The fold forms `Lemmas.getElem_…_eq_foldSegment`/`_eq_foldInner` state this for every
`R`, floats included, and `Lemmas.toDense_matVecMul`, `vecMatMul_toDense`, `toDense_matMul` relate the products to
the dense ones. Compiled code runs the `…Impl` of each product (`@[csimp]`), the row kernel or the scatter kernel
of `Internal/SparseMatrixProduct/`, which compute the same bits as the folds.
-/

@[expose] public section

namespace NumLean

universe v w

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

end NumLean
