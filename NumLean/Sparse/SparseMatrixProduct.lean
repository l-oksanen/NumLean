module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Tensor.LinAlgLemmas
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Sparse.Internal.SparseMatrixProduct.Spec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch
public import NumLean.Sparse.CscMatrixLemmas

/-!
# Products of a sparse matrix with scalar entries and a dense tensor

For a `CsrMatrix R I J` or a `CscMatrix R I J` with scalar entries `R` there are three products with
dense tensors (`Tensor`), each written `*ᵥ` (`VMul`):

| | | |
|---|---|---|
| `A *ᵥ x` | `A : Matrix R I J`, `x : Tensor R J` | `Tensor R I`, entry `i` is `∑ j, A[i, j] * x[j]` |
| `x *ᵥ A` | `x : Tensor R I`, `A : Matrix R I J` | `Tensor R J`, entry `j` is `∑ i, x[i] * A[i, j]` |
| `A *ᵥ B` | `A : Matrix R I J`, `B : Tensor R (J × L)` | `Tensor R (I × L)`, entry `(i, l)` is `∑ j, A[i, j] * B[j, l]` |

(`Matrix` is `CsrMatrix` or `CscMatrix`.) Every entry is a sum over the stored entries of one row or one
column, and each product is defined as that fold of the compressed layout (`CompressedLayout.foldSegment`,
`foldInner`), with `Zero`, `Add` and `Mul` on the entries only; the theorems `getElem_…` read it off. Compiled
code runs the `…Impl` of each product (`@[csimp]`): the row kernel for the products over one segment
(`CsrMatrix.matVecMul`, `CscMatrix.vecMatMul`, `Internal/SparseMatrixProduct/RowDispatch.lean`), the scatter
kernel for the products over one inner index (`CscMatrix.matVecMul`, `CsrMatrix.vecMatMul`,
`ScatterDispatch.lean`), and the same two kernels with an inner loop over a row of `B` for the products with a
dense matrix (`CsrMatrix.matMul`, `CscMatrix.matMul`, `MatrixDispatch.lean`). They compute the same bits as the
folds.

## The summation order

The fold fixes the order of the additions, so at floats these definitions are the specification of a
sequential evaluation, from `0`:

* the product that sums over the entries of one segment (`CsrMatrix.matVecMul`, `CsrMatrix.matMul`, and
  `CscMatrix.vecMatMul`) adds the stored entries of the row (or column) in stored order;
* the product that sums over the entries of one inner index (`CsrMatrix.vecMatMul`, `CscMatrix.matVecMul`
  and `CscMatrix.matMul`) adds them in increasing stored position, that is, segment by segment.

The entry laws (`getElem_matVecMul`, …) state exactly this, for every `R`, floats included. An index that
is not stored contributes nothing: the dense sum adds `0 * x[j]` there, which the fold does not.

## The order of a product

Every product puts the stored value on the left, `v * x[·]`, whatever the side of the matrix: one
multiplication order for all six, so that one row kernel (gather, multiplication and segmented sum,
fused in one pass) and one scatter kernel serve them. It differs from the dense `x[i] * A[i, j]` of
`vecMatMul` only in the order of a factor, which does not matter for a commutative scalar.

## The specification

For a commutative ring the product is the dense one on `toDense A`: `toDense A *ᵥ x = A *ᵥ x`
(`CsrMatrix.Lemmas.toDense_matVecMul`, `CsrMatrix.Lemmas.vecMatMul_toDense`, `CsrMatrix.Lemmas.toDense_matMul`, and the same
three for `CscMatrix`). The sum over `J` of the dense product is the sum over the stored entries: the
entries that are not stored are `0` and contribute `0 * x[j] = 0`.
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
order, from `0` (`Lemmas.getElem_matVecMul`). Compiled code runs `matVecMulImpl`, the row kernel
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
increasing stored position (segment by segment), from `0` (`Lemmas.getElem_vecMatMul`). Compiled code runs
`vecMatMulImpl`, the scatter kernel (`Lemmas.vecMatMul_eq_vecMatMulImpl`). -/
def vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  Tensor.ofFn fun j => A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)]

/-- The run-time body of `vecMatMul` (`Lemmas.vecMatMul_eq_vecMatMulImpl`): the scatter kernel on the layout, the
size rules and a match on each storage, then the rows in order, each scattering `v * x[i]` into a fresh output in
place, so an output entry receives its additions in that order; `x` is not copied. -/
@[inline] def vecMatMulImpl (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  (CompressedLayout.Internal.scatterProduct A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in stored order, from `0` (`Lemmas.getElem_matMul`). Compiled code runs `matMulImpl`, the row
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

/-- Entry `i` of `A *ᵥ x`: the fold over the row `i`. Exact for every `R`. -/
theorem Lemmas.getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Tensor.Lemmas.getElem_ofFn _ i

attribute [irreducible] matVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the entries of the column `j`. Exact for every `R`. -/
theorem Lemmas.getElem_vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  Tensor.Lemmas.getElem_ofFn _ j

attribute [irreducible] vecMatMul

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the row `i`. Exact for every `R`. -/
theorem Lemmas.getElem_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[(i, l)] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  Tensor.Lemmas.getElem_ofFn _ (i, l)

attribute [irreducible] matMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem Lemmas.toDense_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, Lemmas.getElem_matVecMul, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun j _ => by rw [Lemmas.getElem_toDense]; rfl

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem Lemmas.vecMatMul_toDense (x : Tensor R I) (A : CsrMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, Lemmas.getElem_vecMatMul, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun i _ => by rw [Lemmas.getElem_toDense, mul_comm]; rfl

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem Lemmas.toDense_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    rw [Tensor.Lemmas.getElem_matMul, Lemmas.getElem_matMul,
      CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => B[(j, l)])]
    exact Finset.sum_congr rfl fun j _ => by rw [Lemmas.getElem_toDense]; rfl

end Specification

end CsrMatrix

namespace CscMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in
increasing stored position (column by column), from `0` (`Lemmas.getElem_matVecMul`). Compiled code runs
`matVecMulImpl`, the scatter kernel (`Lemmas.matVecMul_eq_matVecMulImpl`). -/
def matVecMul (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Tensor.ofFn fun i => A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]

/-- The run-time body of `matVecMul` (`Lemmas.matVecMul_eq_matVecMulImpl`): the scatter kernel on the layout, the
columns in order, each scattering `v * x[j]` into a fresh output in place, so an output entry receives its
additions in that order; `x` is not copied. -/
@[inline] def matVecMulImpl (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (CompressedLayout.Internal.scatterProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in
stored order, from `0` (`Lemmas.getElem_vecMatMul`). Compiled code runs `vecMatMulImpl`, the row kernel on the
columns (`Lemmas.vecMatMul_eq_vecMatMulImpl`). -/
def vecMatMul (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  Tensor.ofFn fun j => A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)]

/-- The run-time body of `vecMatMul` (`Lemmas.vecMatMul_eq_vecMatMulImpl`): the row kernel on the layout, a column
being a segment, so the run is that of `CsrMatrix.matVecMulImpl`, with the additions of the fold. -/
@[inline] def vecMatMulImpl (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  (CompressedLayout.Internal.segmentProduct A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in increasing stored position (column by column), from `0` (`Lemmas.getElem_matMul`). Compiled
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

/-- Entry `i` of `A *ᵥ x`: the fold over the entries of the row `i`. Exact for every `R`. -/
theorem Lemmas.getElem_matVecMul (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Tensor.Lemmas.getElem_ofFn _ i

attribute [irreducible] matVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the column `j`. Exact for every `R`. -/
theorem Lemmas.getElem_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  Tensor.Lemmas.getElem_ofFn _ j

attribute [irreducible] vecMatMul

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the entries of the row `i`. Exact for every `R`. -/
theorem Lemmas.getElem_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[(i, l)] =
      A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  Tensor.Lemmas.getElem_ofFn _ (i, l)

attribute [irreducible] matMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem Lemmas.toDense_matVecMul (A : CscMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, Lemmas.getElem_matVecMul, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun j _ => by rw [Lemmas.getElem_toDense]; rfl

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem Lemmas.vecMatMul_toDense (x : Tensor R I) (A : CscMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, Lemmas.getElem_vecMatMul, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun i _ => by rw [Lemmas.getElem_toDense, mul_comm]; rfl

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem Lemmas.toDense_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    rw [Tensor.Lemmas.getElem_matMul, Lemmas.getElem_matMul,
      CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => B[(j, l)])]
    exact Finset.sum_congr rfl fun j _ => by rw [Lemmas.getElem_toDense]; rfl

end Specification

end CscMatrix

end NumLean
