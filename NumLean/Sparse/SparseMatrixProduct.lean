module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Sparse.Internal.SparseMatrixProduct.Spec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch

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
column, a fold of the compressed layout (`CompressedLayout.foldSegment`, `foldInner`), and the products need
only `Zero`, `Add` and `Mul` on the entries. The definitions are the code that runs; the theorems `getElem_…`
are their meaning.
`CsrMatrix.matVecMul` and `CscMatrix.vecMatMul`, the products over the entries of one segment, are one line
each, a call of the row kernel (`Internal/SparseMatrixProduct/RowDispatch.lean`, kernel in `Internal/SparseMatrixProduct/Kernels.lean`,
specification in `Internal/SparseMatrixProduct/KernelsSpec.lean`) with the additions of the fold. `CscMatrix.matVecMul` and
`CsrMatrix.vecMatMul`, the products over the entries of one inner index, are one line each as well, a call of
the scatter kernel (`Internal/SparseMatrixProduct/ScatterDispatch.lean`, kernel in `Internal/SparseMatrixProduct/ScatterKernels.lean`, specification in
`Internal/SparseMatrixProduct/ScatterKernelsSpec.lean`). The two products with a dense matrix, `CsrMatrix.matMul` and
`CscMatrix.matMul`, are one line each too: the same two kernels with an inner loop over the entries of a row
of `B` (`Internal/SparseMatrixProduct/MatrixDispatch.lean`, kernels in `Internal/SparseMatrixProduct/MatrixKernels.lean`, specification in `Internal/SparseMatrixProduct/MatrixKernelsSpec.lean`).
Each of the six runs its kernel, and its meaning is the theorem `getElem_…`.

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
(`CsrMatrix.toDense_matVecMul`, `CsrMatrix.vecMatMul_toDense`, `CsrMatrix.toDense_matMul`, and the same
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
order, from `0` (`getElem_matVecMul`). It runs the row kernel (`Internal.matVecMul`): the size rules of the
pointers and of the indices and a match on each storage, then one pass over the pointers that gathers `x`,
multiplies and sums in a loop per segment, with the additions of the fold; `x` is not copied. -/
@[inline] def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Internal.matVecMul A x

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in
increasing stored position (segment by segment), from `0` (`getElem_vecMatMul`). It runs the scatter kernel
(`Internal.vecMatMul`): the size rules of the pointers and of the indices and a match on each storage, then
the rows in order, each scattering `v * x[i]` into a fresh output in place, so an output entry receives its
additions in that order; `x` is not copied. -/
@[inline] def vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) : Tensor R J :=
  Internal.vecMatMul x A

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in stored order, from `0` (`getElem_matMul`). It runs the row kernel with a loop over the
columns of `B` (`Internal.matMul`): the size rules of the pointers and of the indices and a match on each
storage, then one pass over the pointers, each stored entry adding `v * B[j, ·]` to a row of the output in
place; `B` is not copied. -/
@[inline] def matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  Internal.matMul A B

instance : VMul (CsrMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CsrMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CsrMatrix R I J) (Tensor R (J × L)) (Tensor R (I × L)) := ⟨matMul⟩

/-- Entry `i` of `A *ᵥ x`: the fold over the row `i`. Exact for every `R`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Internal.getElem_matVecMul A x i

attribute [irreducible] matVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the entries of the column `j`. Exact for every `R`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  Internal.getElem_vecMatMul x A j

attribute [irreducible] vecMatMul

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the row `i`. Exact for every `R`. -/
theorem getElem_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[(i, l)] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  Internal.getElem_matMul A B i l

attribute [irreducible] matMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.ext fun i => by
    rw [Tensor.getElem_matVecMul, getElem_matVecMul, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]; rfl

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CsrMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.ext fun j => by
    rw [Tensor.getElem_vecMatMul, getElem_vecMatMul, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense, mul_comm]; rfl

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.ext fun (i, l) => by
    rw [Tensor.getElem_matMul, getElem_matMul,
      CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => B[(j, l)])]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]; rfl

end Specification

end CsrMatrix

namespace CscMatrix

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in
increasing stored position (column by column), from `0` (`getElem_matVecMul`). It runs the scatter kernel
(`Internal.matVecMul`): the columns in order, each scattering `v * x[j]` into a fresh output in place, so an
output entry receives its additions in that order; `x` is not copied. -/
@[inline] def matVecMul (A : CscMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Internal.matVecMul A x

/-- The product `x *ᵥ A`: entry `j` adds `v * x[i]` over the stored entries of the column `j`, in
stored order, from `0` (`getElem_vecMatMul`). It runs the row kernel on the columns (`Internal.vecMatMul`):
a column is a segment, so the run is that of `CsrMatrix.matVecMul`, with the additions of the fold. -/
@[inline] def vecMatMul (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  Internal.vecMatMul x A

/-- The product `A *ᵥ B` with a dense matrix: entry `(i, l)` adds `v * B[j, l]` over the stored entries
of the row `i`, in increasing stored position (column by column), from `0` (`getElem_matMul`). It runs the
scatter kernel with a loop over the columns of `B` (`Internal.matMul`): the columns in order, each adding
`v * B[j, ·]` to the row of its stored index in a fresh output in place; `B` is not copied. -/
@[inline] def matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  Internal.matMul A B

instance : VMul (CscMatrix R I J) (Tensor R J) (Tensor R I) := ⟨matVecMul⟩
instance : VMul (Tensor R I) (CscMatrix R I J) (Tensor R J) := ⟨vecMatMul⟩
instance : VMul (CscMatrix R I J) (Tensor R (J × L)) (Tensor R (I × L)) := ⟨matMul⟩

/-- Entry `i` of `A *ᵥ x`: the fold over the entries of the row `i`. Exact for every `R`. -/
theorem getElem_matVecMul (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Internal.getElem_matVecMul A x i

attribute [irreducible] matVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the column `j`. Exact for every `R`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  Internal.getElem_vecMatMul x A j

attribute [irreducible] vecMatMul

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the entries of the row `i`. Exact for every `R`. -/
theorem getElem_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[(i, l)] =
      A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  Internal.getElem_matMul A B i l

attribute [irreducible] matMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CscMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.ext fun i => by
    rw [Tensor.getElem_matVecMul, getElem_matVecMul, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]; rfl

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CscMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.ext fun j => by
    rw [Tensor.getElem_vecMatMul, getElem_vecMatMul, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense, mul_comm]; rfl

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.ext fun (i, l) => by
    rw [Tensor.getElem_matMul, getElem_matMul,
      CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => B[(j, l)])]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]; rfl

end Specification

end CscMatrix

end NumLean
