module

public import NumLean.Sparse.CsrCscConversion
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Tensor.OperationsLemmas

/-!
# CSR ↔ CSC: lemmas

The laws of `Sparse/CsrCscConversion.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`:

* `transpose` moves no data: `getElem_transpose`, `transpose_layout`, `transpose_transpose`, and for every `X`
  `getElem_toDense_transpose`. `toDense_transpose` states it with `Tensor.transpose`, which takes scalar
  entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`).
* `nnz_transpose`, `pattern_transpose`, `layout_toCsc`/`layout_toCsr`, `getElem_toCsc`/`getElem_toCsr` (the
  conversions have the entries of `A`, for every `X`) and `ofDense_eq_toCsc`.
* `toDense_toCsc` and `toDense_toCsr`: the real conversions keep the dense matrix, exactly.
* `CscMatrix.Lemmas.toCoo_eq_transpose`, `ofCoo_eq_transpose` and `toDense_toCoo`: the COO tensor of a CSC matrix
  is the `CooTensor.transpose` of that of its transpose.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix.Lemmas

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CsrMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-- The transpose has the same pattern, with the columns as the segments. -/
theorem pattern_transpose (A : CsrMatrix X I J) : A.transpose.pattern = A.pattern := rfl

/-- The CSC conversion is the layout compressed by the column index. -/
theorem layout_toCsc [Zero X] (A : CsrMatrix X I J) : A.toCsc.layout = A.layout.compressByInner :=
  rfl

/-- The CSC conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsc [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toCsc[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

theorem getElem_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.transpose[j, i] = A[i, j] := rfl

@[simp] theorem transpose_layout (A : CsrMatrix X I J) : A.transpose.layout = A.layout := rfl

@[simp] theorem transpose_transpose (A : CsrMatrix X I J) : A.transpose.transpose = A := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    (CscMatrix.toDense A.transpose)[j, i] = (toDense A)[i, j] := by
  rw [CscMatrix.Lemmas.getElem_toDense, getElem_toDense, getElem_transpose]

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsc [Zero X] (A : CsrMatrix X I J) : CscMatrix.toDense A.toCsc = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CscMatrix.Lemmas.getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CscMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-- The CSR conversion is the layout compressed by the row index. -/
theorem layout_toCsr [Zero X] (A : CscMatrix X I J) : A.toCsr.layout = A.layout.compressByInner :=
  rfl

/-- The CSR conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsr [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.toCsr[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

theorem ofDense_eq_toCsc [Zero X] [BEq X] (x : Tensor X (I × J)) :
    ofDense x = (CsrMatrix.ofDense x).toCsc := rfl

@[simp] theorem getElem_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.transpose[j, i] = A[i, j] := rfl

@[simp] theorem transpose_layout (A : CscMatrix X I J) : A.transpose.layout = A.layout := rfl

@[simp] theorem transpose_transpose (A : CscMatrix X I J) : A.transpose.transpose = A := rfl

/-- `ofCoo` is the transpose of the CSR matrix of the entries with swapped positions. -/
theorem ofCoo_eq_transpose [Zero X] [Add X] (x : CooTensor X (I × J)) :
    ofCoo x = (CsrMatrix.ofCoo x.transpose).transpose := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    (CsrMatrix.toDense A.transpose)[j, i] = (toDense A)[i, j] := by
  rw [CsrMatrix.Lemmas.getElem_toDense, getElem_toDense, getElem_transpose]

/-- The COO tensor of a CSC matrix is `CooTensor.transpose` of the COO tensor of its transpose. -/
theorem toCoo_eq_transpose (A : CscMatrix X I J) : A.toCoo = A.transpose.toCoo.transpose := rfl

section Lawful

variable [Zero X] [Add X] [RingOps K] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each entry
to `0`, so this needs `0 + a = a`, given by the flat laws; at `Float64` a stored `-0.0` reads back as
`0.0 + -0.0 = 0.0`, so the round trip is exact up to the laws only. It is `CsrMatrix.Lemmas.toDense_toCoo` of the
transpose, with the positions swapped (`CooTensor.Lemmas.getElem_toDense_transpose`). -/
theorem toDense_toCoo (A : CscMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [toCoo_eq_transpose, CooTensor.Lemmas.getElem_toDense_transpose,
      CsrMatrix.Lemmas.toDense_toCoo A.transpose, getElem_toDense_transpose]

end Lawful

section Convert

variable [Zero X]

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsr (A : CscMatrix X I J) : CsrMatrix.toDense A.toCsr = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CsrMatrix.Lemmas.getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X (I × J)) : toDense (ofDense x) = x :=
  (CsrMatrix.Lemmas.toDense_toCsc _).trans (CsrMatrix.Lemmas.toDense_ofDense x)

end Convert

end CscMatrix.Lemmas

/-! ### `toDense` of the transpose is the transpose of `toDense`

`Tensor.transpose` takes scalar entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`), so these two
statements are for a scalar entry type `R`; a matrix of blocks has `getElem_toDense_transpose` only. -/

section Scalar

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {I : Type v} {J : Type w} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CsrMatrix.Lemmas.toDense_transpose (A : CsrMatrix R I J) :
    CscMatrix.toDense A.transpose = (CsrMatrix.toDense A).transpose :=
  Tensor.Lemmas.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.Lemmas.getElem_transpose, CsrMatrix.Lemmas.getElem_toDense_transpose]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CscMatrix.Lemmas.toDense_transpose (A : CscMatrix R I J) :
    CsrMatrix.toDense A.transpose = (CscMatrix.toDense A).transpose :=
  Tensor.Lemmas.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.Lemmas.getElem_transpose, CscMatrix.Lemmas.getElem_toDense_transpose]

end Scalar

end NumLean
