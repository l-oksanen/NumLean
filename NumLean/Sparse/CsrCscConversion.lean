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
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.Compressed.CompressByInner

/-!
# CSR ↔ CSC: `transpose` and the conversions

## `transpose` moves no data

`CsrMatrix.transpose A : CscMatrix X J I` and `CscMatrix.transpose A : CsrMatrix X J I` are the same
layout read the other way: the rows of a CSR matrix are the columns of its transpose. The entries are
`A.transpose[j, i] = A[i, j]` (`getElem_transpose`), `transpose_transpose` is `rfl`, and
`getElem_toDense_transpose` holds for every `X`. `toDense_transpose` states it with
`Tensor.transpose`, which takes scalar entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`),
so it is stated for scalars (`Tensor.transposeBlocks` transposes entries with a flat representation, but the
statement stays; `ai/notes/sparse_merge_gaps.md`, "`Tensor.transpose` for entries with a flat representation").

## CSR ↔ CSC

`CsrMatrix.toCsc` and `CscMatrix.toCsr` are real conversions: the entries move into the layout of the
other index (`CompressedLayout.compressByInner`, at run time a counting sort by the other index), and
the dense matrix is kept exactly (`toDense_toCsc`, `toDense_toCsr`). `CscMatrix.ofDense x` is
`(CsrMatrix.ofDense x).toCsc`.

## `toCoo` and `ofCoo` of a CSC matrix

The positions of `CscMatrix.toCoo A` are the swapped positions of `A.transpose.toCoo`
(`toCoo_eq_transposeCoo`), so `toDense_toCoo` follows from the CSR statement, and `CscMatrix.ofCoo` is the
transpose of the CSR matrix of the swapped entries (`ofCoo_eq_transpose`).
-/

@[expose] public section

namespace NumLean

universe u v w

section Matrix

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-! ### `transpose`: the same layout, read the other way -/

namespace CsrMatrix

/-- The transpose of a CSR matrix: the CSC matrix of the same layout, no data moved. -/
def transpose (A : CsrMatrix X I J) : CscMatrix X J I := ⟨A.layout⟩

theorem getElem_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.transpose[(j, i)] = A[(i, j)] := rfl

@[simp] theorem transpose_layout (A : CsrMatrix X I J) : A.transpose.layout = A.layout := rfl

end CsrMatrix

namespace CscMatrix

/-- The transpose of a CSC matrix: the CSR matrix of the same layout, no data moved. -/
def transpose (A : CscMatrix X I J) : CsrMatrix X J I := ⟨A.layout⟩

theorem getElem_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.transpose[(j, i)] = A[(i, j)] := rfl

@[simp] theorem transpose_layout (A : CscMatrix X I J) : A.transpose.layout = A.layout := rfl

end CscMatrix

/-! ### Twice the transpose, `toCoo` through the transpose, and CSR ↔ CSC

`toCsc` and `toCsr` are real conversions, unlike `transpose` (the module docstring). -/

namespace CsrMatrix

@[simp] theorem transpose_transpose (A : CsrMatrix X I J) : A.transpose.transpose = A := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    (CscMatrix.toDense A.transpose)[(j, i)] = (toDense A)[(i, j)] := by
  rw [CscMatrix.getElem_toDense, getElem_toDense, getElem_transpose]

variable [Zero X]

/-- The same matrix in CSC layout: the entries compressed by the column index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation. -/
def toCsc (A : CsrMatrix X I J) : CscMatrix X I J := ⟨A.layout.compressByInner⟩

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsc (A : CsrMatrix X I J) : CscMatrix.toDense A.toCsc = toDense A :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CscMatrix.getElem_toDense, getElem_toDense]
    exact CompressedLayout.get_compressByInner A.layout (toFin i) (toFin j)

end CsrMatrix

namespace CscMatrix

@[simp] theorem transpose_transpose (A : CscMatrix X I J) : A.transpose.transpose = A := rfl

/-- `ofCoo` is the transpose of the CSR matrix of the entries with swapped positions. -/
theorem ofCoo_eq_transpose [Zero X] [Add X] (x : CooTensor X (I × J)) :
    ofCoo x = (CsrMatrix.ofCoo (Internal.transposeCoo x)).transpose := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    (CsrMatrix.toDense A.transpose)[(j, i)] = (toDense A)[(i, j)] := by
  rw [CsrMatrix.getElem_toDense, getElem_toDense, getElem_transpose]

/-! The positions of `toCoo A` are the swapped positions of `A.transpose.toCoo`, the entries of the
transposed CSR matrix: `toCoo_eq_transposeCoo`. So `toDense_toCoo` follows from the CSR statement. -/

/-- The COO tensor of a CSC matrix is the swap of the COO tensor of its transpose. -/
theorem toCoo_eq_transposeCoo (A : CscMatrix X I J) :
    A.toCoo = Internal.transposeCoo A.transpose.toCoo := by
  have hi : A.toCoo.indices = (Internal.transposeCoo A.transpose.toCoo).indices :=
    IndexArray.ext fun k =>
      (CompressedPattern.getElem_columnMajor_eq_swap A.pattern k).trans ((congrArg (Internal.swapPosition nJ nI) (A.pattern.getElem_toLinear k).symm).trans
        (IndexArray.getElem_map _ _ _ _ k).symm)
  show CooTensor.mk _ _ _ _ = CooTensor.mk _ _ _ _
  congr 1

section Lawful

variable [Zero X] [Add X] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each
entry to `0`, so this needs `0 + a = a`, given by the flat laws (at `Float64` a stored `-0.0` reads back
as `0.0 + -0.0 = 0.0`). It is `CsrMatrix.toDense_toCoo` of the transpose, with the positions swapped
(`Internal.getElem_toDense_transposeCoo`). -/
theorem toDense_toCoo (A : CscMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [toCoo_eq_transposeCoo, Internal.getElem_toDense_transposeCoo,
      CsrMatrix.toDense_toCoo A.transpose, getElem_toDense_transpose]

end Lawful

variable [Zero X]

/-- The same matrix in CSR layout: the entries compressed by the row index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation. -/
def toCsr (A : CscMatrix X I J) : CsrMatrix X I J := ⟨A.layout.compressByInner⟩

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsr (A : CscMatrix X I J) : CsrMatrix.toDense A.toCsr = toDense A :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CsrMatrix.getElem_toDense, getElem_toDense]
    exact CompressedLayout.get_compressByInner A.layout (toFin j) (toFin i)

/-- The CSC matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`): `CsrMatrix.ofDense x`
converted to CSC. For `Float64` the entries `-0.0` are dropped and `NaN` is kept, as in
`SparseVector.ofDense`. -/
def ofDense [BEq X] (x : Tensor X (I × J)) : CscMatrix X I J := (CsrMatrix.ofDense x).toCsc

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X (I × J)) : toDense (ofDense x) = x :=
  (CsrMatrix.toDense_toCsc _).trans (CsrMatrix.toDense_ofDense x)

end CscMatrix

end Matrix

/-! ### `toDense` of the transpose is the transpose of `toDense`

`Tensor.transpose` takes scalar entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`), so these two
statements are for a scalar entry type `R`; a matrix of blocks has `getElem_toDense_transpose` only
(`ai/notes/sparse_merge_gaps.md`, "`Tensor.transpose` for entries with a flat representation": `Tensor.transposeBlocks`
exists, the statements here are not restated with it). -/

section Scalar

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {I : Type v} {J : Type w} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CsrMatrix.toDense_transpose (A : CsrMatrix R I J) :
    CscMatrix.toDense A.transpose = (CsrMatrix.toDense A).transpose :=
  Tensor.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.getElem_transpose, CsrMatrix.getElem_toDense_transpose]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CscMatrix.toDense_transpose (A : CscMatrix R I J) :
    CsrMatrix.toDense A.transpose = (CscMatrix.toDense A).transpose :=
  Tensor.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.getElem_transpose, CscMatrix.getElem_toDense_transpose]

end Scalar

end NumLean
