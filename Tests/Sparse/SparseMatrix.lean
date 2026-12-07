/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `SparseMatrix`, by rows (`CsrMatrix`) and by columns (`CscMatrix`), and of `transpose`. The
laws are stated once for both orientations; each is tested at both. -/

namespace NumLean.Tests.SparseMatrix

/-- The row pointers of a `2 × 4` matrix with the entries `(0, 1)`, `(0, 3)` and `(1, 2)`. -/
def pointers : IndexArray 3 :=
  IndexArray.ofFn 4 (fun k => [0, 2, 3][k.1]!) (fun k => by
    have : k.1 < 3 := k.2
    interval_cases k.1 <;> decide)

def indices : IndexArray 3 :=
  IndexArray.ofFn 4 (fun k => [1, 3, 2][k.1]!) (fun k => by
    have : k.1 < 3 := k.2
    interval_cases k.1 <;> decide)

def values : Tensor Float64 (Fin 3) := Tensor.ofFn fun k => k.1.toFloat + 1

example (po : Tensor.Offsets 2 3) (im : Tensor.LookupMap 3 4)
    (h : CompressedPattern.SortedSegments po im) :
    (SparseMatrix.ofValid (o := .rows) po im values h : CsrMatrix Float64 (Fin 2) (Fin 4)).nnz = 3 := rfl

-- `mk?` accepts the tables of checked pointers and indices that are increasing in every row
example (po : Tensor.Offsets 2 3) (im : Tensor.LookupMap 3 4)
    (h : CompressedPattern.SortedSegments po im) :
    (SparseMatrix.mk? po.table im.table values : Option (CsrMatrix Float64 (Fin 2) (Fin 4))) =
      some (SparseMatrix.ofValid (o := .rows) po im values h) :=
  SparseMatrix.Lemmas.mk?_eq_some _ _ _ h

-- the entry at a pair of indices, and on a product index type
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A[i, j] = A.layout.get (toFin i) (toFin j) := rfl

example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (SparseMatrix.toDense A)[i, j] = A[i, j] := SparseMatrix.Lemmas.getElem_toDense A i j

example (A : CsrMatrix Float64 (Fin 2) (Fin 4 × Fin 5)) (i : Fin 2) (a : Fin 4) (b : Fin 5) :
    A.toSparseVector[(i, (a, b))] = A[i, (a, b)] := SparseMatrix.Lemmas.getElem_toSparseVector A i (a, b)

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    SparseVector.toDense A.toSparseVector = SparseMatrix.toDense A := SparseMatrix.Lemmas.toDense_toSparseVector A

-- `toDense` is the formula, and compiled code runs the scatter of `toSparseVector`
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    SparseMatrix.toDense A = Tensor.ofFn fun ij => A[ij.1, ij.2] := by rw [SparseMatrix.toDense]

example : @SparseMatrix.toDense = @SparseMatrix.toDenseImpl := SparseMatrix.Lemmas.toDense_eq_toDenseImpl

-- the stored entry `k` is the entry at its row and its column, read back from the dense matrix
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    A[A.rowOf k, A.colOf k] = A.values[k] :=
  SparseMatrix.Lemmas.getElem_rowOf_colOf A k

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    (SparseMatrix.toDense A)[A.rowOf k, A.colOf k] = A.values[k] :=
  SparseMatrix.Lemmas.getElem_toDense_rowOf_colOf A k

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4)
    (h : ∀ k : Fin A.nnz, (A.rowOf k, A.colOf k) ≠ (i, j)) : (SparseMatrix.toDense A)[i, j] = 0 :=
  SparseMatrix.Lemmas.getElem_toDense_of_forall_ne A i j h

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.nnz ≤ 2 * 4 := SparseMatrix.Lemmas.nnz_le A

-- the same at a real entry type
example (A : CsrMatrix Real (Fin 3) (Fin 3)) (i j : Fin 3) : (SparseMatrix.toDense A)[i, j] = A[i, j] :=
  SparseMatrix.Lemmas.getElem_toDense A i j

-- a row as a sparse vector: its entries and its dense vector
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (A.row i)[j] = A[i, j] := SparseMatrix.Lemmas.getElem_row A i j

example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4 × Fin 5)) (i : Fin 2 × Fin 3) (j : Fin 4 × Fin 5) :
    (SparseVector.toDense (A.row i))[j] = (SparseMatrix.toDense A)[i, j] :=
  SparseMatrix.Lemmas.getElem_toDense_row A i j

-- the values of a fixed pattern over `ℝ`: the dense matrices of `0`, `a • A`, `-A` and `addSamePattern`
example : SparseMatrix.toDense (0 : CsrMatrix ℝ (Fin 2) (Fin 4)) = 0 := SparseMatrix.Lemmas.toDense_zero

example (a : ℝ) (A : CsrMatrix ℝ (Fin 2) (Fin 4)) : SparseMatrix.toDense (a • A) = a • SparseMatrix.toDense A :=
  SparseMatrix.Lemmas.toDense_smul a A

example (A : CsrMatrix ℝ (Fin 2) (Fin 4)) : SparseMatrix.toDense (-A) = -SparseMatrix.toDense A := SparseMatrix.Lemmas.toDense_neg A

example (A B : CsrMatrix ℝ (Fin 2) (Fin 4)) (h : A.pattern = B.pattern) :
    SparseMatrix.toDense (A.addSamePattern B h) = SparseMatrix.toDense A + SparseMatrix.toDense B :=
  SparseMatrix.Lemmas.toDense_addSamePattern A B h

/-! ## By columns -/

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A[i, j] = A.layout.get (toFin j) (toFin i) := rfl

example (A : CscMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (SparseMatrix.toDense A)[i, j] = A[i, j] := SparseMatrix.Lemmas.getElem_toDense A i j

-- `toDense` is the formula, and compiled code runs the scatter through the stored positions
example (A : CscMatrix Float64 (Fin 2) (Fin 4)) :
    SparseMatrix.toDense A = Tensor.ofFn fun ij => A[ij.1, ij.2] := by rw [SparseMatrix.toDense]

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : SparseMatrix.toDense A = SparseMatrix.toDenseImpl A := by
  rw [SparseMatrix.Lemmas.toDense_eq_toDenseImpl]

-- the row-major position of the stored entry `k` is that of its row and its column, by rows and by columns
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    A.positions.get k = toFin (A.rowOf k, A.colOf k) := SparseMatrix.Lemmas.getElem_positions A k

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    A.positions.get k = toFin (A.rowOf k, A.colOf k) := SparseMatrix.Lemmas.getElem_positions A k

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : A.toCoo.nnz = A.nnz := rfl

-- the transpose moves no data
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.layout = A.layout := rfl
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.transpose = A := rfl
example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.transpose = A := rfl

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A.transpose[j, i] = A[i, j] := SparseMatrix.Lemmas.getElem_transpose A i j

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A.transpose[j, i] = A[i, j] := SparseMatrix.Lemmas.getElem_transpose A i j

-- for every entry type, entrywise
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (SparseMatrix.toDense A.transpose)[j, i] = (SparseMatrix.toDense A)[i, j] :=
  SparseMatrix.Lemmas.getElem_toDense_transpose A i j

-- for scalar entries, with `Tensor.transpose`
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    SparseMatrix.toDense A.transpose = (SparseMatrix.toDense A).transpose := SparseMatrix.Lemmas.toDense_transpose A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) :
    SparseMatrix.toDense A.transpose = (SparseMatrix.toDense A).transpose := SparseMatrix.Lemmas.toDense_transpose A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : A.nnz ≤ 2 * 4 := SparseMatrix.Lemmas.nnz_le A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    A[A.rowOf k, A.colOf k] = A.values[k] :=
  SparseMatrix.Lemmas.getElem_rowOf_colOf A k

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (k : Fin A.nnz) :
    (SparseMatrix.toDense A)[A.rowOf k, A.colOf k] = A.values[k] :=
  SparseMatrix.Lemmas.getElem_toDense_rowOf_colOf A k

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4)
    (h : ∀ k : Fin A.nnz, (A.rowOf k, A.colOf k) ≠ (i, j)) : (SparseMatrix.toDense A)[i, j] = 0 :=
  SparseMatrix.Lemmas.getElem_toDense_of_forall_ne A i j h

-- a column as a sparse vector: its entries and its dense vector
example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (A.col j)[i] = A[i, j] := SparseMatrix.Lemmas.getElem_col A i j

example (A : CscMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (SparseVector.toDense (A.col j))[i] = (SparseMatrix.toDense A)[i, j] :=
  SparseMatrix.Lemmas.getElem_toDense_col A i j

-- the values of a fixed pattern over `ℝ`: the dense matrices of `0`, `a • A`, `-A` and `addSamePattern`
example : SparseMatrix.toDense (0 : CscMatrix ℝ (Fin 2) (Fin 4)) = 0 := SparseMatrix.Lemmas.toDense_zero

example (a : ℝ) (A : CscMatrix ℝ (Fin 2) (Fin 4)) : SparseMatrix.toDense (a • A) = a • SparseMatrix.toDense A :=
  SparseMatrix.Lemmas.toDense_smul a A

example (A : CscMatrix ℝ (Fin 2) (Fin 4)) : SparseMatrix.toDense (-A) = -SparseMatrix.toDense A := SparseMatrix.Lemmas.toDense_neg A

example (A B : CscMatrix ℝ (Fin 2) (Fin 4)) (h : A.pattern = B.pattern) :
    SparseMatrix.toDense (A.addSamePattern B h) = SparseMatrix.toDense A + SparseMatrix.toDense B :=
  SparseMatrix.Lemmas.toDense_addSamePattern A B h

end NumLean.Tests.SparseMatrix
