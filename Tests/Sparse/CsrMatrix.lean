module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `CsrMatrix`. -/

namespace NumLean.Tests.CsrMatrix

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
    (CsrMatrix.ofValid po im values h : CsrMatrix Float64 (Fin 2) (Fin 4)).nnz = 3 := rfl

-- `mk?` accepts the tables of checked pointers and indices that are increasing in every row
example (po : Tensor.Offsets 2 3) (im : Tensor.LookupMap 3 4)
    (h : CompressedPattern.SortedSegments po im) :
    (CsrMatrix.mk? po.table im.table values : Option (CsrMatrix Float64 (Fin 2) (Fin 4))) =
      some (CsrMatrix.ofValid po im values h) :=
  CsrMatrix.Lemmas.mk?_eq_some _ _ _ h

-- the entry at a pair of indices, and on a product index type
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A[i, j] = A.layout.get (toFin i) (toFin j) := rfl

example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (CsrMatrix.toDense A)[i, j] = A[i, j] := CsrMatrix.Lemmas.getElem_toDense A i j

example (A : CsrMatrix Float64 (Fin 2) (Fin 4 × Fin 5)) (i : Fin 2) (a : Fin 4) (b : Fin 5) :
    A.toSparseVector[(i, (a, b))] = A[i, (a, b)] := CsrMatrix.Lemmas.getElem_toSparseVector A i (a, b)

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    SparseVector.toDense A.toSparseVector = CsrMatrix.toDense A := CsrMatrix.Lemmas.toDense_toSparseVector A

-- `toDense` is the formula, and compiled code runs the scatter of `toSparseVector`
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    CsrMatrix.toDense A = Tensor.ofFn fun ij => A[ij.1, ij.2] := by rw [CsrMatrix.toDense]

example : @CsrMatrix.toDense = @CsrMatrix.toDenseImpl := CsrMatrix.Lemmas.toDense_eq_toDenseImpl

-- the stored entry `k` of the row `r` is read back from the dense matrix
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (r : Fin 2) (k : Fin A.nnz)
    (h1 : A.pointers.start r ≤ k.1) (h2 : k.1 < A.pointers.finish r) :
    (CsrMatrix.toDense A)[((fromFin r : Fin 2), (fromFin (A.indices.get k) : Fin 4))] =
      A.values[k] :=
  CsrMatrix.Lemmas.getElem_toDense_index A r k h1 h2

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4)
    (h : ∀ k : Fin A.nnz, A.pointers.start (toFin i) ≤ k.1 → k.1 < A.pointers.finish (toFin i) →
      A.indices.table[k] ≠ (toFin j).1) : (CsrMatrix.toDense A)[i, j] = 0 :=
  CsrMatrix.Lemmas.getElem_toDense_of_forall_ne A i j h

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.nnz ≤ 2 * 4 := CsrMatrix.Lemmas.nnz_le A

-- the same at a real entry type
example (A : CsrMatrix Real (Fin 3) (Fin 3)) (i j : Fin 3) : (CsrMatrix.toDense A)[i, j] = A[i, j] :=
  CsrMatrix.Lemmas.getElem_toDense A i j

-- a row as a sparse vector: its entries and its dense vector
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (A.row i)[j] = A[i, j] := CsrMatrix.Lemmas.getElem_row A i j

example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4 × Fin 5)) (i : Fin 2 × Fin 3) (j : Fin 4 × Fin 5) :
    (SparseVector.toDense (A.row i))[j] = (CsrMatrix.toDense A)[i, j] :=
  CsrMatrix.Lemmas.getElem_toDense_row A i j

-- the values of a fixed pattern over `ℝ`: the dense matrices of `0`, `a • A`, `-A` and `addSamePattern`
example : CsrMatrix.toDense (0 : CsrMatrix ℝ (Fin 2) (Fin 4)) = 0 := CsrMatrix.Lemmas.toDense_zero

example (a : ℝ) (A : CsrMatrix ℝ (Fin 2) (Fin 4)) : CsrMatrix.toDense (a • A) = a • CsrMatrix.toDense A :=
  CsrMatrix.Lemmas.toDense_smul a A

example (A : CsrMatrix ℝ (Fin 2) (Fin 4)) : CsrMatrix.toDense (-A) = -CsrMatrix.toDense A := CsrMatrix.Lemmas.toDense_neg A

example (A B : CsrMatrix ℝ (Fin 2) (Fin 4)) (h : A.pattern = B.pattern) :
    CsrMatrix.toDense (A.addSamePattern B h) = CsrMatrix.toDense A + CsrMatrix.toDense B :=
  CsrMatrix.Lemmas.toDense_addSamePattern A B h

end NumLean.Tests.CsrMatrix
