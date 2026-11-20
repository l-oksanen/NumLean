module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time examples of the bridge to Mathlib (`SparseMatrixMathlib.lean`,
`SparseMatrixMathlibLemmas.lean`): every theorem of SciLeanFEM's `Assembly/Internal/Spec/CSR.lean`,
`entry_ofTriples` of `Spec/OfTriples.lean` and `eliminate_b_apply` of `Spec/Eliminate.lean`, restated for
`A : CsrMatrix ℝ (Fin n) (Fin n)` and closed by one theorem of the library or a few lines. `A.toMatrix` is
`Tensor.matrixEquiv (toDense A)`, `CSR.matVec A x` is `A *ᵥ x`, `CSR.diagonal A` is `A.diagonal`, `A.matVecLin` is
`A.matVecMulLinearMap`, `inner ℝ x y` is `Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun y`, and `CSR.ofTriples`
is `CsrMatrix.ofCoo` of a `CooTensor ℝ (Fin n × Fin n)` (the triples are in range by the index type). -/

namespace NumLean.Tests.SparseMatrixMathlib

variable {Rs : Type} [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [TensorRingOps Rs ℝ]
  [LawfulTensorRingOps Rs ℝ] {n : Nat} (A : CsrMatrix ℝ (Fin n) (Fin n))

section Csr

open CsrMatrix CsrMatrix.Lemmas

-- `toMatrix_apply`: the matrix has the entries of `A`
example (i j : Fin n) : Tensor.matrixEquiv (toDense A) i j = A[(i, j)] :=
  matrixEquiv_toDense_apply A i j

-- `toDense_real`: the dense tensor reads the matrix
example (i j : Fin n) : (toDense A)[(i, j)] = Tensor.matrixEquiv (toDense A) i j := by
  rw [matrixEquiv_toDense_apply, getElem_toDense]

-- `toMatrix_eq_sum`: a pattern has no duplicates, so the entry is the value stored in the row at that column,
-- or `0` if there is none
example (i j : Fin n) :
    Tensor.matrixEquiv (toDense A) i j =
      if h : ∃ k : Fin A.nnz, A.pattern.start i ≤ k.1 ∧ k.1 < A.pattern.stop i ∧
          A.indices[k] = (toFin j).1 then A.values[h.choose] else 0 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, k = h.choose := ⟨_, rfl⟩
    rw [← hk]
    obtain ⟨h1, h2, h3⟩ := hk ▸ h.choose_spec
    have hj : (fromFin ⟨A.indices[k], A.pattern.bounded k⟩ : Fin n) = j := by
      rw [← IndexType.fromFin_toFin j]
      congr 1
      exact Fin.ext h3
    have := getElem_toDense_index A (toFin i) k h1 h2
    rw [hj, IndexType.fromFin_toFin] at this
    rw [Tensor.Lemmas.matrixEquiv_apply]
    exact this
  · refine getElem_toDense_of_forall_ne A i j fun k h1 h2 h3 => h ⟨k, h1, h2, h3⟩

-- `diagonal_real`
example (i : Fin n) : A.diagonal[i] = Tensor.matrixEquiv (toDense A) i i := by
  rw [getElem_diagonal, matrixEquiv_toDense_apply]

-- `matVec_eq_sum`: the entry of the product is the fold over the stored entries of the row
example (x : Tensor ℝ (Fin n)) (i : Fin n) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : Fin n)] :=
  getElem_matVecMul A x i

-- `matVec_real`: the product with the matrix
example (x : Tensor ℝ (Fin n)) (i : Fin n) :
    (A *ᵥ x)[i] = ∑ j, Tensor.matrixEquiv (toDense A) i j * x[j] := by
  simp [getElem_matVecMul_eq_sum]

-- `matVecLin`, `coe_matVecLin`
example : Tensor ℝ (Fin n) →ₗ[ℝ] Tensor ℝ (Fin n) := A.matVecMulLinearMap
example : ⇑A.matVecMulLinearMap = (A *ᵥ ·) := coe_matVecMulLinearMap A

-- `inner_matVec_eq`
example (x y : Tensor ℝ (Fin n)) :
    Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ y) =
      ∑ i, ∑ j, x[i] * Tensor.matrixEquiv (toDense A) i j * y[j] := by
  simp [dotProduct_matVecMul_eq_sum]

-- `matVecLin_isSymmetric`
example (h : (Tensor.matrixEquiv (toDense A)).IsHermitian) (x y : Tensor ℝ (Fin n)) :
    Tensor.linearEquivFun (A.matVecMulLinearMap x) ⬝ᵥ Tensor.linearEquivFun y =
      Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A.matVecMulLinearMap y) :=
  dotProduct_matVecMul_comm A h x y

-- `inner_matVec_pos`
example (h : (Tensor.matrixEquiv (toDense A)).PosDef) (x : Tensor ℝ (Fin n)) (hx : x ≠ 0) :
    0 < Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ x) :=
  dotProduct_matVecMul_pos A h x hx

-- `diagonal_pos`
example (h : (Tensor.matrixEquiv (toDense A)).PosDef) (i : Fin n) : 0 < A.diagonal[i] :=
  diagonal_pos A h i

-- a symmetric `A` has a Hermitian matrix, and `IsSymmetric` is `Matrix.IsSymm`
example (h : A.IsSymmetric) : (Tensor.matrixEquiv (toDense A)).IsHermitian :=
  isHermitian_of_isSymmetric A h
example : A.IsSymmetric ↔ (Tensor.matrixEquiv (toDense A)).IsSymm := isSymmetric_iff_isSymm A

-- `entry_ofTriples`: the entry of `ofCoo` is the sum of the values at the position; no out-of-range case
example (x : CooTensor ℝ (Fin n × Fin n)) (i j : Fin n) :
    (ofCoo x : CsrMatrix ℝ (Fin n) (Fin n))[(i, j)] =
      ∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k] :=
  getElem_ofCoo x i j

-- `submatrix` at `Fin n`: `fromFin` is the identity, the maps are the order embeddings
example (rows cols : SparseVector.Pattern n) :
    Tensor.matrixEquiv (toDense (A.submatrix rows cols)) =
      (Tensor.matrixEquiv (toDense A)).submatrix rows.orderEmbedding cols.orderEmbedding := by
  rw [matrixEquiv_submatrix]
  rfl

-- `eliminate_b_apply`: entry `i` of `A_fc g`, the product of the free rows and the fixed columns with the values of
-- the fixed unknowns, is the sum of `A` at the selected unknowns times `g`
example (free fixed : SparseVector.Pattern n) (g : Tensor ℝ (Fin fixed.nnz)) (i : Fin free.nnz) :
    (A.submatrix free fixed *ᵥ g)[i] =
      ∑ j : Fin fixed.nnz, A[((fromFin free[i] : Fin n), (fromFin fixed[j] : Fin n))] * g[j] := by
  simp [getElem_matVecMul_eq_sum, getElem_submatrix]

end Csr

section Csc

open CscMatrix CscMatrix.Lemmas

variable (B : CscMatrix ℝ (Fin n) (Fin n))

example (x : Tensor ℝ (Fin n)) (i : Fin n) :
    (B *ᵥ x)[i] = ∑ j, Tensor.matrixEquiv (toDense B) i j * x[j] := by
  simp [getElem_matVecMul_eq_sum]

example (h : (Tensor.matrixEquiv (toDense B)).PosDef) (i : Fin n) : 0 < B.diagonal[i] :=
  diagonal_pos B h i

example (h : (Tensor.matrixEquiv (toDense B)).IsHermitian) (x y : Tensor ℝ (Fin n)) :
    Tensor.linearEquivFun (B.matVecMulLinearMap x) ⬝ᵥ Tensor.linearEquivFun y =
      Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (B.matVecMulLinearMap y) :=
  dotProduct_matVecMul_comm B h x y

example (x : CooTensor ℝ (Fin n × Fin n)) (i j : Fin n) :
    (ofCoo x : CscMatrix ℝ (Fin n) (Fin n))[(i, j)] =
      ∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k] :=
  getElem_ofCoo x i j

end Csc

end NumLean.Tests.SparseMatrixMathlib
