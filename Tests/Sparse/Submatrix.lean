/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `SparseMatrix.submatrix` by rows and by columns: the elimination of the Dirichlet
conditions of a finite element system (`eliminate` of SciLeanFEM, `Assembly/Internal/Impl/Dirichlet.lean`) with
the operations of the library and no operation of its own. The matrix `A` of the free and the fixed unknowns
(`free` and `fixed`, sorted patterns of the unknowns) gives the block `A_ff` of the free ones,
`A.submatrix free free`, and the block `A_fc` of the free rows and the fixed columns, whose product with the
values `g` of the fixed unknowns is `A.submatrix free fixed *ᵥ g`. -/

namespace NumLean.Tests.Submatrix

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {n : Nat}

section Dirichlet

variable [Zero R] [Add R] [Mul R] (A : CsrMatrix R (Fin n) (Fin n)) (free fixed : SparseVector.Pattern n)
  (g : Tensor R (Fin fixed.nnz))

/-- The block of the free unknowns. -/
def Aff : CsrMatrix R (Fin free.nnz) (Fin free.nnz) := A.submatrix free free

/-- The right-hand side `A_fc g` that the fixed unknowns contribute to the free equations. -/
def Afc : Tensor R (Fin free.nnz) := A.submatrix free fixed *ᵥ g

-- the entries of `A_ff` are the entries of `A` at the free unknowns
example (i j : Fin free.nnz) :
    (Aff A free)[(i, j)] = A[((fromFin free[i] : Fin n), (fromFin free[j] : Fin n))] :=
  SparseMatrix.Lemmas.getElem_submatrix A free free i j

-- entry `i` of `A_fc g` adds the stored entries of the row `free[i]` in the fixed columns, times `g`
example (i : Fin free.nnz) :
    (Afc A free fixed g)[i] =
      (A.submatrix free fixed).foldRow i 0 fun acc j v => acc + v * g[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow (A.submatrix free fixed) g i

-- the dense form: the entries of `toDense` of the block are the entries of `A` at the selected unknowns
example (i : Fin free.nnz) (j : Fin fixed.nnz) :
    (SparseMatrix.toDense (A.submatrix free fixed))[(i, j)] =
      (SparseMatrix.toDense A)[((fromFin free[i] : Fin n), (fromFin fixed[j] : Fin n))] :=
  SparseMatrix.Lemmas.getElem_toDense_submatrix A free fixed i j

end Dirichlet

-- the definitions are the formulas, compiled code runs the kernel
example : @SparseMatrix.submatrix = @SparseMatrix.submatrixImpl := SparseMatrix.Lemmas.submatrix_eq_submatrixImpl
example : @SparseMatrix.submatrix = @SparseMatrix.submatrixImpl := SparseMatrix.Lemmas.submatrix_eq_submatrixImpl

-- the checked form, and the CSC submatrix through `transpose`
example (A : CsrMatrix Float64 (Fin 5) (Fin 6)) {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (hr : rows.Sorted 0 k) (hrb : rows.Bounded 5) (hc : cols.Sorted 0 l) (hcb : cols.Bounded 6) :
    A.submatrix? rows cols = some (A.submatrix ⟨k, ⟨rows, hrb⟩, hr⟩ ⟨l, ⟨cols, hcb⟩, hc⟩) :=
  SparseMatrix.Lemmas.submatrix?_eq_some A rows cols hr hrb hc hcb

example (A : CsrMatrix Float64 (Fin 5) (Fin 6)) (rows : SparseVector.Pattern 5) (cols : SparseVector.Pattern 6) :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows :=
  SparseMatrix.Lemmas.transpose_submatrix A rows cols

section DenseProduct

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  (A : CsrMatrix R (Fin n) (Fin n)) (free fixed : SparseVector.Pattern n) (g : Tensor R (Fin fixed.nnz))

-- `A_fc g` is the product of the dense block with `g`
example : SparseMatrix.toDense (A.submatrix free fixed) *ᵥ g = A.submatrix free fixed *ᵥ g :=
  SparseMatrix.Lemmas.toDense_matVecMul (A.submatrix free fixed) g

end DenseProduct

section Csc

variable [Zero R] (C : CscMatrix R (Fin n) (Fin n)) (rows cols : SparseVector.Pattern n)

example (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (C.submatrix rows cols)[(i, j)] = C[((fromFin rows[i] : Fin n), (fromFin cols[j] : Fin n))] :=
  SparseMatrix.Lemmas.getElem_submatrix C rows cols i j

-- the CSC submatrix is the CSR submatrix of the transpose
example : (C.submatrix rows cols).transpose = C.transpose.submatrix cols rows :=
  SparseMatrix.Lemmas.transpose_submatrix C rows cols

example (A : CsrMatrix R (Fin n) (Fin n)) : (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows :=
  SparseMatrix.Lemmas.transpose_submatrix A rows cols

end Csc

-- rectangular matrices and product index types
example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 5)) (rows : SparseVector.Pattern 6)
    (cols : SparseVector.Pattern 5) : CsrMatrix Float64 (Fin rows.nnz) (Fin cols.nnz) :=
  A.submatrix rows cols

end NumLean.Tests.Submatrix
