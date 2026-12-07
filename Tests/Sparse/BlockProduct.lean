/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of the products of a block matrix `CsrMatrix (SmallTensor R h(m, n)) I J` with vectors of
small vectors (`NumLean/Sparse/LinAlg.lean`): `A *ᵥ x` and `x *ᵥ A` elaborate to the block result
types, and are the block products, not the products with scalar entries of `LinAlg.lean`
(the instance chosen is that of `blockMatVecMul`, `blockVecMatMul`: the equations are `rfl`). -/

namespace NumLean.Tests.BlockProduct

section Square

variable (A : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin 2) (Fin 4))
  (x : Tensor (SmallTensor Float64 h(3)) (Fin 4)) (y : Tensor (SmallTensor Float64 h(3)) (Fin 2))

-- propositions, so that the products are elaborated and not compiled
example : (A *ᵥ x : Tensor (SmallTensor Float64 h(3)) (Fin 2)) = SparseMatrix.blockMatVecMul A x := rfl
example : (y *ᵥ A : Tensor (SmallTensor Float64 h(3)) (Fin 4)) = SparseMatrix.blockVecMatMul y A := rfl

example (i : Fin 2) :
    (A *ᵥ x)[i] = A.foldRow i 0
      fun acc j v => acc + v.matVecMul x[j] :=
  SparseMatrix.Lemmas.getElem_blockMatVecMul_eq_foldRow A x i

example (j : Fin 4) :
    (y *ᵥ A)[j] = A.foldCol j 0
      fun acc i v => acc + (SmallTensor.transpose v).matVecMul y[i] :=
  SparseMatrix.Lemmas.getElem_blockVecMatMul_eq_foldCol y A j

-- the sums over a commutative ring, the headline laws
example (B : CsrMatrix (SmallTensor ℝ h(3, 3)) (Fin 2) (Fin 4)) (u : Tensor (SmallTensor ℝ h(3)) (Fin 4))
    (i : Fin 2) : (B *ᵥ u)[i] = ∑ j : Fin 4, (B[i, j]).matVecMul u[j] :=
  SparseMatrix.Lemmas.getElem_blockMatVecMul B u i

example (B : CsrMatrix (SmallTensor ℝ h(3, 3)) (Fin 2) (Fin 4)) (v : Tensor (SmallTensor ℝ h(3)) (Fin 2))
    (j : Fin 4) : (v *ᵥ B)[j] = ∑ i : Fin 2, (SmallTensor.transpose (B[i, j])).matVecMul v[i] :=
  SparseMatrix.Lemmas.getElem_blockVecMatMul v B j

end Square

section Rectangular

variable (A : CsrMatrix (SmallTensor Float64 h(2, 3)) (Fin 5) (Fin 4 × Fin 2))
  (x : Tensor (SmallTensor Float64 h(3)) (Fin 4 × Fin 2)) (y : Tensor (SmallTensor Float64 h(2)) (Fin 5))

example : (A *ᵥ x : Tensor (SmallTensor Float64 h(2)) (Fin 5)) = SparseMatrix.blockMatVecMul A x := rfl
example : (y *ᵥ A : Tensor (SmallTensor Float64 h(3)) (Fin 4 × Fin 2)) = SparseMatrix.blockVecMatMul y A := rfl

end Rectangular

-- the block products are one call of the segmented block operations of `Tensor.Ragged` on the layout
section Segmented

variable (A : CsrMatrix (SmallTensor Float64 h(2, 3)) (Fin 5) (Fin 4))
  (x : Tensor (SmallTensor Float64 h(3)) (Fin 4)) (y : Tensor (SmallTensor Float64 h(2)) (Fin 5))

example : SparseMatrix.blockMatVecMul A x =
    (A.layout.toRagged.segmentGatherBlockMatVec A.pattern.indices (x.reindex (J := Fin 4) rfl)).reindex rfl := by
  unfold SparseMatrix.blockMatVecMul; rfl
example : SparseMatrix.blockVecMatMul y A =
    (A.layout.toRagged.scatterAddBlockMatVec A.pattern.indices (y.reindex (J := Fin 5) rfl)
      (Tensor.ofFlat (X := SmallTensor Float64 h(3)) (I := Fin 4) (Tensor.replicate (0 : Float64)))).reindex rfl := by
  unfold SparseMatrix.blockVecMatMul; rfl

end Segmented

-- `expandBlocks` is `ofCoo` of the scalar entries in block order
example (A : CsrMatrix (SmallTensor Float64 h(2, 3)) (Fin 5) (Fin 4)) :
    A.expandBlocks = SparseMatrix.ofCoo A.scalarEntries := rfl

example (A : CsrMatrix (SmallTensor Float64 h(2, 3)) (Fin 5) (Fin 4)) :
    A.scalarEntries.nnz = A.nnz * (2 * 3) := rfl

end NumLean.Tests.BlockProduct
