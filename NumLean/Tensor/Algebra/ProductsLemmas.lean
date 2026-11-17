module

public import NumLean.Tensor.Algebra.Equiv
public import NumLean.Tensor.Algebra.Products
public import NumLean.Tensor.Internal.ProductEntries
public import NumLean.Tensor.Transpose

/-!
# Entries of the products of tensors

The entry lemmas of the `Tensor` products, in exact arithmetic (`CommRing R` with
`LawfulTensorRingOps`), and the equations that follow from them. Every entry lemma of the file is
`@[simp]`, as are the zero laws and the matrix images; only `sum_eq_sum` is not. The lemmas:

* `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul`, `getElem_outer`, `sum_eq_sum`: the
  entry formulas `∑ j, A[i, j] * x[j]`, …, read from the fresh-output kernels through
  `getElem_gemvOut_eq_sum` and `getElem_gemmOutUnit_eq_sum` and the operand reads of
  `Tensor/Internal/ProductEntries.lean`;
* `matrixEquiv_transpose`: the matrix of the transpose is the transpose of the matrix;
* `matVecMul_zero_right/left`, `vecMatMul_zero_right/left`, `matMul_zero_right/left`;
* `matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`: the matrix images of the products
  are Mathlib's `mulVec`, `vecMul` and `*` (`Tensor/Algebra/Equiv.lean`);
* the entries of the batched and conjugated products in the `x[b, i, j]` form
  (`getElem_batchMatMul`, `getElem_batchMatMulSharedLeft/Right`, `getElem_conjTransposeMatMul`,
  `getElem_matMulConjTranspose`) and the matrix images `matrixEquiv_conjTransposeMatMul` and
  `matrixEquiv_matMulConjTranspose`. The index part is shared with the other fresh-output
  products (`Tensor/Internal/ProductEntries.lean`): `getElem_gemmOut_eq_sum` and
  `getElem_gemmOutUnit_eq_sum` give the entry of the cast batched and unbatched `tensorGemmNew`
  output as a sum over `J` at the operand layouts, for any conjugation flags, and the operand reads
  (`getElem_flat_batchRowMajor_cast`, `getElem_flat_sharedRowMajor_cast`,
  `getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`) turn the summands into tensor
  entries.
-/

@[expose] public section

namespace NumLean.Tensor

open TensorRingOps

section MatrixEquiv

variable
    {R : Type} {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]
    {L nL} [IndexType L nL]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. -/
@[simp]
theorem getElem_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_gemvOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_rowMajor_cast,
    getElem_flat_id_cast]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. -/
@[simp]
theorem getElem_vecMatMul (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  simp only [VMul.vmul, vecMatMul]
  rw [getElem_gemvOut_eq_sum (J := I)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_colMajor_cast,
    getElem_flat_id_cast]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. -/
@[simp]
theorem getElem_matMul (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  simp only [VMul.vmul, matMul]
  rw [getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_rowMajor_cast]

@[simp]
theorem matVecMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R J) = 0 := by
  ext i; simp

@[simp]
theorem matVecMul_zero_left (x : Tensor R J) : (0 : Tensor R (I × J)) *ᵥ x = 0 := by
  ext i; simp

@[simp]
theorem vecMatMul_zero_right (x : Tensor R I) : x *ᵥ (0 : Tensor R (I × J)) = 0 := by
  ext j; simp

@[simp]
theorem vecMatMul_zero_left (A : Tensor R (I × J)) : (0 : Tensor R I) *ᵥ A = 0 := by
  ext j; simp

@[simp]
theorem matMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R (J × L)) = 0 := by
  refine Tensor.ext fun (i, l) => ?_; simp

@[simp]
theorem matMul_zero_left (B : Tensor R (J × L)) : (0 : Tensor R (I × J)) *ᵥ B = 0 := by
  refine Tensor.ext fun (i, l) => ?_; simp

/-- The sum of all entries of a tensor is the `Finset` sum of its entries. -/
theorem sum_eq_sum (x : Tensor R I) : x.sum = ∑ i : I, x[i] := by
  unfold Tensor.sum
  rw [tensorSum_eq_sum, ← IndexType.sum_fromFin (I := FinHTuple h(nI)) (n := nI)
      (fun i : FinHTuple h(nI) => (x.reindex (J := Fin nI) rfl)[Layout.id h(nI) i.val]),
    ← IndexType.sum_fromFin (I := I) (n := nI) (fun i => x[i])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] := by
    rw [Tensor.getElem_reindex]
    simp [IndexType.toFin]
  rw [Tensor.getElem_fin_eq_getElem_nat] at h
  refine Eq.trans (getElem_nat_congr _ (layout_id_fromFin nI j) _ j.2) h

/-- Entry `(i, j)` of `x.outer y` is `x[i] * y[j]`. -/
@[simp]
theorem getElem_outer (x : Tensor R I) (y : Tensor R J) (i : I) (j : J) :
    (x.outer y)[i, j] = x[i] * y[j] := by
  unfold Tensor.outer
  refine (getElem_matMul _ _ i j).trans ?_
  rw [Fin.sum_univ_one, getElem_reindex, getElem_reindex]
  have hx : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin (i, (0 : Fin 1)))) : I) = i :=
    fun h => by
      have : Fin.cast h (IndexType.toFin (i, (0 : Fin 1))) = IndexType.toFin i := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  have hy : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin ((0 : Fin 1), j))) : J) = j :=
    fun h => by
      have : Fin.cast h (IndexType.toFin ((0 : Fin 1), j)) = IndexType.toFin j := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  rw [hx, hy]

@[simp]
theorem matrixEquiv_mulVec (A : Tensor R (I × J)) (x : Tensor R J) :
    linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem matrixEquiv_vecMul (A : Tensor R (I × J)) (x : Tensor R I) :
    linearEquivFun (x *ᵥ A) = Matrix.vecMul (linearEquivFun x) (matrixEquiv A) := by
  funext j
  simp [Matrix.vecMul, dotProduct]

@[simp]
theorem matrixEquiv_mul (A : Tensor R (I × J)) (B : Tensor R (J × L)) :
    matrixEquiv (A *ᵥ B) = matrixEquiv A * matrixEquiv B := by
  ext i l
  simp [Matrix.mul_apply]

/-- The matrix of the transpose of a matrix tensor is the transpose of its matrix. -/
theorem matrixEquiv_transpose (A : Tensor R (I × J)) :
    matrixEquiv A.transpose = (matrixEquiv A).transpose := by
  ext j i
  simp [Tensor.getElem_transpose]

end MatrixEquiv

section BatchMatMul

variable {Rs : Type} {R : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    {I J L S : Type*} {nI nJ nL nS : Nat}
    [IndexType I nI] [IndexType J nJ] [IndexType L nL] [IndexType S nS]

/-- Entry `(s, i, l)` of `batchMatMul A B` is `∑ j, A[s, i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMul (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMul A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[s, j, l] := by
  rw [batchMatMul, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_batchRowMajor_cast]

/-- Entry `(s, i, l)` of `batchMatMulSharedLeft A B` is `∑ j, A[i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedLeft (A : Tensor R (I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedLeft A B)[s, i, l] = ∑ j : J, A[i, j] * B[s, j, l] := by
  rw [batchMatMulSharedLeft, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_sharedRowMajor_cast,
    getElem_flat_batchRowMajor_cast]

/-- Entry `(s, i, l)` of `batchMatMulSharedRight A B` is `∑ j, A[s, i, j] * B[j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedRight (A : Tensor R (S × I × J)) (B : Tensor R (J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedRight A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[j, l] := by
  rw [batchMatMulSharedRight, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_batchRowMajor_cast,
    getElem_flat_sharedRowMajor_cast]

/-- Entry `(i, l)` of `Aᴴ B` is `∑ j, star (A[j, i]) * B[j, l]`. -/
@[simp]
theorem getElem_conjTransposeMatMul (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : I) (l : L) :
    (conjTransposeMatMul A B)[i, l] = ∑ j : J, star (A[j, i]) * B[j, l] := by
  rw [conjTransposeMatMul, getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_colMajor_cast,
    getElem_flat_rowMajor_cast]

/-- Entry `(i, l)` of `A Bᴴ` is `∑ j, A[i, j] * star (B[l, j])`. -/
@[simp]
theorem getElem_matMulConjTranspose (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : I) (l : L) :
    (matMulConjTranspose A B)[i, l] = ∑ j : J, A[i, j] * star (B[l, j]) := by
  rw [matMulConjTranspose, getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_rowMajor_cast,
    getElem_flat_colMajor_cast]

open Matrix in
/-- The matrix image of `Aᴴ B` is the product `(matrixEquiv A)ᴴ * matrixEquiv B`. -/
@[simp]
theorem matrixEquiv_conjTransposeMatMul (A : Tensor R (J × I)) (B : Tensor R (J × L)) :
    matrixEquiv (conjTransposeMatMul A B) = (matrixEquiv A)ᴴ * matrixEquiv B := by
  ext i l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

open Matrix in
/-- The matrix image of `A Bᴴ` is the product `matrixEquiv A * (matrixEquiv B)ᴴ`. -/
@[simp]
theorem matrixEquiv_matMulConjTranspose (A : Tensor R (I × J)) (B : Tensor R (L × J)) :
    matrixEquiv (matMulConjTranspose A B) = matrixEquiv A * (matrixEquiv B)ᴴ := by
  ext i l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

end BatchMatMul

end NumLean.Tensor
