module

public import NumLean.Data.Tensor.Algebra.Equiv

@[expose] public section

/-!
# Entries of batched and conjugated matrix products

`Tensor.batchMatMul` (`VMul.lean`) is one `tensorGemmNew` call with a leading batch axis; this module
proves its entry lemma in the `x[b, i, j]` form, on top of the exact `LawfulTensorRingOps` laws.

The index part is shared with the other fresh-output products
(`Algebra/Internal/ProductEntries.lean`): `getElem_gemmOut_eq_sum` and `getElem_gemmOutUnit_eq_sum`
give the entry of the cast batched and unbatched `tensorGemmNew` output as a sum over `J` at the
operand layouts, for any conjugation flags, and the operand reads
(`getElem_flat_batchRowMajor_cast`, `getElem_flat_sharedRowMajor_cast`,
`getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`) turn the summands into tensor entries.
-/

namespace NumLean.Tensor

open TensorRingOps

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
