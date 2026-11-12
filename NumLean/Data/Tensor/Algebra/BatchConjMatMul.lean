module

public import NumLean.Data.Tensor.Algebra.Equiv

@[expose] public section

/-!
# Entries of batched and conjugated matrix products

`Tensor.batchMatMul` (`VMul.lean`) is one `tensorGemmNew` call with a leading batch axis; this module
proves its entry lemma in the `x[b, i, j]` form, on top of the exact `LawfulTensorRingOps` laws.

The index part is shared: `getElem_gemmOut` computes entry `(s, i, l)` of any `tensorGemmNew` output
that is cast to `Tensor R (S × I × L)` as `batchMatMul` does, for arbitrary operand layouts and
conjugation flags, so the shared-operand and conjugated products reuse it.
-/

namespace NumLean.Tensor

open TensorRingOps

section BatchMatMul

variable {Rs : Type} {R : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    {I J L S : Type*} {nI nJ nL nS : Nat}
    [IndexType I nI] [IndexType J nJ] [IndexType L nL] [IndexType S nS]

/-- Entry `(s, i, l)` of the output of a `tensorGemmNew` call, cast to `Tensor R (S × I × L)` as in
`batchMatMul`, at the `Fin`-tuples of `s`, `i`, `l`. -/
private theorem getElem_gemmOut_fin {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nS) (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h(nS) (.prod ks h(nL))) h(bn))
    (s : Fin nS) (i : Fin nI) (l : Fin nL) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel])) :
        Tensor R (S × I × L))[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := L) l] =
      alpha * ∑ k : FinHTuple ks,
        starIf conjA A[amap ((⟨h(s.1), s.2⟩ : FinHTuple h(nS)).prod
          ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod k))] *
        starIf conjB B[bmap ((⟨h(s.1), s.2⟩ : FinHTuple h(nS)).prod
          (k.prod (⟨h(l.1), l.2⟩ : FinHTuple h(nL))))] := by
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat]
  have h := get_tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap
    (⟨h(s.1), s.2⟩ : FinHTuple h(nS)) (⟨h(i.1), i.2⟩ : FinHTuple h(nI))
    (⟨h(l.1), l.2⟩ : FinHTuple h(nL))
  rw [Tensor.getElem_fin_eq_getElem_nat] at h
  refine Eq.trans (getElem_nat_congr _ ?_ _ ?_) h
  · rw [val_toFin_finHTuple]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]
  · exact Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel])

private theorem getElem_batchMatMul_fin (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
    (s : Fin nS) (i : Fin nI) (l : Fin nL) :
    (batchMatMul A B)[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := L) l] =
      ∑ j : Fin nJ, A[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := J) j] *
        B[fromFin (I := S) s, fromFin (I := J) j, fromFin (I := L) l] := by
  unfold batchMatMul
  rw [getElem_gemmOut_fin]
  simp only [starIf_false, one_mul]
  rw [← IndexType.sum_fromFin (I := FinHTuple h(nJ)) (n := nJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinHTuple.fromFin_leaf, getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1 <;> apply getElem_nat_congr
  · simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar, FinHTuple.prod, HTuple.rowMajorIndex, HTuple.numel]
  · simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar, FinHTuple.prod, HTuple.rowMajorIndex, HTuple.numel]

/-- Entry `(s, i, l)` of `batchMatMul A B` is `∑ j, A[s, i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMul (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMul A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[s, j, l] := by
  have h := getElem_batchMatMul_fin A B (IndexType.toFin s) (IndexType.toFin i)
    (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact IndexType.sum_fromFin fun j => A[s, i, j] * B[s, j, l]

private theorem getElem_batchMatMulSharedLeft_fin (A : Tensor R (I × J))
    (B : Tensor R (S × J × L)) (s : Fin nS) (i : Fin nI) (l : Fin nL) :
    (batchMatMulSharedLeft A B)[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := L) l] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] *
        B[fromFin (I := S) s, fromFin (I := J) j, fromFin (I := L) l] := by
  unfold batchMatMulSharedLeft
  rw [getElem_gemmOut_fin]
  simp only [starIf_false, one_mul]
  rw [← IndexType.sum_fromFin (I := FinHTuple h(nJ)) (n := nJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinHTuple.fromFin_leaf, getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1 <;> apply getElem_nat_congr
  · simp only [FinHTuple.prod, FinHTupleMap.eval_comp_sndMap]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar]
  · simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar, FinHTuple.prod, HTuple.rowMajorIndex, HTuple.numel]

/-- Entry `(s, i, l)` of `batchMatMulSharedLeft A B` is `∑ j, A[i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedLeft (A : Tensor R (I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedLeft A B)[s, i, l] = ∑ j : J, A[i, j] * B[s, j, l] := by
  have h := getElem_batchMatMulSharedLeft_fin A B (IndexType.toFin s) (IndexType.toFin i)
    (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact IndexType.sum_fromFin fun j => A[i, j] * B[s, j, l]

private theorem getElem_batchMatMulSharedRight_fin (A : Tensor R (S × I × J))
    (B : Tensor R (J × L)) (s : Fin nS) (i : Fin nI) (l : Fin nL) :
    (batchMatMulSharedRight A B)[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := L) l] =
      ∑ j : Fin nJ, A[fromFin (I := S) s, fromFin (I := I) i, fromFin (I := J) j] *
        B[fromFin (I := J) j, fromFin (I := L) l] := by
  unfold batchMatMulSharedRight
  rw [getElem_gemmOut_fin]
  simp only [starIf_false, one_mul]
  rw [← IndexType.sum_fromFin (I := FinHTuple h(nJ)) (n := nJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinHTuple.fromFin_leaf, getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1 <;> apply getElem_nat_congr
  · simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar, FinHTuple.prod, HTuple.rowMajorIndex, HTuple.numel]
  · simp only [FinHTuple.prod, FinHTupleMap.eval_comp_sndMap]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
      FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
      HTuple.leaf_toScalar]

/-- Entry `(s, i, l)` of `batchMatMulSharedRight A B` is `∑ j, A[s, i, j] * B[j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedRight (A : Tensor R (S × I × J)) (B : Tensor R (J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedRight A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[j, l] := by
  have h := getElem_batchMatMulSharedRight_fin A B (IndexType.toFin s) (IndexType.toFin i)
    (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact IndexType.sum_fromFin fun j => A[s, i, j] * B[j, l]

/-- Entry `(i, l)` of the output of a `tensorGemmNew` call with a rank-0 batch, cast to
`Tensor R (I × L)` as in `matMul`, at the `Fin`-tuples of `i`, `l`. -/
private theorem getElem_gemmOutUnit_fin {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h() (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h() (.prod ks h(nL))) h(bn))
    (i : Fin nI) (l : Fin nL) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm)) :
        Tensor R (I × L))[fromFin (I := I) i, fromFin (I := L) l] =
      alpha * ∑ k : FinHTuple ks,
        starIf conjA A[amap ((⟨h(), trivial⟩ : FinHTuple h()).prod
          ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod k))] *
        starIf conjB B[bmap ((⟨h(), trivial⟩ : FinHTuple h()).prod
          (k.prod (⟨h(l.1), l.2⟩ : FinHTuple h(nL))))] := by
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat]
  have h := get_tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap
    (⟨h(), trivial⟩ : FinHTuple h()) (⟨h(i.1), i.2⟩ : FinHTuple h(nI))
    (⟨h(l.1), l.2⟩ : FinHTuple h(nL))
  rw [Tensor.getElem_fin_eq_getElem_nat] at h
  refine Eq.trans (getElem_nat_congr _ ?_ _ ?_) h
  · rw [val_toFin_finHTuple]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]
  · exact Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel])

private theorem getElem_conjTransposeMatMul_fin (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : Fin nI) (l : Fin nL) :
    (conjTransposeMatMul A B)[fromFin (I := I) i, fromFin (I := L) l] =
      ∑ j : Fin nJ, star (A[fromFin (I := J) j, fromFin (I := I) i]) *
        B[fromFin (I := J) j, fromFin (I := L) l] := by
  unfold conjTransposeMatMul
  rw [getElem_gemmOutUnit_fin]
  simp only [starIf_true, starIf_false, one_mul]
  rw [← IndexType.sum_fromFin (I := FinHTuple h(nJ)) (n := nJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinHTuple.fromFin_leaf, getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) (congrArg star ?_) ?_ <;> apply getElem_nat_congr
  · simp only [FinHTuple.prod, FinHTupleMap.eval_unitBatch]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.colMajor,
        FinHTupleMap.colMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_colMajorMap,
        HTuple.leaf_toScalar, HTuple.colMajorIndex]
  · simp only [FinHTuple.prod, FinHTupleMap.eval_unitBatch]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
        FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
        HTuple.leaf_toScalar]

/-- Entry `(i, l)` of `Aᴴ B` is `∑ j, star (A[j, i]) * B[j, l]`. -/
@[simp]
theorem getElem_conjTransposeMatMul (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : I) (l : L) :
    (conjTransposeMatMul A B)[i, l] = ∑ j : J, star (A[j, i]) * B[j, l] := by
  have h := getElem_conjTransposeMatMul_fin A B (IndexType.toFin i) (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact IndexType.sum_fromFin fun j => star (A[j, i]) * B[j, l]

private theorem getElem_matMulConjTranspose_fin (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : Fin nI) (l : Fin nL) :
    (matMulConjTranspose A B)[fromFin (I := I) i, fromFin (I := L) l] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] *
        star (B[fromFin (I := L) l, fromFin (I := J) j]) := by
  unfold matMulConjTranspose
  rw [getElem_gemmOutUnit_fin]
  simp only [starIf_true, starIf_false, one_mul]
  rw [← IndexType.sum_fromFin (I := FinHTuple h(nJ)) (n := nJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinHTuple.fromFin_leaf, getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) ?_ (congrArg star ?_) <;> apply getElem_nat_congr
  · simp only [FinHTuple.prod, FinHTupleMap.eval_unitBatch]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.rowMajor,
        FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
        HTuple.leaf_toScalar]
  · simp only [FinHTuple.prod, FinHTupleMap.eval_unitBatch]
    simp [IndexType.toFin_fromFin, IndexType.toFin_prod, Layout.colMajor,
        FinHTupleMap.colMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_colMajorMap,
        HTuple.leaf_toScalar, HTuple.colMajorIndex]

/-- Entry `(i, l)` of `A Bᴴ` is `∑ j, A[i, j] * star (B[l, j])`. -/
@[simp]
theorem getElem_matMulConjTranspose (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : I) (l : L) :
    (matMulConjTranspose A B)[i, l] = ∑ j : J, A[i, j] * star (B[l, j]) := by
  have h := getElem_matMulConjTranspose_fin A B (IndexType.toFin i) (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact IndexType.sum_fromFin fun j => A[i, j] * star (B[l, j])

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
