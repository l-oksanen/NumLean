/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.LinAlg

/-!
# Entries of the fresh-output products at their cast layouts

The fresh-output products of `Tensor/LinAlg.lean` (`matVecMul`, `vecMatMul`, `matMul`, `batchMatMul`,
…) cast the output of one `tensorGemvNew`/`tensorGemmNew` call to `Tensor R I`, `Tensor R (I × L)`
or `Tensor R (S × I × L)`, and pass their operands through cast row-major, column-major or identity
layouts. This module holds the exact index facts behind their entry lemmas, so that the exact
entry formulas (`Tensor/LinAlgLemmas.lean`) and the rounding bounds
(`Rounding/Internal/Products.lean`) read the kernel at the same positions:

* output positions, for indices of the tensor's own index types: `getElem_gemvOut` (entry `i` of
  the cast `tensorGemvNew` output is the kernel entry at the tuple `FinHTuple.ofIndex i`),
  `getElem_gemmOutUnit` (entry `(i, l)` of the rank-0-batch cast `tensorGemmNew` output, as in
  `matMul`, `conjTransposeMatMul`, `matMulConjTranspose`) and `getElem_gemmOut` (entry `(s, i, l)`
  of the batched cast output, as in `batchMatMul`, `batchMatMulSharedLeft/Right`); after them,
  `getElem_tensorGemvNew`/`getElem_tensorGemmNew` (exact) or the rounding laws apply;
* operand reads: `getElem_flat_cast` (a vector at `Fin.cast`), `getElem_flat_id_cast` (a vector at
  the cast identity layout), `getElem_flat_rowMajor_cast` and `getElem_flat_colMajor_cast` (a
  matrix at the cast row- and column-major layouts), `getElem_flat_batchRowMajor_cast` (a batch of
  matrices) and `getElem_flat_sharedRowMajor_cast` (a matrix shared by the batch) are the flat
  entries at the tuples of tensor indices as the tensor entries; they are stated with the `Nat`
  index, so the `HTuple .leaf` index of the kernel laws is first turned into it by
  `HTuple.Lemmas.getElem_leaf`;
* exact entries, under `[CommRing R] [LawfulTensorRingOps Rs R]`: `getElem_gemvOut_eq_sum`,
  `getElem_gemmOutUnit_eq_sum` and `getElem_gemmOut_eq_sum` compose the output positions with
  `getElem_tensorGemvNew`/`getElem_tensorGemmNew` and write the sum over the summed index type `J`, so that
  an entry lemma of `Tensor/LinAlgLemmas.lean` is this rewrite and one `simp only` with
  the operand reads.

Only the exact entries need a ring law: the output positions and operand reads hold at float
scalars (`Rounding/Internal/Products.lean`).
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open Tensor IndexType TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L S : Type*} {nI nJ nL nS : Nat}
  [IndexType I nI] [IndexType J nJ] [IndexType L nL] [IndexType S nS]

section OperandReads

/-- The flat entry `j` of a vector of scalars, `j : Fin (nI * 1)`, is the entry `fromFin j`. -/
theorem Lemmas.getElem_flat_cast (x : Tensor R I) (j : Fin nI) :
    x.flat[Fin.cast (Nat.mul_one nI).symm j] = x[fromFin (I := I) j] := by
  rw [getElem_eq_getElem_flat x, getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  simp [toFin_fromFin]

/-- The flat entry of a vector at its operand layout in `matVecMul` and `vecMatMul` (the identity
on `h(nJ)`, cast to `h(nJ * 1)`), at the tuple `h(toFin j)` of `j` (`FinHTuple.ofIndex j` as `simp`
leaves it), is the entry `x[j]`. -/
theorem Lemmas.getElem_flat_id_cast (x : Tensor R J) (j : J) :
    x.flat[(((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)) h((toFin j).1) :
        Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ (FinHTuple.ofIndex j)) =
      x[j] := by
  rw [getElem_eq_getElem_flat x]
  apply getElem_nat_congr
  simp [FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar]

/-- The flat entry of a matrix at its row-major operand layout (row-major on `h(nI, nJ)`, cast to
`h(nI * nJ * 1)`, as in `matVecMul` and `matMul`), at the pair of the tuples of `i` and `j`, is the
entry `A[i, j]`. -/
theorem Lemmas.getElem_flat_rowMajor_cast (A : Tensor R (I × J)) (i : I) (j : J) :
    A.flat[(((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j)).val :
          Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) =
      A[i, j] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [toFin_prod, HTuple.Lemmas.leaf_toScalar, FinHTuple.prod]

/-- The flat entry of a matrix `A : Tensor R (J × I)` at its column-major operand layout
(column-major on `h(nI, nJ)`, cast to `h(nJ * nI * 1)`, the transposed read of `vecMatMul`,
`conjTransposeMatMul` and `matMulConjTranspose`), at the pair of the tuples of `i` and `j`, is the
transposed entry `A[j, i]`. -/
theorem Lemmas.getElem_flat_colMajor_cast (A : Tensor R (J × I)) (i : I) (j : J) :
    A.flat[(((Layout.colMajor h(nI, nJ)).cast h(nI, nJ) h(nJ * nI * 1) rfl
          (by simp [HTuple.numel]; ring))
        ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j)).val :
          Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) =
      A[j, i] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [toFin_prod, Layout.colMajor, FinHTupleMap.colMajorMap, FinHTupleMap.cast,
    FinHTupleMap.eval, HTupleMap.Lemmas.eval_colMajorMap, HTuple.Lemmas.leaf_toScalar, FinHTuple.prod,
    HTuple.colMajorIndex]

/-- The flat entry of a batch of matrices at its row-major operand layout (row-major on
`h(nS, nI, nJ)`, cast to `h(nS * (nI * nJ) * 1)`, as in `batchMatMul`), at the tuples of `s`, `i`
and `j`, is the entry `A[s, i, j]`. -/
theorem Lemmas.getElem_flat_batchRowMajor_cast (A : Tensor R (S × I × J)) (s : S) (i : I) (j : J) :
    A.flat[(((Layout.rowMajor h(nS, nI, nJ)).cast h(nS, nI, nJ) h(nS * (nI * nJ) * 1))
        ((FinHTuple.ofIndex s).prod ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j))).val :
          Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) =
      A[s, i, j] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [toFin_prod, HTuple.Lemmas.leaf_toScalar, FinHTuple.prod, HTuple.rowMajorIndex, HTuple.numel]

/-- The flat entry of a matrix shared by every batch entry (its row-major operand layout composed
with the projection `sndMap` that drops the batch tuple, as in `batchMatMulSharedLeft/Right`), at
any batch tuple `b` and the tuples of `i` and `j`, is the entry `A[i, j]`. -/
theorem Lemmas.getElem_flat_sharedRowMajor_cast (A : Tensor R (I × J)) (b : FinHTuple h(nS)) (i : I)
    (j : J) :
    A.flat[((((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1)).comp
          (FinHTupleMap.sndMap h(nS) h(nI, nJ)))
        (b.prod ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j))).val :
          Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) =
      A[i, j] := by
  simp only [FinHTuple.prod, FinHTupleMap.Lemmas.eval_comp_sndMap]
  exact getElem_flat_rowMajor_cast A i j

end OperandReads

section OutputPositions

variable [RingOps R] [Star R] [TensorRingOps Rs R]

/-- Entry `i` of the output of a `tensorGemvNew` call, cast to `Tensor R I` as in `matVecMul` and
`vecMatMul`, is the kernel output at the tuple of `i` (its row-major position). -/
theorem Lemmas.getElem_gemvOut {an xn : Nat} {rc : Rank} {cols : Shape rc}
    (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nI) cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn)) (i : I) :
    (ofFlat ((tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap).reindex
      (J := Fin (nI * 1)) (Nat.mul_one nI).symm) : Tensor R I)[i] =
      (tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap)[toFin (FinHTuple.ofIndex i)] := by
  rw [getElem_eq_getElem_flat, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  exact getElem_nat_congr _ rfl _ (Nat.lt_of_lt_of_eq (toFin _).2 (Nat.mul_one nI).symm)

/-- Entry `(i, l)` of the output of a `tensorGemmNew` call with a rank-0 batch, cast to
`Tensor R (I × L)` as in `matMul`, `conjTransposeMatMul` and `matMulConjTranspose`, is the kernel
output at the empty batch tuple and the tuples of `i` and `l`. -/
theorem Lemmas.getElem_gemmOutUnit {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h() (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h() (.prod ks h(nL))) h(bn))
    (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm)) :
        Tensor R (I × L))[i, l] =
      (tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap)[toFin
        ((⟨h(), trivial⟩ : FinHTuple h()).prod
          ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex l)))] := by
  rw [getElem_eq_getElem_flat, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  refine getElem_nat_congr _ ?_ _ (Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel]))
  rw [val_toFin_finHTuple]
  simp [toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]

/-- Entry `(s, i, l)` of the output of a `tensorGemmNew` call, cast to `Tensor R (S × I × L)` as
in `batchMatMul`, `batchMatMulSharedLeft` and `batchMatMulSharedRight`, is the kernel output at the
tuples of `s`, `i` and `l`. -/
theorem Lemmas.getElem_gemmOut {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nS) (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h(nS) (.prod ks h(nL))) h(bn))
    (s : S) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel])) :
        Tensor R (S × I × L))[s, i, l] =
      (tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap)[toFin
        ((FinHTuple.ofIndex s).prod ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex l)))] := by
  rw [getElem_eq_getElem_flat, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  refine getElem_nat_congr _ ?_ _ (Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel]))
  rw [val_toFin_finHTuple]
  simp [toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]

end OutputPositions

section ExactEntries

/-! ### Exact entries

The output positions followed by the exact kernel laws `getElem_tensorGemvNew`/`getElem_tensorGemmNew`,
with the sum over the summed tuples `FinHTuple h(nJ)` written over the summed index type `J`
(`FinHTuple.Lemmas.sum_ofIndex`). `J` does not occur on the left, so callers name it: `(J := J)`. -/

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- Entry `i` of the cast `tensorGemvNew` output (as in `matVecMul`, `vecMatMul`) is
`alpha * ∑ j, op(A)[i, j] * x[j]` at the operand layouts, summed over `J`. -/
theorem Lemmas.getElem_gemvOut_eq_sum [Fintype J] {an xn : Nat} (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nI) h(nJ)) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout h(nJ) h(xn)) (i : I) :
    (ofFlat ((tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap).reindex
      (J := Fin (nI * 1)) (Nat.mul_one nI).symm) : Tensor R I)[i] =
      alpha * ∑ j : J, starIf conjA A[amap ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j))] *
        x[xmap (FinHTuple.ofIndex j).val] := by
  rw [getElem_gemvOut, getElem_tensorGemvNew]
  exact congrArg (alpha * ·) (FinHTuple.Lemmas.sum_ofIndex (I := J) _).symm

/-- Entry `(i, l)` of the cast `tensorGemmNew` output with a rank-0 batch (as in `matMul`,
`conjTransposeMatMul`, `matMulConjTranspose`, whose layouts are `unitBatch`es) is
`alpha * ∑ j, op(A)[i, j] * op(B)[j, l]` at the unbatched operand layouts, summed over `J`. -/
theorem Lemmas.getElem_gemmOutUnit_eq_sum [Fintype J] {an bn : Nat} (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nI) h(nJ)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h(nJ) h(nL)) h(bn)) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap.unitBatch B bmap.unitBatch).reindex
      (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm)) :
        Tensor R (I × L))[i, l] =
      alpha * ∑ j : J,
        starIf conjA A[amap ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j))] *
          starIf conjB B[bmap ((FinHTuple.ofIndex j).prod (FinHTuple.ofIndex l))] := by
  rw [getElem_gemmOutUnit, getElem_tensorGemmNew]
  simp only [FinHTupleMap.Lemmas.eval_unitBatch]
  exact congrArg (alpha * ·) (FinHTuple.Lemmas.sum_ofIndex (I := J) fun k =>
    starIf conjA A[amap ((FinHTuple.ofIndex i).prod k).val] *
      starIf conjB B[bmap (k.prod (FinHTuple.ofIndex l)).val]).symm

/-- Entry `(s, i, l)` of the cast batched `tensorGemmNew` output (as in `batchMatMul`,
`batchMatMulSharedLeft/Right`) is `alpha * ∑ j, op(A)[s, i, j] * op(B)[s, j, l]` at the operand
layouts, summed over `J`. -/
theorem Lemmas.getElem_gemmOut_eq_sum [Fintype J] {an bn : Nat} (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nS) (.prod h(nI) h(nJ))) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h(nS) (.prod h(nJ) h(nL))) h(bn))
    (s : S) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel])) :
        Tensor R (S × I × L))[s, i, l] =
      alpha * ∑ j : J,
        starIf conjA A[amap ((FinHTuple.ofIndex s).prod
          ((FinHTuple.ofIndex i).prod (FinHTuple.ofIndex j)))] *
        starIf conjB B[bmap ((FinHTuple.ofIndex s).prod
          ((FinHTuple.ofIndex j).prod (FinHTuple.ofIndex l)))] := by
  rw [getElem_gemmOut, getElem_tensorGemmNew]
  exact congrArg (alpha * ·) (FinHTuple.Lemmas.sum_ofIndex (I := J) _).symm

end ExactEntries

end NumLean.Tensor
