module

public import NumLean.Data.Tensor.Algebra.VMul

@[expose] public section

/-!
# Entries of the fresh-output products at their cast layouts

The fresh-output products of `Algebra/VMul.lean` (`matVecMul`, `vecMatMul`, `matMul`, `batchMatMul`,
…) cast the output of one `tensorGemvNew`/`tensorGemmNew` call to `Tensor R I`, `Tensor R (I × L)`
or `Tensor R (S × I × L)`, and pass their operands through cast row-major, column-major or identity
layouts. This module holds the exact index facts behind their entry lemmas, so that the exact
entry formulas (`Equiv.lean`, `BatchConjMatMul.lean`) and the rounding bounds
(`MatrixRounding.lean`) read the kernel at the same positions:

* output positions, for indices of the tensor's own index types: `getElem_gemvOut` (entry `i` of
  the cast `tensorGemvNew` output is the kernel entry at the leaf tuple of `toFin i`),
  `getElem_gemmOutUnit` (entry `(i, l)` of the rank-0-batch cast `tensorGemmNew` output, as in
  `matMul`, `conjTransposeMatMul`, `matMulConjTranspose`) and `getElem_gemmOut` (entry `(s, i, l)`
  of the batched cast output, as in `batchMatMul`, `batchMatMulSharedLeft/Right`); after them,
  `get_tensorGemvNew`/`get_tensorGemmNew` (exact) or the rounding laws apply;
* operand reads: `getElem_flat_cast` (a vector at `Fin.cast`), `getElem_flat_id_cast` (a vector at
  the cast identity layout), `getElem_flat_rowMajor_cast` and `getElem_flat_colMajor_cast` (a
  matrix at the cast row- and column-major layouts) are the flat entries at these positions as
  tensor entries.

None of them needs a ring law: they hold at float scalars.
-/

namespace NumLean.Tensor

open Interfaces.Algebra Tensor IndexType TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L S : Type*} {nI nJ nL nS : Nat}
  [IndexType I nI] [IndexType J nJ] [IndexType L nL] [IndexType S nS]

section OperandReads

/-- The flat entry of a vector at a layout into `h(nI * 1)` whose value at `j` is `k` is the entry
`fromFin k`. -/
private theorem getElem_flat_of_layout_eq {r : Rank} {shape : Shape r} (x : Tensor R I)
    (xmap : Layout shape h(nI * 1)) (j : FinHTuple shape) (k : Fin nI)
    (hk : (xmap j.val : Nat) = k.val) :
    x.flat[(xmap j.val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := I) k] := by
  rw [getElem_eq_getElem_flat x]
  apply getElem_nat_congr
  simpa [toFin_fromFin] using hk

/-- The flat entry `j` of a vector of scalars, `j : Fin (nI * 1)`, is the entry `fromFin j`. -/
theorem getElem_flat_cast (x : Tensor R I) (j : Fin nI) :
    x.flat[Fin.cast (Nat.mul_one nI).symm j] = x[fromFin (I := I) j] := by
  rw [getElem_eq_getElem_flat x, getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  simp [toFin_fromFin]

/-- The flat entry of a vector at its operand layout in `matVecMul` and `vecMatMul` (the identity
on `h(nJ)`, cast to `h(nJ * 1)`), at the leaf tuple of `j`, is the entry `fromFin j`. -/
theorem getElem_flat_id_cast (x : Tensor R J) (j : Fin nJ) :
    x.flat[(((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (fromFin (I := FinHTuple h(nJ)) j).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := J) j] :=
  getElem_flat_of_layout_eq x _ _ j (by
    simp [FinHTuple.fromFin_leaf, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar])

/-- The flat entry of a matrix at its row-major operand layout (row-major on `h(nI, nJ)`, cast to
`h(nI * nJ * 1)`, as in `matVecMul`, `matMul` and the batched products), at the pair of the leaf
tuples of `i` and `j`, is the entry `(fromFin i, fromFin j)`. -/
theorem getElem_flat_rowMajor_cast (A : Tensor R (I × J)) (i : Fin nI) (j : Fin nJ) :
    A.flat[(((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (fromFin (I := FinHTuple h(nJ)) j)).val :
          Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      A[fromFin (I := I) i, fromFin (I := J) j] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [FinHTuple.fromFin_leaf, toFin_fromFin, toFin_prod,
    HTuple.leaf_toScalar, FinHTuple.prod]

/-- The flat entry of a matrix `A : Tensor R (J × I)` at its column-major operand layout
(column-major on `h(nI, nJ)`, cast to `h(nJ * nI * 1)`, the transposed read of `vecMatMul`,
`conjTransposeMatMul` and `matMulConjTranspose`), at the pair of the leaf tuples of `i` and `j`, is
the transposed entry `(fromFin j, fromFin i)`. -/
theorem getElem_flat_colMajor_cast (A : Tensor R (J × I)) (i : Fin nI) (j : Fin nJ) :
    A.flat[(((Layout.colMajor h(nI, nJ)).cast h(nI, nJ) h(nJ * nI * 1) rfl
          (by simp [HTuple.numel]; ring))
        ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (fromFin (I := FinHTuple h(nJ)) j)).val :
          Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      A[fromFin (I := J) j, fromFin (I := I) i] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [FinHTuple.fromFin_leaf, toFin_fromFin, toFin_prod, Layout.colMajor,
    FinHTupleMap.colMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_colMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod, HTuple.colMajorIndex]

end OperandReads

section OutputPositions

variable [RingOps R] [Star R] [TensorRingOps Rs R]

/-- Entry `i` of the output of a `tensorGemvNew` call, cast to `Tensor R I` as in `matVecMul` and
`vecMatMul`, is the kernel output at the leaf tuple of `toFin i` (its row-major position). -/
theorem getElem_gemvOut {an xn : Nat} {rc : Rank} {cols : Shape rc}
    (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nI) cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn)) (i : I) :
    (ofFlat ((tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap).reindex
      (J := Fin (nI * 1)) (Nat.mul_one nI).symm) : Tensor R I)[i] =
      (tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap)[
        toFin (⟨h((toFin i).1), (toFin i).2⟩ : FinHTuple h(nI))] := by
  rw [getElem_eq_getElem_flat, Tensor.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  exact getElem_nat_congr _ rfl _
    (Nat.lt_of_lt_of_eq (toFin _).2 (Nat.mul_one nI).symm)

/-- Entry `(i, l)` of the output of a `tensorGemmNew` call with a rank-0 batch, cast to
`Tensor R (I × L)` as in `matMul`, `conjTransposeMatMul` and `matMulConjTranspose`, is the kernel
output at the empty batch tuple and the leaf tuples of `toFin i`, `toFin l`. -/
theorem getElem_gemmOutUnit {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h() (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h() (.prod ks h(nL))) h(bn))
    (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm)) :
        Tensor R (I × L))[i, l] =
      (tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap)[toFin
        ((⟨h(), trivial⟩ : FinHTuple h()).prod
          ((⟨h((toFin i).1), (toFin i).2⟩ : FinHTuple h(nI)).prod
            (⟨h((toFin l).1), (toFin l).2⟩ : FinHTuple h(nL))))] := by
  rw [getElem_eq_getElem_flat, Tensor.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  refine getElem_nat_congr _ ?_ _ (Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel]))
  rw [val_toFin_finHTuple]
  simp [toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]

/-- Entry `(s, i, l)` of the output of a `tensorGemmNew` call, cast to `Tensor R (S × I × L)` as
in `batchMatMul`, `batchMatMulSharedLeft` and `batchMatMulSharedRight`, is the kernel output at the
leaf tuples of `toFin s`, `toFin i`, `toFin l`. -/
theorem getElem_gemmOut {an bn : Nat} {rk : Rank} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod h(nS) (.prod h(nI) ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod h(nS) (.prod ks h(nL))) h(bn))
    (s : S) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel])) :
        Tensor R (S × I × L))[s, i, l] =
      (tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap)[toFin
        ((⟨h((toFin s).1), (toFin s).2⟩ : FinHTuple h(nS)).prod
          ((⟨h((toFin i).1), (toFin i).2⟩ : FinHTuple h(nI)).prod
            (⟨h((toFin l).1), (toFin l).2⟩ : FinHTuple h(nL))))] := by
  rw [getElem_eq_getElem_flat, Tensor.getElem_fin_eq_getElem_nat]
  simp only [flat_ofFlat]
  refine getElem_nat_congr _ ?_ _ (Nat.lt_of_lt_of_eq (toFin _).2 (by simp [HTuple.numel]))
  rw [val_toFin_finHTuple]
  simp [toFin_prod, FinHTuple.prod, HTuple.rowMajorIndex]

end OutputPositions

end NumLean.Tensor
