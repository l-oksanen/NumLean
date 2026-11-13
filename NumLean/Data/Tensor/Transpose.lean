module

public import NumLean.Data.Tensor.View

@[expose] public section

/-!
# The transpose of a matrix tensor

`Tensor.transpose A` of `A : Tensor R (I × J)` is the tensor over `J × I` with entry `(j, i)` equal to
`A[i, j]` (`getElem_transpose`). It is a copy: one `View.extract` of the swap view of `A`, which at
run time is the `USize`-stride gather `ArrayType.layoutGatherImpl` by rows of the layout, not an
index computation per entry. A no-copy transpose would be a `View`, which has no `getElem`, so it
could not carry `getElem_transpose`. `getElem_transpose` follows from `View.getElem_extract`: entry
`(j, i)` of the swap view reads index `(i, j)`.

Products with a transposed operand need no copy: `Tensor.conjTransposeMatMul` and
`Tensor.matMulConjTranspose` read the transposed operand through its layout (`star` is the identity
at a real scalar), and the `View` products take the swap view directly.

The laws hold on every storage, floats included: the logical body of `View.extract` only moves
entries.
-/

namespace NumLean.Tensor

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

/-- The layout of the transpose: the tuple `(j, i)` of `h(n, m)` is read at `(i, j)` of `h(m, n)`.
-/
abbrev swapLayout (m n : ℕ) : Layout h(n, m) h(m, n) :=
  (FinHTupleMap.sndMap h(n) h(m)).prod (FinHTupleMap.fstMap h(n) h(m))

/-- The transpose of a matrix: entry `(j, i)` is `A[i, j]` (`getElem_transpose`).

It is a copy by one gather: `View.extract` of the swap view of `A` (reindexed to
`Fin nI × Fin nJ`, which does not touch the storage), a `USize`-stride gather by rows of the
layout. Products with a transposed operand need no copy: use `Tensor.conjTransposeMatMul` or
`Tensor.matMulConjTranspose`, or the swap view with the `View` products. -/
def transpose (A : Tensor R (I × J)) : Tensor R (J × I) :=
  ((A.reindex (J := Fin nI × Fin nJ) rfl).mkView (swapLayout nI nJ)
    (J := Fin nJ × Fin nI)).extract.reindex rfl

section Lemmas

omit [HasDefaultFlatRepr R Rs] in
/-- Entry `(a, b)` of the swap view of `B` reads `B` at `(b, a)`. -/
@[simp]
theorem index_mkView_swapLayout {X : Type*} {nX : ℕ} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {m n : ℕ} (B : Tensor X (Fin m × Fin n)) (a : Fin n) (b : Fin m) :
    (B.mkView (swapLayout m n) (J := Fin n × Fin m)).index (a, b) = (b, a) := by
  simp only [View.index, Tensor.mkView, TensorIndexType.fromFinHTuple, Equiv.symm_apply_eq]
  apply FinHTuple.ext
  simp [FinHTupleMap.evalFin_val, TensorIndexType.toFinHTuple, TensorIndexTypeOfRank.tensorEquiv,
    FinHTuple.prodEquiv, FinHTuple.equivFin, IndexType.equivFin]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transpose (A : Tensor R (I × J)) (i : I) (j : J) : A.transpose[j, i] = A[i, j] := by
  have hji : (fromFin (Fin.cast rfl (toFin (j, i))) : Fin nJ × Fin nI) = (toFin j, toFin i) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨rfl, rfl⟩
  have hij : (fromFin (Fin.cast rfl (toFin (toFin i, toFin j))) : I × J) = (i, j) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨IndexType.fromFin_toFin i, IndexType.fromFin_toFin j⟩
  rw [transpose, getElem_reindex, hji, View.getElem_extract, index_mkView_swapLayout, Tensor.mkView,
    getElem_reindex, hij]

@[simp]
theorem transpose_transpose (A : Tensor R (I × J)) : A.transpose.transpose = A := by
  ext ⟨i, j⟩
  rw [getElem_transpose, getElem_transpose]

end Lemmas

end NumLean.Tensor
