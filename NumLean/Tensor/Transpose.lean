module

public import NumLean.Tensor.ViewLemmas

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

`Tensor.transposeBlocks` is the transpose of a matrix whose entries have a flat representation
(`HasFlatRepr X Ks nX`), such as the small tensors of a block matrix: entry `(j, i)` is `A[i, j]`
(`getElem_transposeBlocks`), the blocks of `nX` components moved whole and not transposed inside. It is
one `Tensor.ofFn`, one pass that reads the block `(i, j)` and writes it at `(j, i)` into a fresh store,
with nothing filled first and no conversion to an `Array`. At a scalar entry it is `Tensor.transpose`
(`transposeBlocks_eq_transpose`), which is unchanged and keeps its gather.

The laws hold on every storage, floats included: the logical body of `View.extract` only moves
entries.
-/

@[expose] public section

namespace NumLean.Tensor

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

/-- The transpose of a matrix: entry `(j, i)` is `A[i, j]` (`getElem_transpose`).

It is a copy by one gather: `View.extract` of the swap view of `A` (reindexed to
`Fin nI × Fin nJ`, which does not touch the storage), a `USize`-stride gather by rows of the
layout. Products with a transposed operand need no copy: use `Tensor.conjTransposeMatMul` or
`Tensor.matMulConjTranspose`, or the swap view with the `View` products. -/
def transpose (A : Tensor R (I × J)) : Tensor R (J × I) :=
  ((A.reindex (J := Fin nI × Fin nJ) rfl).mkView (Layout.swap h(nJ) h(nI))
    (J := Fin nJ × Fin nI)).extract.reindex rfl

section Lemmas

omit [HasDefaultFlatRepr R Rs] in
/-- Entry `(a, b)` of the swap view of `B` reads `B` at `(b, a)`. -/
@[simp]
theorem index_mkView_swapLayout {X : Type*} {nX : ℕ} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {m n : ℕ} (B : Tensor X (Fin m × Fin n)) (a : Fin n) (b : Fin m) :
    (B.mkView (Layout.swap h(n) h(m)) (J := Fin n × Fin m)).index (a, b) = (b, a) := by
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

section Blocks

universe u

variable {X : Type u} {Ks K : Type} {nX : ℕ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {I : Type*} {J : Type*} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The transpose of a matrix of entries with a flat representation: entry `(j, i)` is `A[i, j]`
(`getElem_transposeBlocks`), each block of `nX` components moved whole. One `Tensor.ofFn`: a single
pass that copies the components of the block `(i, j)` to the block `(j, i)` of a fresh store.
`Tensor.transpose` is the scalar case (`transposeBlocks_eq_transpose`). -/
@[inline]
def transposeBlocks (A : Tensor X (I × J)) : Tensor X (J × I) :=
  Tensor.ofFn fun ji => A[ji.2, ji.1]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transposeBlocks (A : Tensor X (I × J)) (i : I) (j : J) :
    A.transposeBlocks[j, i] = A[i, j] := by
  simp only [transposeBlocks, getElem_ofFn]

/-- At a scalar entry `transposeBlocks` is `transpose`. -/
theorem transposeBlocks_eq_transpose (A : Tensor R (I × J)) : A.transposeBlocks = A.transpose := by
  ext ⟨j, i⟩
  rw [getElem_transposeBlocks, getElem_transpose]

end Blocks

end NumLean.Tensor
