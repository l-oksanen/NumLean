module

public import NumLean.Sparse.LinAlg
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Sparse.Internal.BlockProduct.Expand
public import NumLean.Tensor.CompressedLemmas
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.Tensor.IndirectLemmas
public import NumLean.SmallTensor.RaggedLemmas

/-!
# Products of sparse matrices: lemmas

The laws of `Sparse/LinAlg.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`, in its two sections. A product is one
call of a segmented operation of the layout read as a ragged tensor. The sums are its headline theorem
(`Tensor.Lemmas.Ragged.getElem_segmentGatherDot`, `getElem_scatterAddScaled`, their row-block and block forms: the sum
over the stored positions of the segment, or of the inner index) turned into the sum over the index type by the layout
facts `CompressedLayout.Lemmas.sum_segmentOf_eq_sum` and `sum_indices_eq_sum` (a position that is not stored is an
entry `0`) and `IndexType.sum_fromFin`. The folds are the fold laws of the operations
(`getElem_segmentGatherDot_eq_foldSegment`, `getElem_scatterAddScaled_eq_foldl`, …) read on the layout: the fold of
`CompressedLayout.foldSegment` or `foldInner`. In each section, the sums come first, then the folds for every scalar
type:

* **Products with scalar entries.** `getElem_matVecMul : (A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`, `getElem_vecMatMul`,
  `getElem_matMul`; the folds `getElem_matVecMul_eq_foldSegment`, `getElem_vecMatMul_eq_foldInner`,
  `getElem_matMul_eq_foldSegment` and their `CscMatrix` forms; the dense forms `toDense_matVecMul`,
  `vecMatMul_toDense`, `toDense_matMul`.
* **Block products.** `getElem_blockMatVecMul`, `getElem_blockVecMatMul`; the folds
  `getElem_blockMatVecMul_eq_foldSegment`, `getElem_blockVecMatMul_eq_foldInner`; the scalar matrix of the blocks,
  `getElem_expandBlocks`, `getElem_toDense_expandBlocks`, and over a commutative ring
  `toDense_expandBlocks_blockMatVecMul`, `blockVecMatMul_toDense_expandBlocks`, `expandBlocks_blockMatVecMul`,
  `blockVecMatMul_expandBlocks`. These agree with the scalar products of `A.expandBlocks` only up to the order of
  the additions, so they are not facts about `Float64`.
-/

@[expose] public section

namespace NumLean

universe v w

/-! ## Products with scalar entries

The laws of the products with scalar entries.
-/

section ScalarProducts

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

/-- The entry `(i, l)` of a matrix reindexed from `A' × B'` to `A × B` (with the same sizes) is the entry at the
indices of the same flat positions. -/
private theorem getElem_reindex_pair {X : Type} {Xs K : Type} {nX : Nat} [HasDefaultFlatRepr X Xs] [ArrayType Xs K]
    [HasFlatRepr X Xs nX] {A B A' B' : Type _} {a b : Nat} [IndexType A a] [IndexType B b] [IndexType A' a]
    [IndexType B' b] (y : Tensor X (A' × B')) (i : A) (l : B) :
    (y.reindex (J := A × B) rfl)[(i, l)] = y[((IndexType.fromFin (toFin i) : A'), (IndexType.fromFin (toFin l) : B'))] := by
  rw [Tensor.Lemmas.getElem_reindex]
  simp [IndexType.fromFin_prod, IndexType.toFin_prod]

namespace CsrMatrix.Lemmas

/-! ### The entries as folds of the layout

A product is one call of a segmented operation of `A.layout.toRagged`; its fold law, read on the layout, is the fold
of `CompressedLayout.foldSegment` or `foldInner`. The sums and the public fold forms below are these entries. -/

section Entries

variable [Zero R] [Add R] [Mul R]

private theorem entry_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

private theorem entry_vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_scatterAddScaled_eq_foldl,
    Tensor.Lemmas.getElem_replicate]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

private theorem entry_matMul (A : CsrMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, getElem_reindex_pair, Tensor.Lemmas.Ragged.getElem_segmentGatherRowsDot_eq_foldSegment]
  simp only [getElem_reindex_pair, IndexType.fromFin_toFin, IndexType.fromFin_fin, IndexType.toFin_fin]
  rfl

end Entries

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul [Fintype J] (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_segmentGatherDot]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_segmentOf_eq_sum A.layout (toFin i) (fun n v => v * x[(fromFin n : J)])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nJ) fun j : J => A[i, j] * x[j]]
  simp only [getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul [Fintype I] (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_scatterAddScaled,
    Tensor.Lemmas.getElem_replicate, zero_add]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_indices_eq_sum A.layout (toFin j) (fun o v => v * x[(fromFin o : I)])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nI) fun i : I => x[i] * A[i, j]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp only [getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul [Fintype J] (A : CsrMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, getElem_reindex_pair, Tensor.Lemmas.Ragged.getElem_segmentGatherRowsDot]
  simp only [getElem_reindex_pair, IndexType.fromFin_toFin, IndexType.fromFin_fin, IndexType.toFin_fin]
  refine (CompressedLayout.Lemmas.sum_segmentOf_eq_sum A.layout (toFin i) (fun n v => v * B[(fromFin n : J), l])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nJ) fun j : J => A[i, j] * B[j, l]]
  simp only [getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldSegment (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  entry_matVecMul A x i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in increasing stored position (row by row) from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldInner (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  entry_vecMatMul x A j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldSegment (A : CsrMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  entry_matMul A B i l

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    let := IndexType.fintype J
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CsrMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    let := IndexType.fintype I
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CsrMatrix R I J) (B : R^[J, L]) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    let := IndexType.fintype J
    rw [Tensor.Lemmas.getElem_matMul, getElem_matMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

end Dense

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-! ### The entries as folds of the layout

As for `CsrMatrix`: the fold law of the segmented operation, read on the layout. -/

section Entries

variable [Zero R] [Add R] [Mul R]

private theorem entry_matVecMul (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_scatterAddScaled_eq_foldl,
    Tensor.Lemmas.getElem_replicate]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

private theorem entry_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

private theorem entry_matMul (A : CscMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, getElem_reindex_pair, Tensor.Lemmas.Ragged.getElem_scatterAddScaledRows_eq_foldl,
    Tensor.Lemmas.getElem_replicate]
  simp only [getElem_reindex_pair, IndexType.fromFin_toFin, IndexType.fromFin_fin, IndexType.toFin_fin]
  rfl

end Entries

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul [Fintype J] (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_scatterAddScaled,
    Tensor.Lemmas.getElem_replicate, zero_add]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_indices_eq_sum A.layout (toFin i) (fun o v => v * x[(fromFin o : J)])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nJ) fun j : J => A[i, j] * x[j]]
  simp only [getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul [Fintype I] (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_segmentGatherDot]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_segmentOf_eq_sum A.layout (toFin j) (fun n v => v * x[(fromFin n : I)])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nI) fun i : I => x[i] * A[i, j]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp only [getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul [Fintype J] (A : CscMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, getElem_reindex_pair, Tensor.Lemmas.Ragged.getElem_scatterAddScaledRows,
    Tensor.Lemmas.getElem_replicate, zero_add]
  simp only [getElem_reindex_pair, IndexType.fromFin_toFin, IndexType.fromFin_fin, IndexType.toFin_fin]
  refine (CompressedLayout.Lemmas.sum_indices_eq_sum A.layout (toFin i) (fun o v => v * B[(fromFin o : J), l])
    fun _ => zero_mul _).trans ?_
  rw [← IndexType.sum_fromFin (n := nJ) fun j : J => A[i, j] * B[j, l]]
  simp only [getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldInner (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  entry_matVecMul A x i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldSegment (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] :=
  entry_vecMatMul x A j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldInner (A : CscMatrix R I J) (B : R^[J, L]) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] :=
  entry_matMul A B i l

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CscMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    let := IndexType.fintype J
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CscMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    let := IndexType.fintype I
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CscMatrix R I J) (B : R^[J, L]) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    let := IndexType.fintype J
    rw [Tensor.Lemmas.getElem_matMul, getElem_matMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

end Dense

end CscMatrix.Lemmas

end ScalarProducts

/-! ## Block products

The laws of the block products.
-/

section BlockProduct

open Tensor FinHTuple

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI]
  [IndexType J nJ] {m n : Nat}

namespace CsrMatrix.Lemmas

/-! ### The entries as folds of the layout

As for the products with scalar entries: the fold law of the segmented block operation, read on the layout. -/

section Entries

variable [Zero R] [Add R] [Mul R]

private theorem entry_blockMatVecMul (A : CsrMatrix R^⟦m, n⟧ I J) (x : R^⟦n⟧^[J]) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] := by
  show (blockMatVecMul A x)[i] = _
  rw [blockMatVecMul, Tensor.Lemmas.getElem_reindex_of_fin,
    Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec_eq_foldSegment]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

private theorem entry_blockVecMatMul (x : R^⟦m⟧^[I]) (A : CsrMatrix R^⟦m, n⟧ I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] := by
  show (blockVecMatMul x A)[j] = _
  rw [blockVecMatMul, Tensor.Lemmas.getElem_reindex_of_fin,
    Tensor.Lemmas.Ragged.getElem_scatterAddBlockMatVec_eq_foldl, Tensor.Lemmas.getElem_ofFlat_replicate_zero]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  rfl

end Entries

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j].matVecMul x[j]`, the sum of the block products over all columns. The
blocks that are not stored contribute `0`. -/
theorem getElem_blockMatVecMul [Fintype J] (A : CsrMatrix R^⟦m, n⟧ I J)
    (x : R^⟦n⟧^[J]) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, (A[i, j]).matVecMul x[j] := by
  show (blockMatVecMul A x)[i] = _
  rw [blockMatVecMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_segmentOf_eq_sum A.layout (toFin i)
    (fun n v => v.matVecMul x[(fromFin n : J)]) fun _ => SmallTensor.Lemmas.matVecMul_zero_left _).trans ?_
  rw [← IndexType.sum_fromFin (n := nJ) fun j : J => (A[i, j]).matVecMul x[j]]
  simp only [getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

/-- Entry `j` of `x *ᵥ A` is `∑ i, (SmallTensor.transpose A[i, j]).matVecMul x[i]`, the sum of the transposed
block products over all rows. The blocks that are not stored contribute `0`. -/
theorem getElem_blockVecMatMul [Fintype I] (x : R^⟦m⟧^[I])
    (A : CsrMatrix R^⟦m, n⟧ I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, (SmallTensor.transpose (A[i, j])).matVecMul x[i] := by
  show (blockVecMatMul x A)[j] = _
  rw [blockVecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, Tensor.Lemmas.Ragged.getElem_scatterAddBlockMatVec,
    Tensor.Lemmas.getElem_ofFlat_replicate_zero, zero_add]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]
  refine (CompressedLayout.Lemmas.sum_indices_eq_sum A.layout (toFin j)
    (fun o v => (SmallTensor.transpose v).matVecMul x[(fromFin o : I)])
    fun _ => SmallTensor.Lemmas.transpose_matVecMul_zero_left _).trans ?_
  rw [← IndexType.sum_fromFin (n := nI) fun i : I => (SmallTensor.transpose (A[i, j])).matVecMul x[i]]
  simp only [getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]


/-- Component `a` of entry `i` of `A *ᵥ x`: `∑ j, ∑ b, A[i, j][a, b] * x[j][b]` (`getElem_blockMatVecMul`, then the
components of a sum and of `SmallTensor.matVecMul`). -/
private theorem getElem_blockMatVecMul_component [Fintype J] (A : CsrMatrix R^⟦m, n⟧ I J) (x : R^⟦n⟧^[J]) (i : I)
    (a : Fin m) :
    (A *ᵥ x)[i][(a : ℕ)] = ∑ j : J, ∑ b : Fin n, (A[i, j])[(a : ℕ), (b : ℕ)] * x[j][(b : ℕ)] := by
  rw [getElem_blockMatVecMul, SmallTensor.Lemmas.getElem_sum]
  exact Finset.sum_congr rfl fun j _ => SmallTensor.Lemmas.getElem_matVecMul_eq_sum _ _ _ a.2

/-- Component `b` of entry `j` of `x *ᵥ A`: `∑ i, ∑ a, x[i][a] * A[i, j][a, b]`. -/
private theorem getElem_blockVecMatMul_component [Fintype I] (x : R^⟦m⟧^[I]) (A : CsrMatrix R^⟦m, n⟧ I J) (j : J)
    (b : Fin n) :
    (x *ᵥ A)[j][(b : ℕ)] = ∑ i : I, ∑ a : Fin m, x[i][(a : ℕ)] * (A[i, j])[(a : ℕ), (b : ℕ)] := by
  rw [getElem_blockVecMatMul, SmallTensor.Lemmas.getElem_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SmallTensor.Lemmas.getElem_matVecMul_eq_sum _ _ _ b.2]
  exact Finset.sum_congr rfl fun a _ => by rw [SmallTensor.Lemmas.getElem_transpose _ _ _ b.2 a.2, mul_comm]

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the blocks of the row `i`,
adding the block products in stored order from `0`. It holds for every `R`, floats included, where
`getElem_blockMatVecMul` needs a commutative ring. -/
theorem getElem_blockMatVecMul_eq_foldSegment (A : CsrMatrix R^⟦m, n⟧ I J)
    (x : R^⟦n⟧^[J]) (i : I) :
    (A *ᵥ x)[i] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] :=
  entry_blockMatVecMul A x i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the blocks of the column
`j`, adding the transposed block products in increasing stored position from `0`. It holds for every `R`, floats
included, where `getElem_blockVecMatMul` needs a commutative ring. -/
theorem getElem_blockVecMatMul_eq_foldInner (x : R^⟦m⟧^[I])
    (A : CsrMatrix R^⟦m, n⟧ I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] :=
  entry_blockVecMatMul x A j

end Fold

/-! ### The scalar matrix of the blocks -/

section Expand

variable [AddZeroClass R]

/-- The entry `((i, a), (j, b))` of the dense expanded matrix is the component `(a, b)` of the dense
block at `(i, j)`. The scalars are an `AddZeroClass` because `0 + v = v` is what is used: `ofCoo`
sums the entries at each position starting from `0`, so a stored scalar `v` reads back as `0 + v`.
At `Float64`, which has no such instance, a stored `-0.0` reads back as `0.0 + -0.0 = 0.0`; every
other value is unchanged. -/
theorem getElem_toDense_expandBlocks (A : CsrMatrix R^⟦m, n⟧ I J) (i : I) (a : Fin m)
    (j : J) (b : Fin n) :
    (toDense A.expandBlocks)[((i, a), (j, b))] = (toDense A)[(i, j)][a, b] := by
  rw [expandBlocks, CsrMatrix.Lemmas.toDense_ofCoo]
  exact Internal.getElem_toDense_scalarEntries A i a j b

/-- The entry `((i, a), (j, b))` of the expanded matrix is the component `(a, b)` of the block
`A[i, j]`, for a scalar with `0 + v = v` (at `Float64` a stored `-0.0` reads back as `0.0`, see
`getElem_toDense_expandBlocks`). -/
theorem getElem_expandBlocks (A : CsrMatrix R^⟦m, n⟧ I J) (i : I) (a : Fin m) (j : J)
    (b : Fin n) : A.expandBlocks[(i, a), (j, b)] = A[i, j][a, b] := by
  have h := getElem_toDense_expandBlocks A i a j b
  rwa [CsrMatrix.Lemmas.getElem_toDense, CsrMatrix.Lemmas.getElem_toDense] at h

end Expand

section Specification

variable [CommRing R] [Star R] [TensorRingOps Ks R] [LawfulTensorRingOps Ks R]

/-- The block product `A *ᵥ x`, flattened, is the dense scalar product of the expanded matrix with
the flattened `x`: entry `(i, a)` of both is `∑ j, ∑ b, A[i, j][a, b] * x[j][b]`. The flattening is
the zero-copy `Tensor.toTensors` followed by `Tensor.uncurry`. An identity of a commutative ring:
the two sides add the same products in different orders (by block, then within the block, against
the row of the scalar matrix), so at `Float64` they agree up to rounding, which the run-time tests
check. -/
theorem toDense_expandBlocks_blockMatVecMul (A : CsrMatrix R^⟦m, n⟧ I J)
    (x : R^⟦n⟧^[J]) :
    toDense A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  Tensor.Lemmas.ext fun (i, a) => by
    let := IndexType.fintype J
    rw [Tensor.Lemmas.getElem_matVecMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_).trans
      (getElem_blockMatVecMul_component A x i a).symm
    rw [getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, CsrMatrix.Lemmas.getElem_toDense]
    rfl

/-- The transposed block product `x *ᵥ A`, flattened, is the dense scalar product of the flattened
`x` with the expanded matrix: entry `(j, b)` of both is `∑ i, ∑ a, x[i][a] * A[i, j][a, b]`. An
identity of a commutative ring, as `toDense_expandBlocks_blockMatVecMul`. -/
theorem blockVecMatMul_toDense_expandBlocks (x : R^⟦m⟧^[I])
    (A : CsrMatrix R^⟦m, n⟧ I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ toDense A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  Tensor.Lemmas.ext fun (j, b) => by
    let := IndexType.fintype I
    rw [Tensor.Lemmas.getElem_vecMatMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_).trans
      (getElem_blockVecMatMul_component x A j b).symm
    rw [getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, CsrMatrix.Lemmas.getElem_toDense]
    rfl

/-- The block product `A *ᵥ x`, flattened, is the sparse scalar product of the expanded matrix with
the flattened `x` (`toDense_expandBlocks_blockMatVecMul` and `CsrMatrix.Lemmas.toDense_matVecMul`). -/
theorem expandBlocks_blockMatVecMul (A : CsrMatrix R^⟦m, n⟧ I J)
    (x : R^⟦n⟧^[J]) :
    A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  (CsrMatrix.Lemmas.toDense_matVecMul _ _).symm.trans (toDense_expandBlocks_blockMatVecMul A x)

/-- The transposed block product `x *ᵥ A`, flattened, is the sparse scalar product of the flattened
`x` with the expanded matrix (`blockVecMatMul_toDense_expandBlocks` and `CsrMatrix.Lemmas.vecMatMul_toDense`). -/
theorem blockVecMatMul_expandBlocks (x : R^⟦m⟧^[I])
    (A : CsrMatrix R^⟦m, n⟧ I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  (CsrMatrix.Lemmas.vecMatMul_toDense _ _).symm.trans (blockVecMatMul_toDense_expandBlocks x A)

end Specification

end CsrMatrix.Lemmas

end BlockProduct

end NumLean
