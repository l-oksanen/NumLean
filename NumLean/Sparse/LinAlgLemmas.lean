module

public import NumLean.Sparse.LinAlg
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec

/-!
# Products of sparse matrices: lemmas

The laws of `Sparse/LinAlg.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`, in its two sections. In each, the sums
come first, then the folds for every scalar type:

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

namespace CsrMatrix.Lemmas

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
  rfl

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun i => x[i])]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => B[(j, l)])]
  rfl

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldSegment (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in increasing stored position (row by row) from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldInner (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul]
  exact Tensor.Lemmas.getElem_ofFn _ j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldSegment (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul]
  exact Tensor.Lemmas.getElem_ofFn _ (i, l)

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CsrMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    rw [Tensor.Lemmas.getElem_matMul, getElem_matMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

end Dense

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
  rfl

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun i => x[i])]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => B[(j, l)])]
  rfl

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldInner (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldSegment (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul]
  exact Tensor.Lemmas.getElem_ofFn _ j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldInner (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul]
  exact Tensor.Lemmas.getElem_ofFn _ (i, l)

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CscMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CscMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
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

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j].matVecMul x[j]`, the sum of the block products over all columns. The
blocks that are not stored contribute `0`. -/
theorem getElem_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, (A[i, j]).matVecMul x[j] := by
  show (blockMatVecMul A x)[i] = _
  rw [blockMatVecMul, Tensor.Lemmas.getElem_ofFn, NumLean.Internal.foldSegment_matVecMul_eq_sum (y := fun j => x[j])]
  rfl

/-- Entry `j` of `x *ᵥ A` is `∑ i, (SmallTensor.transpose A[i, j]).matVecMul x[i]`, the sum of the transposed
block products over all rows. The blocks that are not stored contribute `0`. -/
theorem getElem_blockVecMatMul (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, (SmallTensor.transpose (A[i, j])).matVecMul x[i] := by
  show (blockVecMatMul x A)[j] = _
  rw [blockVecMatMul, Tensor.Lemmas.getElem_ofFn,
    NumLean.Internal.foldInner_transpose_matVecMul_eq_sum (y := fun i => x[i])]
  rfl

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the blocks of the row `i`,
adding the block products in stored order from `0`. It holds for every `R`, floats included, where
`getElem_blockMatVecMul` needs a commutative ring. -/
theorem getElem_blockMatVecMul_eq_foldSegment (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) (i : I) :
    (A *ᵥ x)[i] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] := by
  show (blockMatVecMul A x)[i] = _
  rw [blockMatVecMul]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the blocks of the column
`j`, adding the transposed block products in increasing stored position from `0`. It holds for every `R`, floats
included, where `getElem_blockVecMatMul` needs a commutative ring. -/
theorem getElem_blockVecMatMul_eq_foldInner (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] := by
  show (blockVecMatMul x A)[j] = _
  rw [blockVecMatMul]
  exact Tensor.Lemmas.getElem_ofFn _ j

end Fold

/-! ### The scalar matrix of the blocks -/

section Expand

variable [AddZeroClass R]

/-- The entry `((i, a), (j, b))` of the dense expanded matrix is the component `(a, b)` of the dense
block at `(i, j)`. The scalars are an `AddZeroClass` because `0 + v = v` is what is used: `ofCoo`
sums the entries at each position starting from `0`, so a stored scalar `v` reads back as `0 + v`.
At `Float64`, which has no such instance, a stored `-0.0` reads back as `0.0 + -0.0 = 0.0`; every
other value is unchanged. -/
theorem getElem_toDense_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m)
    (j : J) (b : Fin n) :
    (toDense A.expandBlocks)[((i, a), (j, b))] = (toDense A)[(i, j)][a, b] := by
  rw [expandBlocks, CsrMatrix.Lemmas.toDense_ofCoo]
  exact Internal.getElem_toDense_scalarEntries A i a j b

/-- The entry `((i, a), (j, b))` of the expanded matrix is the component `(a, b)` of the block
`A[i, j]`, for a scalar with `0 + v = v` (at `Float64` a stored `-0.0` reads back as `0.0`, see
`getElem_toDense_expandBlocks`). -/
theorem getElem_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m) (j : J)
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
theorem toDense_expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    toDense A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  Tensor.Lemmas.ext fun (i, a) => by
    rw [Tensor.Lemmas.getElem_matVecMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor, getElem_blockMatVecMul_eq_foldSegment]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_).trans
      (Internal.getElem_foldSegment_matVecMul A.layout (toFin i) (fun j => x[j]) a).symm
    rw [getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, CsrMatrix.Lemmas.getElem_toDense]
    rfl

/-- The transposed block product `x *ᵥ A`, flattened, is the dense scalar product of the flattened
`x` with the expanded matrix: entry `(j, b)` of both is `∑ i, ∑ a, x[i][a] * A[i, j][a, b]`. An
identity of a commutative ring, as `toDense_expandBlocks_blockMatVecMul`. -/
theorem blockVecMatMul_toDense_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ toDense A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  Tensor.Lemmas.ext fun (j, b) => by
    rw [Tensor.Lemmas.getElem_vecMatMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor, getElem_blockVecMatMul_eq_foldInner]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_).trans
      (Internal.getElem_foldInner_transpose_matVecMul A.layout (toFin j) (fun i => x[i]) b).symm
    rw [getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, CsrMatrix.Lemmas.getElem_toDense]
    rfl

/-- The block product `A *ᵥ x`, flattened, is the sparse scalar product of the expanded matrix with
the flattened `x` (`toDense_expandBlocks_blockMatVecMul` and `CsrMatrix.Lemmas.toDense_matVecMul`). -/
theorem expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  (CsrMatrix.Lemmas.toDense_matVecMul _ _).symm.trans (toDense_expandBlocks_blockMatVecMul A x)

/-- The transposed block product `x *ᵥ A`, flattened, is the sparse scalar product of the flattened
`x` with the expanded matrix (`blockVecMatMul_toDense_expandBlocks` and `CsrMatrix.Lemmas.vecMatMul_toDense`). -/
theorem blockVecMatMul_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  (CsrMatrix.Lemmas.vecMatMul_toDense _ _).symm.trans (blockVecMatMul_toDense_expandBlocks x A)

end Specification

end CsrMatrix.Lemmas

end BlockProduct

end NumLean
