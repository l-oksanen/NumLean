module

public import NumLean.Sparse.CsrCscConversion
public import NumLean.Sparse.CsrMatrixLemmas

/-!
# `CscMatrix`: lemmas

The laws of `Sparse/CscMatrix.lean`, in namespace `CscMatrix.Lemmas`:

* `mk?` accepts exactly the arrays that satisfy the invariant (`mk?_eq_some`, `mk?_eq_none`, `mk?_isSome_iff`),
  and the number of stored entries (`nnz_ofValid`, `nnz_le`, `nnz_toCoo`, …).
* The entry `A[i, j]` and the dense matrix: `getElem_toDense`, `getElem_toDense_index`,
  `getElem_toDense_of_forall_ne`; `col` (`getElem_col`, `getElem_toDense_col`).
* `ofCoo` and `toCoo` (`toDense_ofCoo`, `toDense_toCoo` in `CsrCscConversion.lean`).
* The values of a fixed pattern (`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).
* The conversions: `CscMatrix.Lemmas.getElem_toCsr` and `CsrMatrix.Lemmas.getElem_toCsc` (the entries of the
  conversions are those of `A`, for every `X`), and that `transpose` keeps the pattern and the values.
-/

@[expose] public section

namespace NumLean

namespace CscMatrix.Lemmas

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {k : Nat}

/-- Arrays that satisfy the invariant make a matrix. -/
theorem mk?_eq_some (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nI pointers indices) :
    (mk? pointers indices values : Option (CscMatrix X I J)) =
      some (ofValid pointers indices values h) := by
  simp [mk?, CompressedLayout.mk?, h, ofValid]

/-- Arrays that do not satisfy the invariant make no matrix. -/
theorem mk?_eq_none (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : ¬ CompressedPattern.Valid nI pointers indices) :
    (mk? pointers indices values : Option (CscMatrix X I J)) = none := by
  simp [mk?, CompressedLayout.mk?, h]

theorem mk?_isSome_iff (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) :
    (mk? pointers indices values : Option (CscMatrix X I J)).isSome ↔
      CompressedPattern.Valid nI pointers indices := by
  by_cases h : CompressedPattern.Valid nI pointers indices
  · simp [mk?_eq_some _ _ _ h, h]
  · simp [mk?_eq_none _ _ _ h, h]

@[simp] theorem nnz_ofValid (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nI pointers indices) :
    (ofValid pointers indices values h : CscMatrix X I J).nnz = k := rfl

/-- A matrix built by `mk?` has as many stored entries as the arrays. -/
theorem nnz_of_mk?_eq_some {pointers : IndexArray (nJ + 1)} {indices : IndexArray k}
    {values : Tensor X (Fin k)} {A : CscMatrix X I J} (h : mk? pointers indices values = some A) :
    A.nnz = k := by
  by_cases hv : CompressedPattern.Valid nI pointers indices
  · rw [mk?_eq_some _ _ _ hv] at h
    cases h
    rfl
  · rw [mk?_eq_none _ _ _ hv] at h
    cases h

/-- The last column pointer is the number of stored entries. -/
theorem getElem_pointers_last (A : CscMatrix X I J) : A.pointers[nJ] = A.nnz :=
  A.pattern.getElem_pointers_last

/-- The number of stored entries is at most `nI * nJ`. -/
theorem nnz_le (A : CscMatrix X I J) : A.nnz ≤ nI * nJ :=
  Nat.mul_comm nJ nI ▸ CsrMatrix.Lemmas.nnz_le A.transpose

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CscMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-! ### The entry and the dense matrix -/

section Get

variable [Zero X]

theorem getElem_eq_get (A : CscMatrix X I J) (i : I) (j : J) : A[i, j] = A.get i j := rfl

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CscMatrix X I J) (i : I) (j : J) :
    (toDense A)[i, j] = A[i, j] := by
  rw [toDense]
  exact Tensor.Lemmas.getElem_ofFn _ _

/-- The entry of the dense matrix at a stored position `k` of the column `c` is `values[k]`. -/
theorem getElem_toDense_index (A : CscMatrix X I J) (c : Fin nJ) (k : Fin A.nnz)
    (h1 : A.pattern.start c ≤ k.1) (h2 : k.1 < A.pattern.stop c) :
    (toDense A)[(fromFin ⟨A.indices[k], A.pattern.bounded k⟩ : I), (fromFin c : J)] =
      A.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  exact CompressedLayout.Internal.get_eq_values A.layout c k h1 h2 (A.pattern.bounded k)

/-- A position with no stored entry in its column holds `0`: no stored entry of the column `toFin j` has
the row index `toFin i`. -/
theorem getElem_toDense_of_forall_ne (A : CscMatrix X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, A.pattern.start (toFin j) ≤ k.1 → k.1 < A.pattern.stop (toFin j) →
      A.indices[k] ≠ (toFin i).1) : (toDense A)[i, j] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  exact CompressedLayout.Internal.get_eq_zero A.layout _ _ h

/-! ### Columns -/

/-- The entry of the column `j` at `i` is `A[i, j]`. -/
theorem getElem_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (A.col j : SparseVector X I)[i] = A[i, j] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin j) i

/-- The dense vector of the column `j` is the column `j` of the dense matrix. -/
theorem getElem_toDense_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.col j : SparseVector X I))[i] = (toDense A)[i, j] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_col, getElem_toDense]

/-! ### From COO -/

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    calc (toDense (ofCoo x))[i, j] =
          (CsrMatrix.toDense (CsrMatrix.ofCoo x.transpose))[j, i] := by
            rw [getElem_toDense, CsrMatrix.Lemmas.getElem_toDense]; rfl
      _ = (CooTensor.toDense x.transpose)[(j, i)] := by rw [CsrMatrix.Lemmas.toDense_ofCoo]
      _ = (CooTensor.toDense x)[i, j] := CooTensor.Lemmas.getElem_toDense_transpose x j i

end Get

/-! ### The values of a fixed pattern -/

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero X] [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : CscMatrix X I J) = 0 :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_zero]
    exact CompressedLayout.Lemmas.get_zero (toFin j) (toFin i)

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K) (A : CscMatrix X I J) :
    toDense (c • A) = c • toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense]
    exact CompressedLayout.Lemmas.get_smul c A.layout (toFin j) (toFin i)

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (A : CscMatrix X I J) :
    toDense (-A) = -toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense]
    exact CompressedLayout.Lemmas.get_neg A.layout (toFin j) (toFin i)

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (A B : CscMatrix X I J)
    (h : A.pattern = B.pattern) : toDense (A.addSamePattern B h) = toDense A + toDense B :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_addSamePattern A.layout B.layout h (toFin j) (toFin i)

end Ops

section Construct

variable [Zero X]

/-- The number of stored entries of `ofCoo x` is the number of distinct positions of `x`. -/
@[simp] theorem nnz_ofCoo [Add X] (x : CooTensor X (I × J)) :
    (ofCoo x : CscMatrix X I J).nnz = (CooTensor.compress x.transpose).nnz :=
  rfl

omit [Zero X] in
@[simp] theorem nnz_toCoo (A : CscMatrix X I J) : A.toCoo.nnz = A.nnz := rfl

omit [Zero X] in
/-- The entries of `toCoo A` are the values of `A`. -/
@[simp] theorem values_toCoo (A : CscMatrix X I J) : A.toCoo.values = A.values := rfl

end Construct

section OfCoo

variable [AddCommMonoid X]

/-- The entry of `ofCoo x` is the sum of the values of the triples at that position. -/
theorem getElem_ofCoo (x : CooTensor X (I × J)) (i : I) (j : J) :
    (ofCoo x : CscMatrix X I J)[i, j] = ∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.Lemmas.getElem_toDense_eq_sum]

end OfCoo

/-- The CSR conversion is the layout compressed by the row index. -/
theorem layout_toCsr [Zero X] (A : CscMatrix X I J) : A.toCsr.layout = A.layout.compressByInner :=
  rfl

/-- The CSR conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsr [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.toCsr[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

theorem ofDense_eq_toCsc [Zero X] [BEq X] (x : Tensor X (I × J)) :
    ofDense x = (CsrMatrix.ofDense x).toCsc := rfl

end CscMatrix.Lemmas

namespace CsrMatrix.Lemmas

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CsrMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-- The transpose has the same pattern, with the columns as the segments. -/
theorem pattern_transpose (A : CsrMatrix X I J) : A.transpose.pattern = A.pattern := rfl

/-- The CSC conversion is the layout compressed by the column index. -/
theorem layout_toCsc [Zero X] (A : CsrMatrix X I J) : A.toCsc.layout = A.layout.compressByInner :=
  rfl

/-- The CSC conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsc [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toCsc[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

end CsrMatrix.Lemmas

end NumLean
