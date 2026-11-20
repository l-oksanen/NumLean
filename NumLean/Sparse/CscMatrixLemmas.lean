module

public import NumLean.Sparse.CsrCscConversion
public import NumLean.Sparse.CsrMatrixLemmas

/-!
# `CscMatrix`: lemmas

`mk?` accepts exactly the arrays that satisfy the invariant (`mk?_eq_some`, `mk?_eq_none`,
`mk?_isSome_iff`), the facts on the number of stored entries, that `transpose` keeps the pattern
and the values, and the entries of the CSR ↔ CSC conversions (`getElem_toCsc`, `getElem_toCsr`).
-/

@[expose] public section

namespace NumLean

namespace CscMatrix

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
  Nat.mul_comm nJ nI ▸ CsrMatrix.nnz_le A.transpose

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CscMatrix X I J) : A.transpose.nnz = A.nnz := rfl

section Construct

variable [Zero X]

/-- The number of stored entries of `ofCoo x` is the number of distinct positions of `x`. -/
@[simp] theorem nnz_ofCoo [Add X] (x : CooTensor X (I × J)) :
    (ofCoo x : CscMatrix X I J).nnz = (CooTensor.compress (CscMatrix.Internal.transposeCoo x)).nnz :=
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
    (ofCoo x : CscMatrix X I J)[(i, j)] = ∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.getElem_toDense_eq_sum]

end OfCoo

/-- The CSR conversion is the layout compressed by the row index. -/
theorem layout_toCsr [Zero X] (A : CscMatrix X I J) : A.toCsr.layout = A.layout.compressByInner :=
  rfl

/-- The CSR conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsr [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.toCsr[(i, j)] = A[(i, j)] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

theorem ofDense_eq_toCsc [Zero X] [BEq X] (x : Tensor X (I × J)) :
    ofDense x = (CsrMatrix.ofDense x).toCsc := rfl

end CscMatrix

namespace CsrMatrix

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
    A.toCsc[(i, j)] = A[(i, j)] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

end CsrMatrix

end NumLean
