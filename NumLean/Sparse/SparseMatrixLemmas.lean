/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseMatrix
public import NumLean.Sparse.CooTensorLemmas
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.SparseMatrix.Linear

/-!
# `SparseMatrix`: lemmas

The laws of `Sparse/SparseMatrix.lean`, in namespace `SparseMatrix.Lemmas`, stated once for both orientations (`o` is
`.rows` for `CsrMatrix`, `.cols` for `CscMatrix`); a proof matches on `o` only where the two layouts differ.

* `mk?` accepts exactly the tables of checked pointers and indices that are increasing in every segment
  (`mk?_eq_some`, `mk?_eq_none`, `mk?_isSome_iff`), and the number of stored entries (`nnz_ofValid`,
  `nnz_of_mk?_eq_some`, `getElem_pointers_last`, `nnz_le`, `nnz_toCoo`, …).
* The entry `A[i, j]` and the dense matrix: `getElem_toDense`; the stored entry `k` is `A[A.rowOf k, A.colOf k] =
  A.values[k]` (`getElem_rowOf_colOf`, `getElem_toDense_rowOf_colOf`), and a position that no stored entry has holds `0`
  (`getElem_toDense_of_forall_ne`).
* `positions` and `toCoo`: `getElem_positions` (the position of the stored entry `k` is `toFin (A.rowOf k, A.colOf k)`),
  `getElem_positions_table`, `eq_of_positions_eq` (two stored entries at the same position are equal), `toDense_toCoo`,
  `values_toCoo`.
* `getElem_eq_get` (`A[i, j]` is `A.get i j`) and `size_valuesData` (the flat values hold `nnz * nX` scalars).
* The constructions `ofSparseVector`, `ofDense` and `ofCoo`: `getElem_ofSparseVector`, `toDense_ofSparseVector`,
  `toDense_ofDense`, `toDense_ofCoo`, `getElem_ofCoo`, and the number of stored entries (`nnz_ofSparseVector`,
  `nnz_ofDense`, `nnz_ofCoo`).
* The values of a fixed pattern (`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).
* The folds: `foldStored_pred_iff`, `foldRow_pred_iff`, `foldCol_pred_iff` say when a fold that keeps a predicate
  satisfies it, in the stored entries `k` read as `A.rowOf k`, `A.colOf k`, `A.values[k]` (the layout lemmas are
  `CompressedLayout.Lemmas.foldSegment_pred_iff`, `foldInner_pred_iff`, `foldStored_pred_iff`,
  `Tensor/CompressedLemmas.lean`).
* Orientation-specific, stated on `CsrMatrix` or `CscMatrix`: `getElem_row`, `getElem_toDense_row`,
  `getElem_toSparseVector`, `toDense_toSparseVector`, `toLinear_ofSparseVector` (rows), `getElem_col`,
  `getElem_toDense_col` (columns).
-/

@[expose] public section

namespace NumLean

namespace SparseMatrix.Lemmas

universe u v w y

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {k : Nat}

/-! ### The orientation helpers

`outerIndex`, `innerIndex` place an entry `(i, j)` in the layout and `rowIndex`, `colIndex` read it back. -/

private theorem outerIndex_rowIndex_colIndex (o : Orientation) (a : Fin (o.outer nI nJ)) (b : Fin (o.inner nI nJ)) :
    o.outerIndex (o.rowIndex a b) (o.colIndex a b) = a ∧ o.innerIndex (o.rowIndex a b) (o.colIndex a b) = b := by
  cases o <;> exact ⟨rfl, rfl⟩

private theorem rowIndex_colIndex_outerIndex_innerIndex (o : Orientation) (i : Fin nI) (j : Fin nJ) :
    o.rowIndex (o.outerIndex i j) (o.innerIndex i j) = i ∧ o.colIndex (o.outerIndex i j) (o.innerIndex i j) = j := by
  cases o <;> exact ⟨rfl, rfl⟩

/-! ### Construction and the number of stored entries -/

/-- Checked pointers and indices that are increasing in every segment make a matrix: `mk?` of their tables. -/
theorem mk?_eq_some (pointers : Tensor.Offsets (o.outer nI nJ) k) (indices : Tensor.LookupMap k (o.inner nI nJ))
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (mk? pointers.table indices.table values : Option (SparseMatrix o X I J)) =
      some (ofValid pointers indices values h) := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_some pointers indices values h, ofValid]

/-- Arrays that are not the tables of checked pointers and indices that are increasing in every segment make no
matrix. -/
theorem mk?_eq_none (pointers : IndexArray (o.outer nI nJ + 1)) (indices : IndexArray k)
    (values : X^[k])
    (h : ∀ (p : Tensor.Offsets (o.outer nI nJ) k) (i : Tensor.LookupMap k (o.inner nI nJ)), p.table = pointers →
      i.table = indices → ¬ CompressedPattern.SortedSegments p i) :
    (mk? pointers indices values : Option (SparseMatrix o X I J)) = none := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_none pointers indices values h]

theorem mk?_isSome_iff (pointers : IndexArray (o.outer nI nJ + 1)) (indices : IndexArray k)
    (values : X^[k]) :
    (mk? pointers indices values : Option (SparseMatrix o X I J)).isSome ↔
      ∃ (p : Tensor.Offsets (o.outer nI nJ) k) (i : Tensor.LookupMap k (o.inner nI nJ)), p.table = pointers ∧
        i.table = indices ∧ CompressedPattern.SortedSegments p i := by
  constructor
  · intro h
    by_contra hne
    rw [mk?_eq_none pointers indices values fun p i hp hi hs => hne ⟨p, i, hp, hi, hs⟩] at h
    exact absurd h (by simp)
  · rintro ⟨p, i, rfl, rfl, hs⟩
    simp [mk?_eq_some p i values hs]

@[simp] theorem nnz_ofValid (pointers : Tensor.Offsets (o.outer nI nJ) k) (indices : Tensor.LookupMap k (o.inner nI nJ))
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (ofValid pointers indices values h : SparseMatrix o X I J).nnz = k := rfl

/-- A matrix built by `mk?` has as many stored entries as the arrays. -/
theorem nnz_of_mk?_eq_some {pointers : IndexArray (o.outer nI nJ + 1)} {indices : IndexArray k}
    {values : X^[k]} {A : SparseMatrix o X I J} (h : mk? pointers indices values = some A) :
    A.nnz = k := by
  have hsome : (mk? pointers indices values : Option (SparseMatrix o X I J)).isSome := by rw [h]; rfl
  obtain ⟨p, i, rfl, rfl, hs⟩ := (mk?_isSome_iff pointers indices values).1 hsome
  rw [mk?_eq_some p i values hs] at h
  cases h
  rfl

/-- The last segment pointer is the number of stored entries. -/
theorem getElem_pointers_last (A : SparseMatrix o X I J) : A.pointers.table[o.outer nI nJ] = A.nnz :=
  A.pointers.getElem_last

/-! ### The positions of the stored entries -/

/-- The position of the stored entry `k` is `segmentOf k * outerStride + indices[k] * innerStride`. -/
theorem getElem_positions_table (A : SparseMatrix o X I J) (k : Fin A.nnz) :
    A.positions.table[k] =
      (A.pointers.segmentOf k).1 * o.outerStride nJ + A.indices.table[k] * o.innerStride nJ :=
  CompressedPattern.Internal.getElem_linearCompiled A.pattern _ _ _ (position_lt A) k

/-- The row-major position of the stored entry `k` is that of its row and column. -/
theorem getElem_positions (A : SparseMatrix o X I J) (k : Fin A.nnz) :
    A.positions.get k = toFin (A.rowOf k, A.colOf k) := by
  apply Fin.ext
  show A.positions.table[k] = _
  rw [getElem_positions_table, IndexType.val_toFin_pair, rowOf, colOf, IndexType.toFin_fromFin,
    IndexType.toFin_fromFin]
  cases o
  · simp [Orientation.outerStride, Orientation.innerStride, Orientation.rowIndex, Orientation.colIndex,
      Tensor.LookupMap.get]
  · simp only [Orientation.outerStride, Orientation.innerStride, Orientation.rowIndex, Orientation.colIndex,
      Tensor.LookupMap.get]
    rw [Nat.mul_one, Nat.add_comm]

/-- Two stored entries at one row-major position are the same entry. -/
theorem eq_of_positions_eq (A : SparseMatrix o X I J) {a b : Fin A.nnz} (h : A.positions.table[a] = A.positions.table[b]) :
    a = b := by
  rw [getElem_positions_table, getElem_positions_table] at h
  exact Internal.eq_of_position_eq (I := I) (J := J) A.pattern (o.outerStride nJ) (o.innerStride nJ) (position_lt A)
    (fun ij => o.outerIndex (toFin ij.1) (toFin ij.2)) (fun ij => o.innerIndex (toFin ij.1) (toFin ij.2))
    (position_eq_iff A) h

/-- The number of stored entries is at most `nI * nJ`: the positions are distinct and below it. -/
theorem nnz_le (A : SparseMatrix o X I J) : A.nnz ≤ nI * nJ := by
  have hinj : Function.Injective fun k : Fin A.nnz => A.positions.get k := fun a b e =>
    eq_of_positions_eq A (congrArg Fin.val e)
  simpa using Fintype.card_le_of_injective _ hinj

/-! ### The entry and the dense matrix -/

section Get

variable [Zero X]

theorem getElem_eq_get (A : SparseMatrix o X I J) (i : I) (j : J) : A[i, j] = A.get i j := rfl

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : SparseMatrix o X I J) (i : I) (j : J) :
    (toDense A)[i, j] = A[i, j] := by
  rw [toDense]
  exact Tensor.Lemmas.getElem_ofFn _ _

/-- **The entry at a stored position.** The stored entry `k` is the entry of the matrix at its row `A.rowOf k` and its
column `A.colOf k`. -/
theorem getElem_rowOf_colOf (A : SparseMatrix o X I J) (k : Fin A.nnz) : A[A.rowOf k, A.colOf k] = A.values[k] := by
  rw [getElem_eq_get, get, rowOf, colOf, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  obtain ⟨h1, h2⟩ := outerIndex_rowIndex_colIndex o (A.pointers.segmentOf k) (A.indices.get k)
  rw [h1, h2]
  exact CompressedLayout.Internal.get_eq_values A.layout _ k (Tensor.Lemmas.Offsets.start_segmentOf_le _ k)
    (Tensor.Lemmas.Offsets.lt_finish_segmentOf _ k) (A.indices.bounded k)

/-- The entry of the dense matrix at a stored position `k` is `values[k]`. -/
theorem getElem_toDense_rowOf_colOf (A : SparseMatrix o X I J) (k : Fin A.nnz) :
    (toDense A)[A.rowOf k, A.colOf k] = A.values[k] := by
  rw [getElem_toDense, getElem_rowOf_colOf]

/-- A position that no stored entry has holds `0`. -/
theorem getElem_toDense_of_forall_ne (A : SparseMatrix o X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, (A.rowOf k, A.colOf k) ≠ (i, j)) : (toDense A)[i, j] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  refine CompressedLayout.Internal.get_eq_zero A.layout _ _ fun k h1 h2 hk => h k ?_
  have hs : A.pointers.segmentOf k = o.outerIndex (toFin i) (toFin j) :=
    (Tensor.Lemmas.Offsets.segmentOf_eq_iff _ k _).2 ⟨h1, h2⟩
  have hi : A.indices.get k = o.innerIndex (toFin i) (toFin j) := Fin.ext hk
  obtain ⟨hr, hc⟩ := rowIndex_colIndex_outerIndex_innerIndex o (toFin i) (toFin j)
  rw [rowOf, colOf, hs, hi, hr, hc]
  simp

/-! ### `toCoo` -/

section ToCoo

omit [Zero X] in
@[simp] theorem nnz_toCoo (A : SparseMatrix o X I J) : A.toCoo.nnz = A.nnz := rfl

omit [Zero X] in
/-- The entries of `toCoo A` are the values of `A`. -/
@[simp] theorem values_toCoo (A : SparseMatrix o X I J) : A.toCoo.values = A.values := rfl

variable [Add X] [RingOps K] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each entry
to `0`, so this needs `0 + a = a`, given by the flat laws. It is not exact bit for bit at `Float64`: a stored
`-0.0` is read back as `0.0 + -0.0 = 0.0`, so the round trips through `toCoo` are exact only up to the laws. -/
theorem toDense_toCoo (A : SparseMatrix o X I J) : CooTensor.toDense A.toCoo = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CooTensor.Lemmas.getElem_toDense]
    have hpos : ∀ k' : Fin A.nnz, A.positions.table[k'] = (toFin (A.rowOf k', A.colOf k')).1 := fun k' =>
      congrArg Fin.val (getElem_positions A k')
    by_cases h : ∃ k : Fin A.nnz, A.rowOf k = i ∧ A.colOf k = j
    · obtain ⟨k, hr, hc⟩ := h
      have hk : A.positions.table[k] = (toFin (i, j)).1 := by rw [hpos k, hr, hc]
      have hu : ∀ k' : Fin A.nnz, A.positions.table[k'] = (toFin (i, j)).1 ↔ k' = k := fun k' =>
        ⟨fun e => eq_of_positions_eq A (e.trans hk.symm), fun e => e ▸ hk⟩
      refine (CooTensor.Internal.condFold_of_unique A.toCoo.indices.table A.toCoo.values (toFin (i, j)).1 k hu 0).trans ?_
      rw [HasFlatRepr.zero_add_of_flat, ← hr, ← hc, getElem_toDense_rowOf_colOf]
      rfl
    · have hne : ∀ k : Fin A.nnz, (A.rowOf k, A.colOf k) ≠ (i, j) := fun k hk =>
        h ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
      refine (CooTensor.Internal.condFold_of_forall_ne A.toCoo.indices.table A.toCoo.values (toFin (i, j)).1
        (fun k e => hne k ?_) 0).trans (getElem_toDense_of_forall_ne A i j hne).symm
      have e' : toFin (A.rowOf k, A.colOf k) = toFin (i, j) := Fin.ext ((hpos k).symm.trans e)
      have := congrArg (fromFin (I := I × J)) e'
      rwa [IndexType.fromFin_toFin, IndexType.fromFin_toFin] at this

end ToCoo

/-! ### Rows and columns

`row` of a `CsrMatrix` and `col` of a `CscMatrix` copy one segment; `toSparseVector` reads a `CsrMatrix` as a sparse
vector over `I × J`. -/

section Segments

variable [HasDefaultFlatRepr K Ks]

/-- The entry of the row `i` at `j` is `A[i, j]`. -/
theorem getElem_row (A : CsrMatrix X I J) (i : I) (j : J) : (A.row i : SparseVector X J)[j] = A[i, j] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin i) j

/-- The dense vector of the row `i` is the row `i` of the dense matrix. -/
theorem getElem_toDense_row (A : CsrMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.row i : SparseVector X J))[j] = (toDense A)[i, j] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_row, getElem_toDense]

/-- The entry of the column `j` at `i` is `A[i, j]`. -/
theorem getElem_col (A : CscMatrix X I J) (i : I) (j : J) : (A.col j : SparseVector X I)[i] = A[i, j] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin j) i

/-- The dense vector of the column `j` is the column `j` of the dense matrix. -/
theorem getElem_toDense_col (A : CscMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.col j : SparseVector X I))[i] = (toDense A)[i, j] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_col, getElem_toDense]

end Segments

/-- The matrix by rows as a sparse vector has the entries of the matrix. -/
theorem getElem_toSparseVector (A : CsrMatrix X I J) (i : I) (j : J) : A.toSparseVector[i, j] = A[i, j] :=
  (CompressedLayout.Internal.get_toFin_eq_getElem_toLinear A.layout i j).symm

/-- The scatter that `toDense` runs on the matrix by rows as a sparse vector is the dense matrix. -/
theorem toDense_toSparseVector (A : CsrMatrix X I J) : SparseVector.toDense A.toSparseVector = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toSparseVector, getElem_toDense]

/-! ### Constructions -/

/-- The entry of the matrix of a sparse vector at `(i, j)` is the entry of the vector. -/
theorem getElem_ofSparseVector (v : SparseVector X (I × J)) (i : I) (j : J) :
    (ofSparseVector v : SparseMatrix o X I J)[i, j] = v[i, j] := by
  cases o
  · exact CompressedLayout.Internal.get_toFin_ofLinear v.pattern v.values i j
  · show (CompressedLayout.ofLinear (nOuter := nI) (nInner := nJ) v.pattern v.values).compressByInner.get
      (toFin j) (toFin i) = _
    rw [CompressedLayout.Lemmas.get_compressByInner]
    exact CompressedLayout.Internal.get_toFin_ofLinear v.pattern v.values i j

/-- The linear pattern of the matrix by rows of a sparse vector is the pattern of the vector. -/
theorem toLinear_ofSparseVector (v : SparseVector X (I × J)) :
    (ofSparseVector v : CsrMatrix X I J).pattern.toLinear = v.pattern :=
  CompressedPattern.Lemmas.toLinear_ofLinear v.pattern

/-- The dense matrix of the matrix of a sparse vector is the dense tensor of the vector. -/
theorem toDense_ofSparseVector (v : SparseVector X (I × J)) :
    toDense (ofSparseVector v : SparseMatrix o X I J) = SparseVector.toDense v :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toDense, getElem_ofSparseVector]

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : X^[I, J]) : toDense (ofDense x : SparseMatrix o X I J) = x :=
  (toDense_ofSparseVector _).trans (SparseVector.Lemmas.toDense_ofDense x)

/-- The matrix by rows of a COO tensor has the dense tensor of the tensor. -/
private theorem toDense_ofCoo_rows [Add X] (x : CooTensor X (I × J)) :
    toDense (ofCoo x : SparseMatrix .rows X I J) = CooTensor.toDense x :=
  (toDense_ofSparseVector _).trans (CooTensor.Lemmas.toDense_toSparseVector x)

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) :
    toDense (ofCoo x : SparseMatrix o X I J) = CooTensor.toDense x := by
  cases o
  · exact toDense_ofCoo_rows x
  · refine Tensor.Lemmas.ext fun ij => ?_
    obtain ⟨i, j⟩ := ij
    calc (toDense (ofCoo x : SparseMatrix .cols X I J))[i, j] =
          (toDense (ofCoo x.transpose : SparseMatrix .rows X J I))[j, i] := by
            rw [getElem_toDense, getElem_toDense]; rfl
      _ = (CooTensor.toDense x.transpose)[(j, i)] := by rw [toDense_ofCoo_rows]
      _ = (CooTensor.toDense x)[i, j] := CooTensor.Lemmas.getElem_toDense_transpose x j i

/-- The number of stored entries of `ofSparseVector v` is that of `v`. -/
@[simp] theorem nnz_ofSparseVector (v : SparseVector X (I × J)) :
    (ofSparseVector v : SparseMatrix o X I J).nnz = v.nnz := by
  cases o
  · rfl
  · exact CompressedLayout.Lemmas.nnz_compressByInner _

@[simp] theorem nnz_ofDense [BEq X] (x : X^[I, J]) :
    (ofDense x : SparseMatrix o X I J).nnz = (SparseVector.ofDense x).nnz :=
  nnz_ofSparseVector _

/-- The number of stored entries of `ofCoo x` is the number of distinct positions of `x`. -/
@[simp] theorem nnz_ofCoo [Add X] (x : CooTensor X (I × J)) :
    (ofCoo x : SparseMatrix o X I J).nnz = (CooTensor.compress x).nnz := by
  cases o
  · rfl
  · exact CooTensor.Lemmas.nnz_compress_transpose x

end Get

section OfCoo

variable [AddCommMonoid X]

/-- The entry of `ofCoo x` is the sum of the values of the triples at that position. -/
theorem getElem_ofCoo (x : CooTensor X (I × J)) (i : I) (j : J) :
    (ofCoo x : SparseMatrix o X I J)[i, j] = ∑ k : Fin x.nnz with x.indices.table[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.Lemmas.getElem_toDense_eq_sum]

end OfCoo

/-! ### The values of a fixed pattern -/

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero X] [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : SparseMatrix o X I J) = 0 :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_zero]
    exact CompressedLayout.Lemmas.get_zero (o.outerIndex (toFin i) (toFin j)) (o.innerIndex (toFin i) (toFin j))

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K) (A : SparseMatrix o X I J) :
    toDense (c • A) = c • toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense]
    exact CompressedLayout.Lemmas.get_smul c A.layout (o.outerIndex (toFin i) (toFin j))
      (o.innerIndex (toFin i) (toFin j))

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (A : SparseMatrix o X I J) :
    toDense (-A) = -toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense]
    exact CompressedLayout.Lemmas.get_neg A.layout (o.outerIndex (toFin i) (toFin j))
      (o.innerIndex (toFin i) (toFin j))

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (A B : SparseMatrix o X I J)
    (h : A.pattern = B.pattern) : toDense (A.addSamePattern B h) = toDense A + toDense B :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_addSamePattern A.layout B.layout h (o.outerIndex (toFin i) (toFin j))
      (o.innerIndex (toFin i) (toFin j))

end Ops

/-! ### Foreign code -/

theorem size_valuesData (A : SparseMatrix o X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

/-! ### The folds

A fold that keeps a predicate `P` exactly when the entry passes a test `Q` satisfies `P` at the end iff its start does and
every entry that the fold visits passes `Q`: all the stored entries (`foldStored_pred_iff`), those of a row
(`foldRow_pred_iff`), those of a column (`foldCol_pred_iff`), each entry `k` being read as the row `A.rowOf k`, the column
`A.colOf k` and the value `A.values[k]`. The statements do not say how the layout orders the visit. -/

section Folds

variable {σ : Type y}

private theorem fromFin_eq_iff {α : Type _} {n : Nat} [IndexType α n] (x : Fin n) (a : α) :
    (fromFin x : α) = a ↔ x = toFin a :=
  ⟨fun h => by rw [← h, IndexType.toFin_fromFin], fun h => by rw [h, IndexType.fromFin_toFin]⟩

/-- A fold over all the stored entries satisfies `P` iff its start does and every stored entry passes `Q`. -/
theorem foldStored_pred_iff (A : SparseMatrix o X I J) (P : σ → Prop) (Q : I → J → X → Prop)
    (g : σ → I → J → X → σ) (hg : ∀ (a : σ) (i : I) (j : J) (v : X), P (g a i j v) ↔ P a ∧ Q i j v) (a : σ) :
    P (A.foldStored a g) ↔ P a ∧ ∀ k : Fin A.nnz, Q (A.rowOf k) (A.colOf k) A.values[k] := by
  unfold foldStored
  rw [CompressedLayout.Lemmas.foldStored_pred_iff A.layout P
    (fun a' b v => Q (fromFin (o.rowIndex a' b)) (fromFin (o.colIndex a' b)) v) _ (fun a' a'' b v => hg _ _ _ _) a]
  refine and_congr_right fun _ => ⟨fun h k => h _ k (Tensor.Lemmas.Offsets.start_segmentOf_le _ k)
    (Tensor.Lemmas.Offsets.lt_finish_segmentOf _ k), fun h a' k h1 h2 => ?_⟩
  have hs : A.pointers.segmentOf k = a' := (Tensor.Lemmas.Offsets.segmentOf_eq_iff _ k _).2 ⟨h1, h2⟩
  subst hs
  exact h k

/-- `foldSegment_pred_iff` for the segment `s` of a matrix: the stored entries `k` with `segmentOf k = s`. -/
private theorem foldSegment_pred_iff_stored (A : SparseMatrix o X I J) (s : Fin (o.outer nI nJ)) (P : σ → Prop)
    (Q : Fin (o.inner nI nJ) → X → Prop) (g : σ → Fin (o.inner nI nJ) → X → σ)
    (hg : ∀ (a : σ) (n : Fin (o.inner nI nJ)) (v : X), P (g a n v) ↔ P a ∧ Q n v) (a : σ) :
    P (A.layout.foldSegment s a g) ↔
      P a ∧ ∀ k : Fin A.nnz, A.pointers.segmentOf k = s → Q (A.indices.get k) A.values[k] := by
  rw [CompressedLayout.Lemmas.foldSegment_pred_iff A.layout s P Q g hg a]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := (Tensor.Lemmas.Offsets.segmentOf_eq_iff _ k _).1 hk
    exact h k h1 h2
  · exact h k ((Tensor.Lemmas.Offsets.segmentOf_eq_iff _ k _).2 ⟨h1, h2⟩)

/-- `foldInner_pred_iff` for the inner index `n` of a matrix: the stored entries `k` whose inner index is `n`. -/
private theorem foldInner_pred_iff_stored (A : SparseMatrix o X I J) (n : Fin (o.inner nI nJ)) (P : σ → Prop)
    (Q : Fin (o.outer nI nJ) → X → Prop) (g : σ → Fin (o.outer nI nJ) → X → σ)
    (hg : ∀ (a : σ) (s : Fin (o.outer nI nJ)) (v : X), P (g a s v) ↔ P a ∧ Q s v) (a : σ) :
    P (A.layout.foldInner n a g) ↔
      P a ∧ ∀ k : Fin A.nnz, A.indices.get k = n → Q (A.pointers.segmentOf k) A.values[k] := by
  rw [CompressedLayout.Lemmas.foldInner_pred_iff A.layout n P Q g hg a]
  refine and_congr_right fun _ => ⟨fun h k hk => h _ k (Tensor.Lemmas.Offsets.start_segmentOf_le _ k)
    (Tensor.Lemmas.Offsets.lt_finish_segmentOf _ k) hk, fun h s k h1 h2 hk => ?_⟩
  have hs : A.pointers.segmentOf k = s := (Tensor.Lemmas.Offsets.segmentOf_eq_iff _ k _).2 ⟨h1, h2⟩
  subst hs
  exact h k hk

/-- A fold over the stored entries of the row `i` satisfies `P` iff its start does and every stored entry of the row
passes `Q`. -/
theorem foldRow_pred_iff (A : SparseMatrix o X I J) (i : I) (P : σ → Prop) (Q : J → X → Prop)
    (g : σ → J → X → σ) (hg : ∀ (a : σ) (j : J) (v : X), P (g a j v) ↔ P a ∧ Q j v) (a : σ) :
    P (A.foldRow i a g) ↔ P a ∧ ∀ k : Fin A.nnz, A.rowOf k = i → Q (A.colOf k) A.values[k] := by
  unfold foldRow
  cases o
  · dsimp only
    rw [foldSegment_pred_iff_stored A (toFin i) P (fun n v => Q (fromFin n) v) _ (fun a' n v => hg _ _ _) a]
    exact and_congr_right fun _ => ⟨fun h k hk => h k ((fromFin_eq_iff _ _).1 hk),
      fun h k hk => h k ((fromFin_eq_iff _ _).2 hk)⟩
  · dsimp only
    rw [foldInner_pred_iff_stored A (toFin i) P (fun s v => Q (fromFin s) v) _ (fun a' s v => hg _ _ _) a]
    exact and_congr_right fun _ => ⟨fun h k hk => h k ((fromFin_eq_iff _ _).1 hk),
      fun h k hk => h k ((fromFin_eq_iff _ _).2 hk)⟩

/-- A fold over the stored entries of the column `j` satisfies `P` iff its start does and every stored entry of the
column passes `Q`. -/
theorem foldCol_pred_iff (A : SparseMatrix o X I J) (j : J) (P : σ → Prop) (Q : I → X → Prop)
    (g : σ → I → X → σ) (hg : ∀ (a : σ) (i : I) (v : X), P (g a i v) ↔ P a ∧ Q i v) (a : σ) :
    P (A.foldCol j a g) ↔ P a ∧ ∀ k : Fin A.nnz, A.colOf k = j → Q (A.rowOf k) A.values[k] := by
  unfold foldCol
  cases o
  · dsimp only
    rw [foldInner_pred_iff_stored A (toFin j) P (fun s v => Q (fromFin s) v) _ (fun a' s v => hg _ _ _) a]
    exact and_congr_right fun _ => ⟨fun h k hk => h k ((fromFin_eq_iff _ _).1 hk),
      fun h k hk => h k ((fromFin_eq_iff _ _).2 hk)⟩
  · dsimp only
    rw [foldSegment_pred_iff_stored A (toFin j) P (fun n v => Q (fromFin n) v) _ (fun a' n v => hg _ _ _) a]
    exact and_congr_right fun _ => ⟨fun h k hk => h k ((fromFin_eq_iff _ _).1 hk),
      fun h k hk => h k ((fromFin_eq_iff _ _).2 hk)⟩

end Folds

end SparseMatrix.Lemmas

end NumLean
