module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.CooTensor.ToDense
public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.CompressDispatch
public import NumLean.Sparse.Internal.CooTensor.ToDenseSpec
public import NumLean.Sparse.Internal.CooTensor.Compress
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.SparseVector.GetEntry
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Index.Internal.FlatPosition

/-!
# `CooTensor X I`: a list of entries (index, value), duplicates allowed

A coordinate tensor of the index type `I` (with `nI` positions, of any rank) stores `nnz` entries: the
index of entry `k` and its value `values[k]`. It is the assembly format. Indices may repeat, a repeated
index means the sum of its values, and the order of the entries is free. `compress` sorts and sums; the
compressed matrix formats are built from it. There is one type `CooTensor X I`, whatever the index
width or the number of entries; `mk?` decides that the indices are below `nI`, `mk` takes the proof, and
`empty`, `push`, `append` (also `++`) and `ofFn` keep it. No statement mentions the index width.

## An index is stored as its linear position

The index of an entry is stored as `(toFin i).1`, its position in `I`, in one `IndexArray nnz`
(`IndexArray.Bounded nI`), not as one `IndexArray` per axis. The reasons:

1. `IndexType I nI` has no axes, only `toFin : I → Fin nI`. Arrays per axis would need a shape
   structure on `I` that `CooTensor X I` (one index type of any rank) does not have.
2. Assembly stores one number per entry under one bound `nI`, and `SparseVector.Pattern` already holds
   linear positions, so `toSparseVector` re-wraps the compressed arrays for every `I`.
3. The position of `I × J` is row-major (`toFin (a, b) = toFin b + nJ * toFin a`), so the order that
   `compress` produces is the CSR order, and a compressed matrix reads the row `p / nJ` and the column
   `p % nJ` of each position.

The cost is one division per entry in that conversion, and positions up to `nI * nJ`: a 64-bit storage
where two 32-bit axis arrays would take the same bytes. `push` and `append` re-pack the indices to wider
words when needed and never to narrower ones; `empty` and `ofFn` choose the storage from `nI`.

## `toDense`: the summation order is part of the definition

`toDense x` has at each index the entries stored there added in stored order, starting from `0`, with
`X`'s `+` and the accumulator on the left: `((0 + v₀) + v₁) + …` (`getElem_toDense`). Compiled code runs
`toDenseImpl` (`@[csimp]`), a scatter-add of the values into zeros in stored order, so both compute the same
bits, floats included. The facts about the constructors are exact for every `X`: `getElem_toDense_push`,
`getElem_toDense_ofFn`, `getElem_toDense_of_forall_ne`. `toDense_empty` and `toDense_append` need the flat
laws of `X` (`+` associative with unit `0`), because the entries of the second part start from the sum of the
first; at `Float64` an append is checked by the tests, not proved.

## `toSparseVector`, `compress` and `transpose`

`toSparseVector x` has the positions that have an entry (`SparseVector.Pattern.filter`), in increasing order
and each once, with the entry of `toDense x` there; `compress x` is the same entries as a `CooTensor`
(`sorted_compress`, `exists_indices_compress_iff`, `getElem_values_compress`, all exact). Compiled code runs
`toSparseVectorImpl` (`@[csimp]`): a radix sort of the positions, the numbering of the runs of equal positions,
and a scatter-add of the values through the run numbers. `toDense_compress` needs `0 + a = a`: a position with
an entry holds `0 + (the sum)`. `transpose x` exchanges the two components of the indices of a tensor over
`I × J` (`getElem_toDense_transpose`); `CscMatrix.ofCoo` sorts the transposed entries.
-/

@[expose] public section

namespace NumLean

universe u v w

/-- A coordinate tensor of the index type `I`: `nnz` entries, entry `k` being the value `values[k]` at
the index whose position is `indices[k]`. Indices may repeat (the entries at an index are summed) and
the order is free. -/
structure CooTensor (X : Type u) (I : Type v)
    {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] where
  /-- The number of entries. -/
  nnz : Nat
  /-- The positions `(toFin i).1` of the indices of the entries. -/
  indices : IndexArray nnz
  bounded : indices.Bounded nI
  /-- The values of the entries. -/
  values : Tensor X (Fin nnz)

namespace CooTensor

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The tensor with the positions `indices` and the values `values`, if the positions are below `nI`. -/
def mk? {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k)) : Option (CooTensor X I) :=
  if h : indices.Bounded nI then some ⟨k, indices, h, values⟩ else none

/-- The tensor with no entry. The storage of its indices is chosen from `nI`, as in
`SparseVector.Pattern.empty`. -/
def empty : CooTensor X I :=
  ⟨0, IndexArray.ofFn nI (fun i : Fin 0 => i.elim0) (fun i => i.elim0), fun i => i.elim0,
    Tensor.ofFn fun i => i.elim0⟩

/-- `x` with the entry `v` at the index `i` added last. The indices are re-packed to wider words if
needed (`IndexArray.push`); in place when `x` is exclusive. -/
def push (x : CooTensor X I) (i : I) (v : X) : CooTensor X I :=
  ⟨x.nnz + 1, x.indices.push (toFin i).1, IndexArray.Lemmas.Bounded.push x.bounded (toFin i).2, x.values.push v⟩

/-- The entries of `x` followed by the entries of `y`. -/
def append (x y : CooTensor X I) : CooTensor X I :=
  ⟨x.nnz + y.nnz, x.indices.append y.indices, IndexArray.Lemmas.Bounded.append x.bounded y.bounded,
    x.values.append y.values⟩

instance : Append (CooTensor X I) := ⟨append⟩

/-- The tensor of the `n` entries `f k = (index, value)`. The storage of the indices is chosen from
`nI` (`IndexArray.ofFn`). -/
def ofFn {n : Nat} (f : Fin n → I × X) : CooTensor X I :=
  ⟨n, IndexArray.ofFn nI (fun k => (toFin (f k).1).1) (fun k => (toFin (f k).1).2),
    IndexArray.Lemmas.bounded_ofFn _ _ _, Tensor.ofFn fun k => (f k).2⟩

section Transpose

variable {J : Type w} {nJ : Nat} [IndexType J nJ]

/-! ### Proof obligations

The side condition of `transpose`: the position of `(j, i)` in `J × I` is below `nJ * nI`. -/

/-- The position `p / nJ + nI * (p % nJ)` of `(j, i)` in `J × I`, for the position `p` of an entry `(i, j)`, is
below `nJ * nI`. -/
theorem Lemmas.transpose_lt (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    x.indices[k] / nJ + nI * (x.indices[k] % nJ) < nJ * nI :=
  NumLean.Internal.swapPosition_lt (x.bounded k)

/-- The entries of `x` with the two components of their indices exchanged: the position `p = j + nJ * i` of the
entry at `(i, j)` becomes `i + nI * j`, the position of `(j, i)` in `J × I`. The order of the entries and their
values are kept (the values are shared, not copied); the positions are one compiled `IndexArray.map`. The dense
tensor at `(j, i)` is that of `x` at `(i, j)` (`getElem_toDense_transpose`). -/
def transpose (x : CooTensor X (I × J)) : CooTensor X (J × I) :=
  ⟨x.nnz, x.indices.map (nJ * nI) (fun p => p / nJ + nI * (p % nJ)) (Lemmas.transpose_lt x),
    fun k => by rw [IndexArray.Lemmas.getElem_map]; exact Lemmas.transpose_lt x k, x.values⟩

end Transpose

section ToDense

variable [Zero X] [Add X]

/-- The dense tensor with the sum of the entries at each index: at `i` the entries `k` with
`indices[k] = (toFin i).1` are added in stored order, starting from `0`, with the accumulator on the left.
Compiled code runs `toDenseImpl` (`Lemmas.toDense_eq_toDenseImpl`), a scatter-add of the values into zeros in
stored order, which computes the same bits for every `X`. -/
def toDense (x : CooTensor X I) : Tensor X I :=
  Tensor.ofFn fun i =>
    Fin.foldl x.nnz (fun acc k => if x.indices[k] = (toFin i).1 then acc + x.values[k] else acc) 0

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the size rule and one match on the storage
of the indices run a scatter-add of the values into zeros in stored order (`Internal/CooTensor/Kernels.lean`),
`O(nI + nnz)`; where a size does not fit a `USize` the entries are the folds. It is `@[inline]` and generic in
`X`, so that a caller specialises it. -/
@[inline] def toDenseImpl (x : CooTensor X I) : Tensor X I :=
  Internal.toDense x.indices x.bounded x.values

/-! ### Proof obligations

The scatter-add computes the formula of `toDense`. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I Ks K nX nI _ _ _ _ _ _ x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Internal.getElem_toDense]

/-- The entry of the dense tensor is the fold over the entries at that index, in stored order. -/
theorem getElem_toDense (x : CooTensor X I) (i : I) :
    (toDense x)[i] = Fin.foldl x.nnz
      (fun acc k => if x.indices[k] = (toFin i).1 then acc + x.values[k] else acc) 0 :=
  Tensor.Lemmas.getElem_ofFn _ i

/-- Pushing an entry adds its value at its index, last: an exact fact, for every `X`. -/
theorem getElem_toDense_push (x : CooTensor X I) (i j : I) (v : X) :
    (toDense (x.push i v))[j] =
      if toFin j = toFin i then (toDense x)[j] + v else (toDense x)[j] := by
  rw [getElem_toDense, getElem_toDense]
  refine (Internal.condFold_push x.indices x.values (toFin i).1 v (toFin j).1).trans ?_
  have e : ((toFin i).1 = (toFin j).1) ↔ (toFin j = toFin i) :=
    ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
  simp only [e, Internal.condFold]

/-- The dense tensor of `ofFn f`: the entries of `f` added in order at their indices. Exact. -/
theorem getElem_toDense_ofFn {n : Nat} (f : Fin n → I × X) (i : I) :
    (toDense (ofFn f))[i] =
      Fin.foldl n (fun acc k => if toFin (f k).1 = toFin i then acc + (f k).2 else acc) 0 := by
  rw [getElem_toDense]
  refine (Internal.condFold_ofFn nI _ _ (fun k => (f k).2) (toFin i).1).trans ?_
  simp only [Fin.ext_iff]

/-- A position with no entry holds `0`. Exact. -/
theorem getElem_toDense_of_forall_ne (x : CooTensor X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices[k] ≠ (toFin i).1) : (toDense x)[i] = 0 := by
  rw [getElem_toDense]
  exact Internal.condFold_of_forall_ne x.indices x.values (toFin i).1 h 0

attribute [irreducible] toDense

end ToDense

section Lawful

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] [Zero X]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

omit [HasDefaultFlatRepr K Ks] [Star K] [TensorRingOps Ks K] [LawfulRingOps K]
  [LawfulTensorRingOps Ks K] in
/-- The empty tensor is `0`. -/
theorem toDense_empty [Add X] : toDense (empty : CooTensor X I) = 0 :=
  Tensor.Lemmas.ext fun i => (getElem_toDense_of_forall_ne _ i fun k => k.elim0).trans
    (Tensor.Lemmas.getElem_zero i).symm

/-- The dense tensor of an append is the sum: the entries of the second part are added to the sum of
the first. This needs `+` associative with unit `0`, which the flat laws give (`HasFlatRepr.LawfulAdd`). -/
theorem toDense_append [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : CooTensor X I) :
    toDense (x ++ y) = toDense x + toDense y :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_toDense]
    exact Internal.condFold_append x.indices x.values y.indices y.values (toFin i).1
      HasFlatRepr.add_assoc_of_flat HasFlatRepr.add_zero_right_of_flat

end Lawful

section Compress

variable [Zero X] [Add X]

/-- The sorted, duplicate-free vector of `x`: the positions that have an entry (`Pattern.filter`), in
increasing order and each once, with the sum of the entries there, the entry of `toDense x`. For every `I`: for
rank 1 (`I = Fin n`) it is the vector with the entries of `x` summed at their positions; for `I × J` it is the
vector of the linear positions (row-major), which `SparseVector X (I × J)` already allows. Compiled code runs
`toSparseVectorImpl` (`Lemmas.toSparseVector_eq_toSparseVectorImpl`), which sorts and sums in `O(nnz)` per pass
of a radix sort and computes the same bits as the sums that `toDense` forms. -/
def toSparseVector (x : CooTensor X I) : SparseVector X I :=
  let p := SparseVector.Pattern.filter nI fun k => decide (∃ j : Fin x.nnz, x.indices[j] = k.1)
  ⟨p, Tensor.ofFn fun j => (toDense x)[(fromFin p[j] : I)]⟩

/-- The run-time body of `toSparseVector` (`Lemmas.toSparseVector_eq_toSparseVectorImpl`): a stable LSD radix
sort of the positions (`Tensor.bucket?` passes, at most `⌈log₂ nI / b⌉` of them with `b` bits per pass), one pass
along the sorted order that numbers the runs of equal positions into a store of the width that `nI` chooses, and
a scatter-add of the values through the run numbers: `O(nnz)` per sort pass plus `O(nnz)`. The size rule and one
match on the storage of the indices run the kernel; where a size does not fit a `USize` the entries are the folds
(`Internal/CooTensor/CompressDispatch.lean`). -/
@[inline] def toSparseVectorImpl (x : CooTensor X I) : SparseVector X I :=
  let r := Internal.compress x.indices x.bounded x.values
  ⟨r.1, r.2⟩

/-! ### Proof obligations

The compression kernel computes the formula of `toSparseVector`. -/

/-- Compiled code runs `toSparseVector` as `toSparseVectorImpl`. -/
@[csimp] theorem Lemmas.toSparseVector_eq_toSparseVectorImpl :
    @toSparseVector = @toSparseVectorImpl := by
  funext X I Ks K nX nI _ _ _ _ _ _ x
  unfold toSparseVector toSparseVectorImpl
  rw [Internal.compress_eq]
  unfold Internal.compressFormula
  dsimp only
  refine congrArg (SparseVector.mk _) (Tensor.Lemmas.ext fun j => ?_)
  rw [Tensor.Lemmas.getElem_ofFn, getElem_toDense, IndexType.toFin_fromFin]
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn (fun j : Fin (SparseVector.Internal.keptPositions nI
    (Internal.hasEntry nI x.indices)).length => Internal.condFold x.indices x.values
      ((SparseVector.Internal.keptPositions nI (Internal.hasEntry nI x.indices))[j]).1 0) j).symm
  exact congrArg (fun c => Internal.condFold x.indices x.values c 0)
    (SparseVector.Lemmas.Pattern.val_getElem_filter _ j)

/-- `x` sorted by position with the duplicates summed, as a `CooTensor`: the entries of `toSparseVector x`. -/
def compress (x : CooTensor X I) : CooTensor X I :=
  let v := toSparseVector x
  ⟨v.nnz, v.indices, v.pattern.bounded, v.values⟩

/-- The positions of `compress x` are strictly increasing, so each appears once. -/
theorem sorted_compress (x : CooTensor X I) : (compress x).indices.Sorted 0 (compress x).nnz :=
  (toSparseVector x).pattern.sorted

/-- The value at a position of `compress x` is the sum of the entries there. Exact. -/
theorem getElem_values_compress (x : CooTensor X I) (j : Fin (compress x).nnz) :
    (compress x).values[j] =
      (toDense x)[(fromFin ⟨(compress x).indices[j], (compress x).bounded j⟩ : I)] :=
  Tensor.Lemmas.getElem_ofFn _ j

/-- `compress x` has a position exactly where `x` has an entry. -/
theorem exists_indices_compress_iff (x : CooTensor X I) (p : Nat) :
    (∃ j : Fin (compress x).nnz, (compress x).indices[j] = p) ↔ ∃ k : Fin x.nnz, x.indices[k] = p := by
  refine (SparseVector.Lemmas.Pattern.mem_filter (v := p)).trans ⟨fun ⟨_, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · simpa using hk
  · exact ⟨hk ▸ x.bounded k, by simpa using ⟨k, hk⟩⟩

/-- The entry of the sparse vector is the sum of the entries of `x` at the index. Exact. -/
theorem getElem_toSparseVector (x : CooTensor X I) (i : I) :
    (toSparseVector x)[i] = (toDense x)[i] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry]
  refine Internal.entry_findSorted _ (sorted_compress x) _ _ _ (fun j hj => ?_) (fun h => ?_)
  · exact (getElem_values_compress x j).trans
      (by rw [IndexType.fromFin_eq_of_val i _ ((compress x).bounded j) hj])
  · refine getElem_toDense_of_forall_ne x i fun k hk => ?_
    obtain ⟨j, hj⟩ := (exists_indices_compress_iff x _).2 ⟨k, hk⟩
    exact h j hj

/-- The dense tensor of `toSparseVector x` is that of `x`. Exact. -/
theorem toDense_toSparseVector (x : CooTensor X I) :
    SparseVector.toDense (toSparseVector x) = toDense x :=
  Tensor.Lemmas.ext fun i => by rw [SparseVector.Lemmas.getElem_toDense, getElem_toSparseVector]

attribute [irreducible] toSparseVector

end Compress

section LawfulCompress

variable [RingOps K] [Zero X] [Add X] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- Compressing keeps the dense tensor. A position with an entry holds `0 + (the sum there)`, which
needs `0 + a = a`, given by the flat laws. -/
theorem toDense_compress (x : CooTensor X I) : toDense (compress x) = toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense]
    by_cases h : ∃ k : Fin x.nnz, x.indices[k] = (toFin i).1
    · obtain ⟨j, hj⟩ := (exists_indices_compress_iff x _).2 h
      have hu : ∀ k : Fin (compress x).nnz, (compress x).indices[k] = (toFin i).1 ↔ k = j :=
        fun k => ⟨fun hk => by
          rcases lt_trichotomy k j with c | c | c
          · exact absurd (hk.trans hj.symm) (sorted_compress x k j (Nat.zero_le _) c j.2).ne
          · exact c
          · exact absurd (hj.trans hk.symm) (sorted_compress x j k (Nat.zero_le _) c k.2).ne,
          fun e => e ▸ hj⟩
      refine (Internal.condFold_of_unique _ _ _ j hu 0).trans ?_
      rw [HasFlatRepr.zero_add_of_flat, getElem_values_compress,
        IndexType.fromFin_eq_of_val i _ _ hj]
    · refine (Internal.condFold_of_forall_ne _ _ _ (fun j hj => h ?_) 0).trans
        (getElem_toDense_of_forall_ne x i fun k hk => h ⟨k, hk⟩).symm
      exact (exists_indices_compress_iff x _).1 ⟨j, hj⟩

end LawfulCompress

end CooTensor

end NumLean
