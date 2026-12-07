/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.CooTensor.ToDenseFormula
public import NumLean.Sparse.Internal.CooTensor.CompressDispatch
public import NumLean.Tensor.Indirect
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.SparseVector.GetEntry
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Index.Internal.FlatPosition

/-!
# `CooTensor X I`: a list of entries (index, value), duplicates allowed

A coordinate tensor of the index type `I` (with `nI` positions, of any rank) stores `nnz` entries: the
index of entry `k` and its value `values[k]`. It is the assembly format. Indices may repeat, a repeated
index means the sum of its values, and the order of the entries is free. There is one type `CooTensor X I`,
whatever the index width or the number of entries; `mk?` decides that the indices are below `nI`, and
`empty`, `push`, `append` (also `++`) and `ofFn` keep it. No statement mentions the index width.

* `toDense x`: the dense tensor with the entries at each index added in stored order (`Lemmas.getElem_toDense`);
  `Lemmas.getElem_toDense_eq_sum` is the sum at a commutative monoid.
* `toSparseVector x` and `compress x`: the sorted, duplicate-free entries, with the sums
  (`Lemmas.toDense_toSparseVector`, `Lemmas.toDense_compress`).
* `transpose x`: the indices of a tensor over `I × J` exchanged (`Lemmas.getElem_toDense_transpose`).

The index of an entry is stored as its linear position `(toFin i).1` in one lookup map
`Tensor.LookupMap nnz nI` (`Tensor/Lookup.lean`, an `IndexArray` with its bound `Bounded nI`), because `IndexType I nI` has no axes and `SparseVector.Pattern` holds linear
positions too; the position of `I × J` is row-major, so `compress` produces the CSR order. `push` and
`append` re-pack the indices to wider words when needed, never to narrower ones.

The theorems are in `Sparse/CooTensorLemmas.lean`, in the namespace `CooTensor.Lemmas`. Compiled code runs the
`…Impl` of `toDense` and `toSparseVector` (`@[csimp]`), which compute the same bits as their definitions.

The proof obligations kept here are `Lemmas.transpose_lt` (for `transpose`) and the `@[csimp]` lemmas
`Lemmas.toDense_eq_toDenseImpl` and `Lemmas.toSparseVector_eq_toSparseVectorImpl`.
-/

@[expose] public section

namespace NumLean

universe u v w

/-- A coordinate tensor of the index type `I`: `nnz` entries, entry `k` being the value `values[k]` at
the index whose position is `indices.table[k]`. Indices may repeat (the entries at an index are summed) and
the order is free. -/
structure CooTensor (X : Type u) (I : Type v)
    {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] where
  /-- The number of entries. -/
  nnz : Nat
  /-- The positions `(toFin i).1` of the indices of the entries, as a lookup map into the `nI` positions. -/
  indices : Tensor.LookupMap nnz nI
  /-- The values of the entries. -/
  values : X^[nnz]

namespace CooTensor

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The tensor with the positions `indices` and the values `values`, if the positions are below `nI`
(`Tensor.LookupMap.mk?`). -/
def mk? {k : Nat} (indices : IndexArray k) (values : X^[k]) : Option (CooTensor X I) :=
  match Tensor.LookupMap.mk? nI indices with
  | some m => some ⟨k, m, values⟩
  | none => none

/-- The tensor with no entry. The storage of its indices is chosen from `nI`, as in
`SparseVector.Pattern.empty`. -/
def empty : CooTensor X I :=
  ⟨0, Tensor.LookupMap.ofFn fun i : Fin 0 => i.elim0, Tensor.ofFn fun i => i.elim0⟩

/-- `x` with the entry `v` at the index `i` added last. The indices are re-packed to wider words if
needed (`IndexArray.push`); in place when `x` is exclusive. -/
def push (x : CooTensor X I) (i : I) (v : X) : CooTensor X I :=
  ⟨x.nnz + 1, ⟨x.indices.table.push (toFin i).1, IndexArray.Lemmas.Bounded.push x.indices.bounded (toFin i).2⟩,
    x.values.push v⟩

/-- The entries of `x` followed by the entries of `y`. -/
def append (x y : CooTensor X I) : CooTensor X I :=
  ⟨x.nnz + y.nnz,
    ⟨x.indices.table.append y.indices.table, IndexArray.Lemmas.Bounded.append x.indices.bounded y.indices.bounded⟩,
    x.values.append y.values⟩

instance : Append (CooTensor X I) := ⟨append⟩

/-- The tensor of the `n` entries `f k = (index, value)`. The storage of the indices is chosen from
`nI` (`IndexArray.ofFn`). -/
def ofFn {n : Nat} (f : Fin n → I × X) : CooTensor X I :=
  ⟨n, Tensor.LookupMap.ofFn fun k => toFin (f k).1, Tensor.ofFn fun k => (f k).2⟩

section Transpose

variable {J : Type w} {nJ : Nat} [IndexType J nJ]

/-! ### Proof obligations

The side condition of `transpose`: the position of `(j, i)` in `J × I` is below `nJ * nI`. -/

/-- The position `p / nJ + nI * (p % nJ)` of `(j, i)` in `J × I`, for the position `p` of an entry `(i, j)`, is
below `nJ * nI`. -/
theorem Lemmas.transpose_lt (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    x.indices.table[k] / nJ + nI * (x.indices.table[k] % nJ) < nJ * nI :=
  NumLean.Internal.swapPosition_lt (x.indices.bounded k)

/-- The entries of `x` with the two components of their indices exchanged: the position `p = j + nJ * i` of the
entry at `(i, j)` becomes `i + nI * j`, the position of `(j, i)` in `J × I`. The order of the entries and their
values are kept (the values are shared, not copied); the positions are one compiled `IndexArray.map`. The dense
tensor at `(j, i)` is that of `x` at `(i, j)` (`getElem_toDense_transpose`). -/
def transpose (x : CooTensor X (I × J)) : CooTensor X (J × I) :=
  ⟨x.nnz,
    ⟨x.indices.table.map (nJ * nI) (fun p => p / nJ + nI * (p % nJ)) (Lemmas.transpose_lt x),
      fun k => by rw [IndexArray.Lemmas.getElem_map]; exact Lemmas.transpose_lt x k⟩, x.values⟩

end Transpose

section ToDense

variable [Zero X] [Add X]

/-- The dense tensor with the sum of the entries at each index: at `i` the entries `k` with
`indices.table[k] = (toFin i).1` are added in stored order, starting from `0`, with the accumulator on the left:
`((0 + v₀) + v₁) + …` (`Lemmas.getElem_toDense`). The summation order is part of the definition, floats included.
The facts about the constructors are exact for every `X` (`Lemmas.getElem_toDense_push`,
`Lemmas.getElem_toDense_ofFn`, `Lemmas.getElem_toDense_of_forall_ne`); `Lemmas.toDense_empty` and
`Lemmas.toDense_append` need the flat laws of `X` (`+` associative with unit `0`), because the entries of the
second part start from the sum of the first. Compiled code runs `toDenseImpl` (`Lemmas.toDense_eq_toDenseImpl`), a scatter-add of the values into zeros in
stored order, which computes the same bits for every `X`. -/
def toDense (x : CooTensor X I) : Tensor X I :=
  Tensor.ofFn fun i =>
    Fin.foldl x.nnz (fun acc k => if x.indices.table[k] = (toFin i).1 then acc + x.values[k] else acc) 0

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter-add of the values into zeros through
the lookup map of the indices (`Tensor.scatterAdd`, `Tensor/Indirect.lean`): the size rule and one match on the
storage of the indices run one kernel, in stored order, `O(nI + nnz)`; where a size does not fit a `USize` the entries
are the folds. It is `@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def toDenseImpl (x : CooTensor X I) : Tensor X I :=
  (Tensor.scatterAdd (Tensor.replicate (X := X) (I := Fin nI) 0) x.indices x.values).reindex rfl

/-! ### Proof obligations

The scatter-add computes the formula of `toDense`. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I Ks K nX nI _ _ _ _ _ _ x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    Tensor.scatterAdd, Tensor.Internal.getElem_scatterAdd, Tensor.Lemmas.getElem_replicate]
  congr 1
  funext acc k
  simp only [Tensor.LookupMap.get, Fin.ext_iff]

attribute [irreducible] toDense

end ToDense

section Compress

variable [Zero X] [Add X]

/-- The sorted, duplicate-free vector of `x`: the positions that have an entry (`Pattern.filter`), in
increasing order and each once, with the sum of the entries there, the entry of `toDense x`. For every `I`: for
rank 1 (`I = Fin n`) it is the vector with the entries of `x` summed at their positions; for `I × J` it is the
vector of the linear positions (row-major), which `SparseVector X (I × J)` already allows. Compiled code runs
`toSparseVectorImpl` (`Lemmas.toSparseVector_eq_toSparseVectorImpl`), which sorts and sums in `O(nnz)` per pass
of a radix sort and computes the same bits as the sums that `toDense` forms. -/
def toSparseVector (x : CooTensor X I) : SparseVector X I :=
  let p := SparseVector.Pattern.filter nI fun k => decide (∃ j : Fin x.nnz, x.indices.table[j] = k.1)
  ⟨p, Tensor.ofFn fun j => (toDense x)[(fromFin p[j] : I)]⟩

/-- The run-time body of `toSparseVector` (`Lemmas.toSparseVector_eq_toSparseVectorImpl`): a stable LSD radix
sort of the positions (`Tensor.bucket?` passes, at most `⌈log₂ nI / b⌉` of them with `b` bits per pass), one pass
along the sorted order that numbers the runs of equal positions into a store of the width that `nI` chooses, and
a scatter-add of the values through the run numbers: `O(nnz)` per sort pass plus `O(nnz)`. The size rule and one
match on the storage of the indices run the kernel; where a size does not fit a `USize` the entries are the folds
(`Internal/CooTensor/CompressDispatch.lean`). -/
@[inline] def toSparseVectorImpl (x : CooTensor X I) : SparseVector X I :=
  let r := Internal.compress x.indices.table x.indices.bounded x.values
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
  rw [Tensor.Lemmas.getElem_ofFn, toDense, Tensor.Lemmas.getElem_ofFn, IndexType.toFin_fromFin]
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn (fun j : Fin (SparseVector.Internal.keptPositions nI
    (Internal.hasEntry nI x.indices.table)).length => Internal.condFold x.indices.table x.values
      ((SparseVector.Internal.keptPositions nI (Internal.hasEntry nI x.indices.table))[j]).1 0) j).symm
  exact congrArg (fun c => Internal.condFold x.indices.table x.values c 0)
    (SparseVector.Lemmas.Pattern.val_getElem_filter _ j)

/-- `x` sorted by position with the duplicates summed, as a `CooTensor`: the entries of `toSparseVector x`. -/
def compress (x : CooTensor X I) : CooTensor X I :=
  let v := toSparseVector x
  ⟨v.nnz, v.indices, v.values⟩

attribute [irreducible] toSparseVector

end Compress

end CooTensor

end NumLean
