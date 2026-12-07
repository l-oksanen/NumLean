/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.CooTensor

/-!
# `CooTensor`: lemmas

The theorems about `CooTensor` (`Sparse/CooTensor.lean`), in the namespace `CooTensor.Lemmas`:

* the constructors: `mk?_eq_some`, `mk?_eq_none`, `nnz_*`, the entries of `push`, `append` and `ofFn`;
* `toDense`: `getElem_toDense` (the fold in stored order), `getElem_toDense_push`, `getElem_toDense_ofFn`,
  `getElem_toDense_of_forall_ne`, `toDense_empty`, `toDense_append`, and the sum `getElem_toDense_eq_sum`;
* `toSparseVector` and `compress`: `sorted_compress`, `getElem_values_compress`,
  `exists_indices_compress_iff`, `getElem_toSparseVector`, `toDense_toSparseVector`, `toDense_compress`;
* `transpose`: `nnz_transpose`, `getElem_indices_transpose`, `getElem_toDense_transpose`.
-/

@[expose] public section

namespace NumLean

universe u v w

namespace CooTensor.Lemmas

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (values : X^[k])
    (hb : indices.Bounded nI) : mk? (I := I) indices values = some ⟨k, ⟨indices, hb⟩, values⟩ := by
  unfold mk?
  rw [Tensor.Lemmas.LookupMap.mk?_eq_some indices hb]

theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (values : X^[k])
    (h : ¬ indices.Bounded nI) : mk? (I := I) indices values = none := by
  unfold mk?
  rw [Tensor.Lemmas.LookupMap.mk?_eq_none indices h]

@[simp] theorem nnz_empty : (empty : CooTensor X I).nnz = 0 := rfl

@[simp] theorem nnz_push (x : CooTensor X I) (i : I) (v : X) : (x.push i v).nnz = x.nnz + 1 := rfl

@[simp] theorem nnz_append (x y : CooTensor X I) : (x.append y).nnz = x.nnz + y.nnz := rfl

@[simp] theorem nnz_ofFn {n : Nat} (f : Fin n → I × X) : (ofFn f).nnz = n := rfl

/-! ### The entries of `push`, `append` and `ofFn`

The index type of `values` is `Fin (x.push i v).nnz`, which is `Fin (x.nnz + 1)` by `rfl` but not
syntactically, so the index is cast (`Fin.cast`, the identity on the number) to keep the instance of
`Tensor` and `IndexArray` in the statement. -/

theorem getElem_indices_push_castSucc (x : CooTensor X I) (i : I) (v : X) (k : Fin x.nnz) :
    (x.push i v).indices.table[Fin.cast (nnz_push x i v).symm k.castSucc] = x.indices.table[k] :=
  IndexArray.Lemmas.getElem_push_castSucc ..

theorem getElem_indices_push_last (x : CooTensor X I) (i : I) (v : X) :
    (x.push i v).indices.table[Fin.cast (nnz_push x i v).symm (Fin.last x.nnz)] = (toFin i).1 :=
  IndexArray.Lemmas.getElem_push_last ..

theorem getElem_values_push_castSucc (x : CooTensor X I) (i : I) (v : X) (k : Fin x.nnz) :
    (x.push i v).values[Fin.cast (nnz_push x i v).symm k.castSucc] = x.values[k] :=
  Tensor.Lemmas.getElem_push_castSucc ..

theorem getElem_values_push_last (x : CooTensor X I) (i : I) (v : X) :
    (x.push i v).values[Fin.cast (nnz_push x i v).symm (Fin.last x.nnz)] = v :=
  Tensor.Lemmas.getElem_push_last ..

theorem getElem_indices_append_castAdd (x y : CooTensor X I) (k : Fin x.nnz) :
    (x.append y).indices.table[Fin.cast (nnz_append x y).symm (k.castAdd y.nnz)] = x.indices.table[k] :=
  IndexArray.Lemmas.getElem_append_castAdd ..

theorem getElem_indices_append_natAdd (x y : CooTensor X I) (k : Fin y.nnz) :
    (x.append y).indices.table[Fin.cast (nnz_append x y).symm (k.natAdd x.nnz)] = y.indices.table[k] :=
  IndexArray.Lemmas.getElem_append_natAdd ..

theorem getElem_values_append_castAdd (x y : CooTensor X I) (k : Fin x.nnz) :
    (x.append y).values[Fin.cast (nnz_append x y).symm (k.castAdd y.nnz)] = x.values[k] :=
  Tensor.Lemmas.getElem_append_castAdd ..

theorem getElem_values_append_natAdd (x y : CooTensor X I) (k : Fin y.nnz) :
    (x.append y).values[Fin.cast (nnz_append x y).symm (k.natAdd x.nnz)] = y.values[k] :=
  Tensor.Lemmas.getElem_append_natAdd ..

theorem getElem_indices_ofFn {n : Nat} (f : Fin n → I × X) (k : Fin n) :
    (ofFn f).indices.table[Fin.cast (nnz_ofFn f).symm k] = (toFin (f k).1).1 :=
  IndexArray.Lemmas.getElem_ofFn ..

theorem getElem_values_ofFn {n : Nat} (f : Fin n → I × X) (k : Fin n) :
    (ofFn f).values[Fin.cast (nnz_ofFn f).symm k] = (f k).2 :=
  Tensor.Lemmas.getElem_ofFn ..

section ToDense

variable [Zero X] [Add X]

/-- The entry of the dense tensor is the fold over the entries at that index, in stored order. -/
theorem getElem_toDense (x : CooTensor X I) (i : I) :
    (toDense x)[i] = Fin.foldl x.nnz
      (fun acc k => if x.indices.table[k] = (toFin i).1 then acc + x.values[k] else acc) 0 := by
  with_unfolding_all exact Tensor.Lemmas.getElem_ofFn _ i

/-- Pushing an entry adds its value at its index, last: an exact fact, for every `X`. -/
theorem getElem_toDense_push (x : CooTensor X I) (i j : I) (v : X) :
    (toDense (x.push i v))[j] =
      if toFin j = toFin i then (toDense x)[j] + v else (toDense x)[j] := by
  rw [getElem_toDense, getElem_toDense]
  refine (Internal.condFold_push x.indices.table x.values (toFin i).1 v (toFin j).1).trans ?_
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
    (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ (toFin i).1) : (toDense x)[i] = 0 := by
  rw [getElem_toDense]
  exact Internal.condFold_of_forall_ne x.indices.table x.values (toFin i).1 h 0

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
    exact Internal.condFold_append x.indices.table x.values y.indices.table y.values (toFin i).1
      HasFlatRepr.add_assoc_of_flat HasFlatRepr.add_zero_right_of_flat

end Lawful

section Compress

variable [Zero X] [Add X]

/-- The positions of `compress x` are strictly increasing, so each appears once. -/
theorem sorted_compress (x : CooTensor X I) : (compress x).indices.table.Sorted 0 (compress x).nnz :=
  (toSparseVector x).pattern.sorted

/-- The value at a position of `compress x` is the sum of the entries there. Exact. -/
theorem getElem_values_compress (x : CooTensor X I) (j : Fin (compress x).nnz) :
    (compress x).values[j] =
      (toDense x)[(fromFin ((compress x).indices.get j) : I)] := by
  with_unfolding_all exact Tensor.Lemmas.getElem_ofFn _ j

/-- `compress x` has a position exactly where `x` has an entry. -/
theorem exists_indices_compress_iff (x : CooTensor X I) (p : Nat) :
    (∃ j : Fin (compress x).nnz, (compress x).indices.table[j] = p) ↔ ∃ k : Fin x.nnz, x.indices.table[k] = p := by
  with_unfolding_all refine (SparseVector.Lemmas.Pattern.mem_filter (v := p)).trans ⟨fun ⟨_, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · simpa using hk
  · exact ⟨hk ▸ x.indices.bounded k, by simpa using ⟨k, hk⟩⟩

/-- The entry of the sparse vector is the sum of the entries of `x` at the index. Exact. -/
theorem getElem_toSparseVector (x : CooTensor X I) (i : I) :
    (toSparseVector x)[i] = (toDense x)[i] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry]
  refine Internal.entry_findSorted _ (sorted_compress x) _ _ _ (fun j hj => ?_) (fun h => ?_)
  · exact (getElem_values_compress x j).trans
      (congrArg (fun z => (toDense x)[z])
        (IndexType.fromFin_eq_of_val i _ ((compress x).indices.bounded j) hj))
  · refine getElem_toDense_of_forall_ne x i fun k hk => ?_
    obtain ⟨j, hj⟩ := (exists_indices_compress_iff x _).2 ⟨k, hk⟩
    exact h j hj

/-- The dense tensor of `toSparseVector x` is that of `x`. Exact. -/
theorem toDense_toSparseVector (x : CooTensor X I) :
    SparseVector.toDense (toSparseVector x) = toDense x :=
  Tensor.Lemmas.ext fun i => by rw [SparseVector.Lemmas.getElem_toDense, getElem_toSparseVector]

end Compress

section LawfulCompress

variable [RingOps K] [Zero X] [Add X] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- Compressing keeps the dense tensor. A position with an entry holds `0 + (the sum there)`, which
needs `0 + a = a`, given by the flat laws. -/
theorem toDense_compress (x : CooTensor X I) : toDense (compress x) = toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense]
    by_cases h : ∃ k : Fin x.nnz, x.indices.table[k] = (toFin i).1
    · obtain ⟨j, hj⟩ := (exists_indices_compress_iff x _).2 h
      have hu : ∀ k : Fin (compress x).nnz, (compress x).indices.table[k] = (toFin i).1 ↔ k = j :=
        fun k => ⟨fun hk => by
          rcases lt_trichotomy k j with c | c | c
          · exact absurd (hk.trans hj.symm) (sorted_compress x k j (Nat.zero_le _) c j.2).ne
          · exact c
          · exact absurd (hj.trans hk.symm) (sorted_compress x j k (Nat.zero_le _) c k.2).ne,
          fun e => e ▸ hj⟩
      refine (Internal.condFold_of_unique _ _ _ j hu 0).trans ?_
      rw [HasFlatRepr.zero_add_of_flat, getElem_values_compress]
      exact congrArg (fun z => (toDense x)[z]) (IndexType.fromFin_eq_of_val i _ _ hj)
    · refine (Internal.condFold_of_forall_ne _ _ _ (fun j hj => h ?_) 0).trans
        (getElem_toDense_of_forall_ne x i fun k hk => h ⟨k, hk⟩).symm
      exact (exists_indices_compress_iff x _).1 ⟨j, hj⟩

end LawfulCompress

section Transpose

variable {J : Type w} {nJ : Nat} [IndexType J nJ]

@[simp] theorem nnz_transpose (x : CooTensor X (I × J)) : x.transpose.nnz = x.nnz := rfl

/-- The position of an entry of the transpose is the position of `(j, i)` for the entry at `(i, j)`. -/
theorem getElem_indices_transpose (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    x.transpose.indices.table[k.1]'k.2 = x.indices.table[k] / nJ + nI * (x.indices.table[k] % nJ) :=
  IndexArray.Lemmas.getElem_map _ _ _ _ k

/-- The entries at the exchanged indices are the same: the dense tensor of `x.transpose` at `(j, i)` is that of
`x` at `(i, j)`. Exact, for every `X`: the same fold, with an equivalent condition. -/
theorem getElem_toDense_transpose [Zero X] [Add X] (x : CooTensor X (I × J)) (j : J) (i : I) :
    (toDense x.transpose)[(j, i)] = (toDense x)[(i, j)] := by
  have key : ∀ k : Fin x.nnz, x.transpose.indices.table[k] = (toFin (j, i)).1 ↔
      x.indices.table[k] = (toFin (i, j)).1 := fun k =>
    (getElem_indices_transpose x k).symm ▸
      NumLean.Internal.swapPosition_eq_iff (x.indices.bounded k) (toFin i).2 (toFin j).2
  rw [getElem_toDense, getElem_toDense]
  exact congrArg (fun f => Fin.foldl x.nnz f 0)
    (funext fun acc => funext fun k => if_congr (key k) rfl rfl)

/-- The number of positions of `compress x` is the number of positions of `I` that have an entry of `x`. -/
theorem nnz_compress_eq_card [Zero X] [Add X] (x : CooTensor X I) :
    (compress x).nnz = (Finset.univ.filter fun q : Fin nI => ∃ k : Fin x.nnz, x.indices.table[k] = q.1).card := by
  have h : (compress x).nnz = (Finset.univ.filter fun q : Fin nI =>
      decide (∃ k : Fin x.nnz, x.indices.table[k] = q.1) = true).card := by
    with_unfolding_all exact SparseVector.Lemmas.Pattern.nnz_filter _
  rw [h]
  simp only [decide_eq_true_eq]

/-- Exchanging the two components of the indices keeps the number of distinct positions: the positions of
`compress x.transpose` are the swapped positions of those of `compress x`. -/
theorem nnz_compress_transpose [Zero X] [Add X] (x : CooTensor X (I × J)) :
    (compress x.transpose).nnz = (compress x).nnz := by
  rw [nnz_compress_eq_card, nnz_compress_eq_card]
  refine Finset.card_bij (fun q _ => (⟨NumLean.Internal.swapPosition nJ nI q.1,
      NumLean.Internal.swapPosition_lt q.2⟩ : Fin (nI * nJ))) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    (fun p hp => ?_)
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hq).2
    let k' : Fin x.nnz := ⟨k.1, k.2⟩
    have e : x.transpose.indices.table[k] = NumLean.Internal.swapPosition nI nJ x.indices.table[k'] :=
      getElem_indices_transpose x k'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, k', ?_⟩
    show x.indices.table[k'] = NumLean.Internal.swapPosition nJ nI q.1
    rw [← hk, e]
    exact (NumLean.Internal.swapPosition_swapPosition (x.indices.bounded k')).symm
  · apply Fin.ext
    have := congrArg (fun r : Fin (nI * nJ) => NumLean.Internal.swapPosition nI nJ r.1) e
    simpa only [NumLean.Internal.swapPosition_swapPosition q.2, NumLean.Internal.swapPosition_swapPosition q'.2]
      using this
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hp).2
    let k' : Fin x.transpose.nnz := ⟨k.1, k.2⟩
    have e : x.transpose.indices.table[k'] = NumLean.Internal.swapPosition nI nJ x.indices.table[k] :=
      getElem_indices_transpose x k
    refine ⟨⟨NumLean.Internal.swapPosition nI nJ p.1, NumLean.Internal.swapPosition_lt p.2⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, k', ?_⟩, Fin.ext (NumLean.Internal.swapPosition_swapPosition p.2)⟩
    show x.transpose.indices.table[k'] = NumLean.Internal.swapPosition nI nJ p.1
    rw [e, hk]

end Transpose

section Sum

variable [AddCommMonoid X]

/-- At a commutative monoid the entry of the dense tensor is the sum of the values stored at that index. -/
theorem getElem_toDense_eq_sum (x : CooTensor X I) (i : I) :
    (toDense x)[i] = ∑ k : Fin x.nnz with x.indices.table[k] = (toFin i).1, x.values[k] := by
  rw [getElem_toDense, Finset.sum_filter, ← Fin.foldl_add_eq_sum]
  congr 1
  funext acc k
  split_ifs <;> simp

end Sum

end CooTensor.Lemmas

end NumLean
