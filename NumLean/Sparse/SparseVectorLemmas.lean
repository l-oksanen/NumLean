/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.Internal.SparseVector.GetEntry

/-!
# `SparseVector`: lemmas

The theorems about `Sparse/SparseVector.lean`, in the namespace `SparseVector.Lemmas` (`Lemmas.Pattern` has those of
`SparseVector/Pattern.lean`). The proof obligations of the definitions (`get_eq_getImpl`, `toDense_eq_toDenseImpl`,
`ofDense_eq_ofDenseImpl`, `add_eq_addImpl`, `axpy_eq_axpyImpl`, `blockComp_lt_size_data`) stay in that file.

* `x[i]` and `toDense`: `getElem_eq_get`, `getElem_toDense` (`toDense x` has the entries `x[i]`), `getElem_index` (the
  entry at a stored position is the stored value), `getElem_of_not_mem` and `getElem_of_forall_ne` (every other
  position holds `0`), `getElem_toDense_index`, `getElem_toDense_of_not_mem`, `getElem_toDense_of_forall_ne`,
  `findSorted_eq_some_iff`, `ext_of_toDense`.
* `ofDense`: `toDense_ofDense` (it stores `x` when `==` is lawful), `nnz_ofDense`. `mk?_eq_some`, `mk?_eq_none`.
* The instances: `toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_add` (and `getElem_add_of_mem`, `pattern_add`,
  `add_def`), `pattern_smul`, `pattern_neg`, `pattern_addSamePattern` (the pattern is kept), `toDense_addSamePattern`, `addSamePattern_eq_add`; `axpy_eq`; `dot_eq_dot_toDense`.
-/

@[expose] public section

namespace NumLean

universe u v

namespace SparseVector.Lemmas

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

theorem getElem_eq_get (x : SparseVector X I) (i : I) : x[i] = x.get i := rfl

/-- The dense vector has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (x : SparseVector X I) (i : I) : (toDense x)[i] = x[i] := by
  unfold toDense
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- The entry of the dense vector at the position `x.indices.get k` is `values[k]`. -/
theorem getElem_toDense_index (x : SparseVector X I) (k : Fin x.nnz) :
    (toDense x)[(fromFin (x.indices.get k) : I)] = x.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, Tensor.Lemmas.LookupMap.get_val,
    IndexArray.Lemmas.findSorted_getElem x.pattern.sorted k (Nat.zero_le _) k.2]

/-- A position that is no stored position holds `0`. -/
theorem getElem_toDense_of_forall_ne (x : SparseVector X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ (toFin i).1) : (toDense x)[i] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get,
    IndexArray.Lemmas.findSorted_eq_none_of_forall_ne x.pattern.sorted _ fun k _ _ => h k]

/-- A position that is not in the pattern holds `0` in the dense vector. -/
theorem getElem_toDense_of_not_mem (x : SparseVector X I) (i : I) (h : (toFin i).1 ∉ x.pattern) :
    (toDense x)[i] = 0 :=
  getElem_toDense_of_forall_ne x i fun k hk => h ⟨k, hk⟩

/-- The entry at the position `x.indices.get k` is `values[k]`. -/
theorem getElem_index (x : SparseVector X I) (k : Fin x.nnz) :
    x[(fromFin (x.indices.get k) : I)] = x.values[k] := by
  rw [getElem_eq_get, get, IndexType.toFin_fromFin, Tensor.Lemmas.LookupMap.get_val,
    IndexArray.Lemmas.findSorted_getElem x.pattern.sorted k (Nat.zero_le _) k.2]

/-- A position that is no stored position holds `0`. -/
theorem getElem_of_forall_ne (x : SparseVector X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ (toFin i).1) : x[i] = 0 := by
  rw [getElem_eq_get, get,
    IndexArray.Lemmas.findSorted_eq_none_of_forall_ne x.pattern.sorted _ fun k _ _ => h k]

/-- A position that is not in the pattern holds `0`. -/
theorem getElem_of_not_mem (x : SparseVector X I) (i : I) (h : (toFin i).1 ∉ x.pattern) : x[i] = 0 :=
  getElem_of_forall_ne x i fun k hk => h ⟨k, hk⟩

omit [Zero X] in
/-- The search finds the position `k` exactly when `indices.table[k]` is the position `i`. -/
theorem findSorted_eq_some_iff (x : SparseVector X I) (i : I) (k : Fin x.nnz) :
    x.indices.table.findSorted 0 x.nnz (toFin i).1 = some k ↔ x.indices.table[k] = (toFin i).1 := by
  rw [IndexArray.Lemmas.findSorted_eq_some_iff x.pattern.sorted]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, k.2, h⟩⟩

omit [Zero X] in
/-- The number of stored entries of `ofDense x` is the number of entries of `x` that are not `0`. -/
theorem nnz_ofDense [Fintype I] [Zero X] [BEq X] (x : Tensor X I) :
    (ofDense x).nnz = (Finset.univ.filter fun i : I => !(x[i] == 0) = true).card := by
  unfold ofDense
  exact (Pattern.nnz_filter _).trans (Internal.card_filter_fromFin fun i : I => !(x[i] == 0))

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X I) : toDense (ofDense x) = x := by
  let keep : Fin nI → Bool := fun k => !(x[(fromFin k : I)] == 0)
  let p := SparseVector.Pattern.filter nI keep
  let v : SparseVector X I := ⟨p, Tensor.ofFn fun j => x[(fromFin p[j] : I)]⟩
  unfold ofDense
  show toDense v = x
  exact Internal.eq_of_kept_indices x (toDense v) ((List.finRange nI).filter keep) p.indices.table
    (Pattern.val_getElem_filter keep) p.indices.bounded
    (fun k => by simp [keep])
    (fun j => (getElem_toDense_index v j).trans ((Tensor.Lemmas.getElem_ofFn _ j).trans
      (congrArg (fun k => x[(fromFin k : I)]) (Fin.ext (Pattern.val_getElem_filter keep j)))))
    (fun i h => getElem_toDense_of_forall_ne v i h)

omit [Zero X] in
theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (values : X^[k])
    (hs : indices.Sorted 0 k) (hb : indices.Bounded nI) :
    mk? (I := I) indices values = some ⟨⟨k, ⟨indices, hb⟩, hs⟩, values⟩ := by
  unfold mk?
  rw [Tensor.Lemmas.LookupMap.mk?_eq_some indices hb]
  simp [hs]

omit [Zero X] in
theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (values : X^[k])
    (h : ¬ (indices.Sorted 0 k ∧ indices.Bounded nI)) : mk? (I := I) indices values = none := by
  unfold mk?
  by_cases hb : indices.Bounded nI
  · have hs : ¬ indices.Sorted 0 k := fun hs => h ⟨hs, hb⟩
    rw [Tensor.Lemmas.LookupMap.mk?_eq_some indices hb]
    simp [hs]
  · rw [Tensor.Lemmas.LookupMap.mk?_eq_none indices hb]

/-- `x + y` is `x.add y`. -/
theorem add_def [Add X] (x y : SparseVector X I) : x + y = x.add y := rfl

/-- At a position of the union of the patterns, the sum is the sum of the entries if the position is stored on
both sides, and the one stored entry otherwise. -/
theorem getElem_add_of_mem [Add X] (x y : SparseVector X I) (i : I)
    (h : (toFin i).1 ∈ x.pattern.union y.pattern) :
    (x + y)[i] =
      if (toFin i).1 ∈ x.pattern then (if (toFin i).1 ∈ y.pattern then x[i] + y[i] else x[i]) else y[i] := by
  obtain ⟨k, hk⟩ := h
  have hi : (fromFin (x.pattern.union y.pattern)[k] : I) = i := by
    rw [show (x.pattern.union y.pattern)[k] = toFin i from Fin.ext hk, IndexType.fromFin_toFin]
  have hv : (x.pattern.union y.pattern)[k].1 = (toFin i).1 := hk
  rw [add_def]
  unfold add
  dsimp only
  conv_lhs => rw [getElem_eq_get, get, ← hk,
    IndexArray.Lemmas.findSorted_getElem (x.pattern.union y.pattern).sorted k (Nat.zero_le _) k.2]
  dsimp only
  rw [Tensor.Lemmas.getElem_ofFn]
  simp only [hi, hv]

@[simp] theorem pattern_add [Add X] (x y : SparseVector X I) :
    (x + y).pattern = x.pattern.union y.pattern := by
  rw [add_def]
  unfold add
  rfl

/-- Two vectors with the same pattern and the same dense vector are equal. -/
theorem ext_of_toDense (x y : SparseVector X I) (hp : x.pattern = y.pattern)
    (hd : toDense x = toDense y) : x = y := by
  obtain ⟨px, vx⟩ := x
  obtain ⟨py, vy⟩ := y
  cases hp
  congr 1
  exact Tensor.Lemmas.ext fun k => by
    have h1 := getElem_toDense_index (⟨px, vx⟩ : SparseVector X I) k
    have h2 := getElem_toDense_index (⟨px, vy⟩ : SparseVector X I) k
    rw [← h1, ← h2, hd]

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

omit [Zero X] in
@[simp] theorem pattern_smul (a : K) (x : SparseVector X I) : (a • x).pattern = x.pattern := rfl

omit [Zero X] in
@[simp] theorem pattern_neg (x : SparseVector X I) : (-x).pattern = x.pattern := rfl

omit [Zero X] in
@[simp] theorem pattern_addSamePattern (x y : SparseVector X I) (h : x.pattern = y.pattern) :
    (x.addSamePattern y h).pattern = x.pattern := rfl

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : SparseVector X I) = 0 :=
  Tensor.Lemmas.ext fun i => (getElem_toDense_of_forall_ne _ i fun k => k.elim0).trans
    (Tensor.Lemmas.getElem_zero i).symm

variable [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (a : K) (x : SparseVector X I) :
    toDense (a • x) = a • toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.table.findSorted 0 x.nnz (toFin i).1) _ (a • ·)
      (HasFlatRepr.smul_zero_of_flat a) fun k => Tensor.Lemmas.getElem_smul a x.values k

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (x : SparseVector X I) :
    toDense (-x) = -toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.table.findSorted 0 x.nnz (toFin i).1) _ Neg.neg
      HasFlatRepr.neg_zero_of_flat fun k => Tensor.Lemmas.getElem_neg x.values k

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : toDense (x.addSamePattern y h) = toDense x + toDense y := by
  obtain ⟨px, vx⟩ := x
  obtain ⟨py, vy⟩ := y
  cases h
  refine Tensor.Lemmas.ext fun i => ?_
  rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_eq_get,
    getElem_eq_get, getElem_eq_get, Internal.get_eq_entry, Internal.get_eq_entry, Internal.get_eq_entry]
  exact Tensor.Internal.entry_add vx (px.indices.table.findSorted 0 px.nnz (toFin i).1) vy _
    HasFlatRepr.add_zero_of_flat fun k => Tensor.Lemmas.getElem_add _ _ k

theorem toDense_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I) :
    toDense (x + y) = toDense x + toDense y := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_toDense]
  have h0 : ∀ z : SparseVector X I, (toFin i).1 ∉ z.pattern → z[i] = 0 := fun z h =>
    getElem_of_not_mem z i h
  by_cases hv : (toFin i).1 ∈ x.pattern.union y.pattern
  · rw [getElem_add_of_mem x y i hv]
    split_ifs with hx hy
    · rfl
    · rw [h0 y hy, HasFlatRepr.add_zero_right_of_flat]
    · rw [h0 x hx, HasFlatRepr.zero_add_of_flat]
  · rw [h0 (x + y) (by rw [pattern_add]; exact hv), h0 x fun h => hv (Pattern.mem_union_left h),
      h0 y fun h => hv (Pattern.mem_union_right h), HasFlatRepr.add_zero_of_flat]

/-- `axpy` is the dense `a • toDense x + y`. -/
theorem axpy_eq [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) (x : SparseVector X I) (y : Tensor X I) : x.axpy a y = a • toDense x + y :=
  Tensor.Lemmas.ext fun i => by
    have e : x.axpy a y = Internal.axpyFormula a x.pattern x.values y := by
      rw [axpy_eq_axpyImpl]
      exact Internal.axpy_eq_formula a x.pattern x.values y
    have h := congrArg (fun t => t[i]) (e.trans (Internal.axpyFormula_eq a x.pattern x.values y))
    simp only [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, Internal.toDenseFormula,
      Tensor.Lemmas.getElem_ofFn] at h
    rw [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get,
      Internal.get_eq_entry]
    exact h

/-- On the same pattern the merge is the sum of the values. -/
theorem addSamePattern_eq_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : x.addSamePattern y h = x + y :=
  ext_of_toDense _ _ (by
    rw [pattern_addSamePattern, pattern_add, ← h]
    exact (Pattern.ext_of_mem fun v => by rw [Pattern.mem_union]; exact or_self_iff).symm)
    ((toDense_addSamePattern x y h).trans (toDense_add x y).symm)

end Ops

section Dot

variable {X : Type} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [HasDefaultFlatRepr K Ks]

/-- The dot product with a dense vector is the dense dot product of `toDense x` and `y`. -/
theorem dot_eq_dot_toDense [CommRing K] [StarAddMonoid K] [TensorRingOps Ks K]
    [LawfulTensorRingOps Ks K] [Zero X] [HasFlatRepr.LawfulZero X Ks] (x : SparseVector X I)
    (y : Tensor X I) : x.dot y = (toDense x).dot y :=
  Internal.dot_gather_eq_dot (star_zero K) x.values x.indices.table x.pattern.sorted x.indices.bounded y
    (toDense x) (getElem_toDense_index x) (getElem_toDense_of_forall_ne x)

end Dot

end SparseVector.Lemmas

end NumLean
