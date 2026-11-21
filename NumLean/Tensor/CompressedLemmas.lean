module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Tensor.Compressed
public import NumLean.Tensor.Algebra.ModuleLemmas
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `CompressedPattern` and `CompressedLayout`: lemmas

The theorems about `Tensor/Compressed.lean`, in the namespaces `CompressedPattern.Lemmas` and
`CompressedLayout.Lemmas`. The proof obligations of the definitions (`CompressedPattern.Lemmas.exists_lt_stop`,
`start_add_segmentLength_le`) stay in that file.

* The pointers: `start_le_stop`, `stop_le_nnz`, `start_le_nnz`, `stop_le_start`, `start_mono`, `stop_mono`,
  `start_add_segmentLength`.
* `find_eq_some_iff`, `find_eq_none_iff`: the search finds the stored position of an inner index.
* The segment `outer p k` that holds the stored position `k` has `start ≤ k < stop` (`start_outer_le`,
  `lt_stop_outer`), is the only one (`outer_eq_of_mem`), and the segments of the stored positions are in
  order (`outer_mono`); it is `segmentOf` of the pointers read as `Offsets` (`outer_eq_segmentOf`).
* The entry: `get_of_find_eq_some`, `get_of_find_eq_none`, a stored entry is an entry of the layout
  (`get_innerIndex_segmentPosition`), an inner index that is not stored has the entry `0`
  (`get_eq_zero_of_not_mem`); the inner indices of a segment are distinct
  (`innerIndex_segmentPosition_injective`).
* For a commutative monoid the folds that add are sums over the dense entries (`foldSegment_add_eq_sum`,
  `foldInner_add_eq_sum`): an index that is not stored contributes `g n 0`, which is `0`.
* Foreign code: `size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer`, `get_indicesBuffer`.
* `get_zero`, `get_smul`, `get_neg`, `get_addSamePattern`: the entry follows the operation on the values,
  because an entry that is not stored is `0` and the operation fixes `0` (`HasFlatRepr.smul_zero_of_flat`, …).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Lemmas

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

theorem start_eq (o : Fin nOuter) : p.start o = p.pointers[o.1] := rfl

theorem stop_eq (o : Fin nOuter) : p.stop o = p.pointers[o.1 + 1] := rfl

theorem start_le_stop (o : Fin nOuter) : p.start o ≤ p.stop o :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (by simp))

theorem stop_le_nnz (o : Fin nOuter) : p.stop o ≤ p.nnz :=
  IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid _

theorem start_le_nnz (o : Fin nOuter) : p.start o ≤ p.nnz :=
  (start_le_stop p o).trans (stop_le_nnz p o)

/-- The segments follow each other: the end of a segment is at most the start of a later one. -/
theorem stop_le_start {o o' : Fin nOuter} (h : o < o') : p.stop o ≤ p.start o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (by have := Fin.lt_def.1 h; show o.1 + 1 ≤ o'.1; omega))

theorem start_mono {o o' : Fin nOuter} (h : o ≤ o') : p.start o ≤ p.start o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (Fin.le_def.1 h))

theorem stop_mono {o o' : Fin nOuter} (h : o ≤ o') : p.stop o ≤ p.stop o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 h)))

theorem start_add_segmentLength (o : Fin nOuter) : p.start o + p.segmentLength o = p.stop o := by
  have := start_le_stop p o
  unfold segmentLength; omega

theorem find_eq_some_iff (o : Fin nOuter) (n : Nat) (k : Fin p.nnz) :
    p.find o n = some k ↔ p.start o ≤ k.1 ∧ k.1 < p.stop o ∧ p.indices[k] = n :=
  IndexArray.Lemmas.findSorted_eq_some_iff (p.sorted o) n k

theorem find_eq_none_iff (o : Fin nOuter) (n : Nat) :
    p.find o n = none ↔ ∀ k : Fin p.nnz, p.start o ≤ k.1 → k.1 < p.stop o → p.indices[k] ≠ n :=
  IndexArray.Lemmas.findSorted_eq_none_iff (p.sorted o) n

/-- The segment of `k` ends after `k`. -/
theorem lt_stop_outer (k : Fin p.nnz) : k.1 < p.stop (p.outer k) :=
  Fin.find_spec (p := fun o : Fin nOuter => k.1 < p.stop o) (Lemmas.exists_lt_stop p k)

/-- The segment of `k` starts at or before `k`: the segment before it ends at or before `k`. -/
theorem start_outer_le (k : Fin p.nnz) : p.start (p.outer k) ≤ k.1 := by
  have hmin := fun {j : Fin nOuter} (hj : j < p.outer k) =>
    Fin.find_min (p := fun o : Fin nOuter => k.1 < p.stop o) (Lemmas.exists_lt_stop p k) hj
  generalize p.outer k = o at hmin ⊢
  rw [start_eq]
  rcases Nat.eq_zero_or_pos o.1 with h0 | hpos
  · have := IndexArray.Lemmas.OffsetsValid.zero p.pointersValid
    have e : p.pointers[o.1] = p.pointers[(⟨0, p.pointersValid.size_pos⟩ : Fin (nOuter + 1))] :=
      congrArg p.pointers.get (Fin.ext h0)
    omega
  · have := hmin (j := ⟨o.1 - 1, by omega⟩) (Fin.lt_def.2 (by show o.1 - 1 < o.1; omega))
    rw [stop_eq] at this
    have e : o.1 - 1 + 1 = o.1 := by omega
    simp only [e] at this
    omega

/-- A segment with `start ≤ k < stop` is the segment of `k`. -/
theorem outer_eq_of_mem (k : Fin p.nnz) (o : Fin nOuter) (h1 : p.start o ≤ k.1)
    (h2 : k.1 < p.stop o) : p.outer k = o := by
  rcases lt_trichotomy (p.outer k) o with h | h | h
  · have := stop_le_start p h
    have := lt_stop_outer p k
    omega
  · exact h
  · exact absurd h2
      (Fin.find_min (p := fun o : Fin nOuter => k.1 < p.stop o) (Lemmas.exists_lt_stop p k) h)

/-- The segment of a stored position is the segment of the position among the pointers, read as offsets. -/
theorem outer_eq_segmentOf (k : Fin p.nnz) :
    p.outer k = (⟨p.pointers, p.pointersValid, p.getElem_pointers_last⟩ : Tensor.Offsets nOuter p.nnz).segmentOf k :=
  rfl

/-- The segment of a later stored position is not before the segment of an earlier one. -/
theorem outer_mono {k k' : Fin p.nnz} (h : k ≤ k') : p.outer k ≤ p.outer k' := by
  refine Fin.not_lt.1 fun hlt => ?_
  have := stop_le_start p hlt
  have := start_outer_le p k
  have := lt_stop_outer p k'
  have := Fin.le_def.1 h
  omega

section Foreign

open IndexArray (IndexWord)

variable {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

@[simp] theorem size_pointersBuffer (h : p.nnz < IndexWord.bound W) :
    (p.pointersBuffer W h).size = nOuter + 1 :=
  IndexArray.Lemmas.size_toBuffer _ _

@[simp] theorem size_indicesBuffer (h : nInner ≤ IndexWord.bound W) :
    (p.indicesBuffer W h).size = p.nnz :=
  IndexArray.Lemmas.size_toBuffer _ _

/-- The words of `pointersBuffer` are the pointers. -/
theorem get_pointersBuffer (h : p.nnz < IndexWord.bound W) (i : Fin (nOuter + 1)) :
    IndexWord.toNat ((p.pointersBuffer W h).get i (by rw [size_pointersBuffer]; exact i.2)) =
      p.pointers[i] :=
  IndexArray.Lemmas.get_toBuffer _ _ i

/-- The words of `indicesBuffer` are the indices. -/
theorem get_indicesBuffer (h : nInner ≤ IndexWord.bound W) (k : Fin p.nnz) :
    IndexWord.toNat ((p.indicesBuffer W h).get k (by rw [size_indicesBuffer]; exact k.2)) =
      p.indices[k] :=
  IndexArray.Lemmas.get_toBuffer _ _ k

end Foreign

end CompressedPattern.Lemmas

namespace CompressedLayout.Lemmas

universe u w

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] {Y : Type w}

section Sum

variable {M : Type w} [AddCommMonoid M]

/-- The inner indices of the stored entries of a segment are distinct. -/
theorem innerIndex_segmentPosition_injective (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) : Function.Injective fun t => L.innerIndex (L.segmentPosition o t) := by
  intro t t' h
  have h' : L.pattern.indices[L.segmentPosition o t] = L.pattern.indices[L.segmentPosition o t'] :=
    congrArg Fin.val h
  have hlen := CompressedPattern.Lemmas.start_add_segmentLength L.pattern o
  have hs := L.pattern.sorted o
  rcases Nat.lt_trichotomy t.1 t'.1 with hl | he | hg
  · exact absurd h' (Nat.ne_of_lt (hs _ _ (by simp [segmentPosition, CompressedPattern.start])
      (Fin.lt_def.2 (by simp [segmentPosition]; omega))
      (by simp only [segmentPosition]; unfold CompressedPattern.stop at hlen; omega)))
  · exact Fin.ext he
  · exact absurd h' (Nat.ne_of_gt (hs _ _ (by simp [segmentPosition, CompressedPattern.start])
      (Fin.lt_def.2 (by simp [segmentPosition]; omega))
      (by simp only [segmentPosition]; unfold CompressedPattern.stop at hlen; omega)))

variable [Zero X]

/-- `get` is `Tensor.Internal.entry` at the position that the search found. -/
theorem get_eq_entry (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) :
    L.get o n = Tensor.Internal.entry L.values (L.pattern.find o n.1) := by
  unfold get Tensor.Internal.entry
  cases L.pattern.find o n.1 <;> rfl

/-- The entry at a position that the search found is the stored value. -/
theorem get_of_find_eq_some (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (k : Fin L.pattern.nnz) (h : L.pattern.find o n.1 = some k) :
    L.get o n = L.values[k] := by
  simp only [get, h]

/-- The entry at a position that is not stored is `0`. -/
theorem get_of_find_eq_none (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (h : L.pattern.find o n.1 = none) : L.get o n = 0 := by
  simp only [get, h]

/-- The stored entries of a segment are entries of the layout. -/
theorem get_innerIndex_segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) :
    L.get o (L.innerIndex (L.segmentPosition o t)) = L.values[L.segmentPosition o t] := by
  have hlen := CompressedPattern.Lemmas.start_add_segmentLength L.pattern o
  refine get_of_find_eq_some L o _ _ ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ _).2 ⟨?_, ?_, rfl⟩)
  · simp [segmentPosition]
  · simp only [segmentPosition]; omega

/-- An inner index that is not the index of a stored entry of the segment `o` has the entry `0`. -/
theorem get_eq_zero_of_not_mem (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner)
    (hn : n ∉ Finset.univ.image fun t => L.innerIndex (L.segmentPosition o t)) : L.get o n = 0 := by
  refine get_of_find_eq_none L o n ((CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n).2 fun k hk1 hk2 hk => hn ?_)
  have hlen := CompressedPattern.Lemmas.start_add_segmentLength L.pattern o
  refine Finset.mem_image.2 ⟨⟨k.1 - L.pattern.start o, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
  have e : L.segmentPosition o ⟨k.1 - L.pattern.start o, by omega⟩ = k :=
    Fin.ext (by simp [segmentPosition]; omega)
  simp [e, innerIndex, hk]

/-- A fold over a segment that adds `g n v` is the sum of `g n` at the entries of the segment `o`
over all the inner indices: the stored ones are visited once each, and the others contribute
`g n 0 = 0`. -/
theorem foldSegment_add_eq_sum (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (a : M)
    (g : Fin nInner → X → M) (hg : ∀ n, g n 0 = 0) :
    L.foldSegment o a (fun acc n v => acc + g n v) = a + ∑ n : Fin nInner, g n (L.get o n) := by
  rw [foldSegment, Fin.foldl_add_eq_add_sum]
  congr 1
  simp_rw [← get_innerIndex_segmentPosition L o]
  rw [← Finset.sum_image (f := fun n => g n (L.get o n))
    fun t _ t' _ h => innerIndex_segmentPosition_injective L o h]
  exact Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by
    rw [get_eq_zero_of_not_mem L o n hn, hg]

/-- A fold over the entries of the inner index `n` that adds `g o v` is the sum of `g o` at the
entries `(o, n)` over all the segments. -/
theorem foldInner_add_eq_sum (L : CompressedLayout X nOuter nInner) (n : Fin nInner) (a : M)
    (g : Fin nOuter → X → M) (hg : ∀ o, g o 0 = 0) :
    L.foldInner n a (fun acc o v => acc + g o v) = a + ∑ o : Fin nOuter, g o (L.get o n) := by
  have step : ∀ (o : Fin nOuter) (acc : M),
      L.foldSegment o acc (fun acc' n' v => if n' = n then acc' + g o v else acc') =
        acc + g o (L.get o n) := by
    intro o acc
    have e : (fun acc' n' v => if n' = n then acc' + g o v else acc') =
        fun acc' n' v => acc' + (if n' = n then g o v else 0) := by
      funext acc' n' v; split_ifs <;> simp
    rw [e, foldSegment_add_eq_sum L o acc (fun n' v => if n' = n then g o v else 0)
      (fun n' => by split_ifs <;> simp [hg]), Finset.sum_ite_eq']
    simp
  rw [foldInner]
  simp_rw [step]
  exact Fin.foldl_add_eq_add_sum nOuter a _

end Sum

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
/-- Nothing is stored in the zero layout. -/
@[simp] theorem get_zero [Zero X] (o : Fin nOuter) (n : Fin nInner) :
    (0 : CompressedLayout X nOuter nInner).get o n = 0 := by
  unfold get
  cases (0 : CompressedLayout X nOuter nInner).pattern.find o n.1 with
  | none => rfl
  | some k => exact k.elim0

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem get_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K)
    (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) :
    (c • L).get o n = c • L.get o n := by
  rw [get_eq_entry, get_eq_entry]
  exact Tensor.Internal.entry_map L.values (L.pattern.find o n.1) _ (c • ·)
    (HasFlatRepr.smul_zero_of_flat c) fun k => Tensor.Lemmas.getElem_smul c L.values k

theorem get_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) (n : Fin nInner) : (-L).get o n = -L.get o n := by
  rw [get_eq_entry, get_eq_entry]
  exact Tensor.Internal.entry_map L.values (L.pattern.find o n.1) _ Neg.neg
    HasFlatRepr.neg_zero_of_flat fun k => Tensor.Lemmas.getElem_neg L.values k

theorem get_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (L M : CompressedLayout X nOuter nInner)
    (h : L.pattern = M.pattern) (o : Fin nOuter) (n : Fin nInner) :
    (L.addSamePattern M h).get o n = L.get o n + M.get o n := by
  obtain ⟨pL, vL⟩ := L
  obtain ⟨pM, vM⟩ := M
  cases h
  rw [get_eq_entry, get_eq_entry, get_eq_entry]
  exact Tensor.Internal.entry_add vL (pL.find o n.1) vM _
    HasFlatRepr.add_zero_of_flat fun k => Tensor.Lemmas.getElem_add _ _ k

end Ops

end CompressedLayout.Lemmas

end NumLean
