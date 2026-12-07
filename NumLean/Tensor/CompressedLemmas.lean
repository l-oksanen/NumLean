/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Tensor.Compressed
public import NumLean.Tensor.Algebra.ModuleLemmas
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `CompressedPattern` and `CompressedLayout`: lemmas

The theorems about `Tensor/Compressed.lean`, in the namespaces `CompressedPattern.Lemmas` and
`CompressedLayout.Lemmas`. The pointers and the indices are an `Offsets` and a `LookupMap`, so their lemmas are those
of `Tensor/LookupLemmas.lean` (`Tensor.Lemmas.Offsets.start_le_finish`, `finish_le`, `segmentOf_eq_iff`, …); what is
here is about the pattern as a whole.

* `mk?_eq_some`, `mk?_eq_none`: the checked constructor accepts the tables of checked offsets and indices that are
  sorted in every segment.
* `find_eq_some_iff`, `find_eq_none_iff`: the search finds the stored position of an inner index.
* The entry: `get_of_find_eq_some`, `get_of_find_eq_none`, a stored entry is an entry of the layout
  (`get_indices_segmentIndex`), an inner index that is not stored has the entry `0`
  (`get_eq_zero_of_not_mem`); the inner indices of a segment are distinct
  (`indices_get_segmentIndex_injective`).
* For a commutative monoid the positional sums of a layout are sums over the dense entries (`sum_segmentOf_eq_sum`,
  `sum_indices_eq_sum`): an index that is not stored contributes `g n 0`, which is `0`. They turn the segment sums of
  the segmented operations (`Tensor/IndirectLemmas.lean`) into the entry formulas of the products.
* Foreign code: `size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer`, `get_indicesBuffer`.
* `get_zero`, `get_smul`, `get_neg`, `get_addSamePattern`: the entry follows the operation on the values,
  because an entry that is not stored is `0` and the operation fixes `0` (`HasFlatRepr.smul_zero_of_flat`, …).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Lemmas

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

theorem find_eq_some_iff (o : Fin nOuter) (n : Nat) (k : Fin p.nnz) :
    p.find o n = some k ↔ p.pointers.start o ≤ k.1 ∧ k.1 < p.pointers.finish o ∧ p.indices.table[k] = n :=
  IndexArray.Lemmas.findSorted_eq_some_iff (p.sorted o) n k

theorem find_eq_none_iff (o : Fin nOuter) (n : Nat) :
    p.find o n = none ↔
      ∀ k : Fin p.nnz, p.pointers.start o ≤ k.1 → k.1 < p.pointers.finish o → p.indices.table[k] ≠ n :=
  IndexArray.Lemmas.findSorted_eq_none_iff (p.sorted o) n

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
      p.pointers.table[i] :=
  IndexArray.Lemmas.get_toBuffer _ _ i

/-- The words of `indicesBuffer` are the indices. -/
theorem get_indicesBuffer (h : nInner ≤ IndexWord.bound W) (k : Fin p.nnz) :
    IndexWord.toNat ((p.indicesBuffer W h).get k (by rw [size_indicesBuffer]; exact k.2)) =
      p.indices.table[k] :=
  IndexArray.Lemmas.get_toBuffer _ _ k

end Foreign

end CompressedPattern.Lemmas

namespace CompressedLayout.Lemmas

universe u w

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] {Y : Type w}

/-- Checked offsets and a lookup map that are increasing in every segment make a layout: `mk?` of their tables. -/
theorem mk?_eq_some {k : Nat} (pointers : Tensor.Offsets nOuter k) (indices : Tensor.LookupMap k nInner)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    mk? (nInner := nInner) pointers.table indices.table values = some ⟨⟨k, pointers, indices, h⟩, values⟩ := by
  unfold mk?
  rw [Tensor.Lemmas.Offsets.mk?_eq_some pointers.table pointers.valid pointers.getElem_last,
    Tensor.Lemmas.LookupMap.mk?_eq_some indices.table indices.bounded]
  simp [h]

/-- Arrays that are not the tables of checked offsets and a lookup map that are increasing in every segment make no
layout. -/
theorem mk?_eq_none {k : Nat} (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) (values : X^[k])
    (h : ∀ (p : Tensor.Offsets nOuter k) (i : Tensor.LookupMap k nInner), p.table = pointers →
      i.table = indices → ¬ CompressedPattern.SortedSegments p i) :
    (mk? (nInner := nInner) pointers indices values : Option (CompressedLayout X nOuter nInner)) = none := by
  unfold mk?
  split
  · rename_i ptr idx hp hi
    have e1 : ptr.table = pointers := by
      unfold Tensor.Offsets.mk? at hp
      split_ifs at hp
      cases hp
      rfl
    have e2 : idx.table = indices := by
      unfold Tensor.LookupMap.mk? at hi
      split_ifs at hi
      cases hi
      rfl
    simp [h ptr idx e1 e2]
  · rfl

/-! ### Folds over the stored entries

A fold that keeps a predicate `P` exactly when the entry passes a test `Q` satisfies `P` at the end iff its start does and
every stored entry passes: the folds of the checks of `Sparse/` (the symmetry check, the bounds of a defect) are
characterised through these. -/

/-- The stored positions of the segment `o` are the positions `k` with `start o ≤ k < finish o`. -/
theorem forall_segmentPosition_iff (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (P : Fin L.pattern.nnz → Prop) :
    (∀ t : Fin (L.pattern.pointers.segmentLength o), P (L.pattern.pointers.segmentIndex o t)) ↔
      ∀ k : Fin L.pattern.nnz, L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o → P k := by
  have hlen := Tensor.Lemmas.Offsets.start_add_segmentLength L.pattern.pointers o
  refine ⟨fun h k h1 h2 => ?_, fun h t => h _ ?_ ?_⟩
  · have e : L.pattern.pointers.segmentIndex o ⟨k.1 - L.pattern.pointers.start o, by omega⟩ = k :=
      Fin.ext (show L.pattern.pointers.start o + (k.1 - L.pattern.pointers.start o) = k.1 by omega)
    exact e ▸ h _
  · exact Nat.le_add_right _ _
  · show L.pattern.pointers.start o + t.1 < _
    omega

/-- A fold over a segment satisfies `P` iff its start does and every stored entry of the segment passes `Q`, when a
step keeps `P` iff `P` held before and the entry passes `Q`. -/
theorem foldSegment_pred_iff (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (P : Y → Prop)
    (Q : Fin nInner → X → Prop) (g : Y → Fin nInner → X → Y)
    (hg : ∀ (a : Y) (n : Fin nInner) (v : X), P (g a n v) ↔ P a ∧ Q n v) (a : Y) :
    P (L.foldSegment o a g) ↔
      P a ∧ ∀ k : Fin L.pattern.nnz, L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        Q (L.pattern.indices.get k) L.values[k] := by
  rw [CompressedLayout.foldSegment, Tensor.Offsets.foldSegment, Fin.foldl_pred_iff _ P
    (fun t => Q (L.pattern.indices.get (L.pattern.pointers.segmentIndex o t)) L.values[L.pattern.pointers.segmentIndex o t]) (fun a t => hg _ _ _) a,
    forall_segmentPosition_iff L o fun k => Q (L.pattern.indices.get k) L.values[k]]

/-- A fold over all the stored entries satisfies `P` iff its start does and every stored entry passes `Q`, when a
step keeps `P` iff `P` held before and the entry passes `Q`. -/
theorem foldStored_pred_iff (L : CompressedLayout X nOuter nInner) (P : Y → Prop)
    (Q : Fin nOuter → Fin nInner → X → Prop) (g : Y → Fin nOuter → Fin nInner → X → Y)
    (hg : ∀ (a : Y) (o : Fin nOuter) (n : Fin nInner) (v : X), P (g a o n v) ↔ P a ∧ Q o n v) (a : Y) :
    P (L.foldStored a g) ↔
      P a ∧ ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz), L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        Q o (L.pattern.indices.get k) L.values[k] :=
  Fin.foldl_pred_iff _ P (fun o => ∀ k : Fin L.pattern.nnz, L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
    Q o (L.pattern.indices.get k) L.values[k]) (fun a o => foldSegment_pred_iff L o P (Q o) _ (fun a n v => hg a o n v) a) a

/-- A fold over the stored entries of the inner index `n` satisfies `P` iff its start does and every stored entry at the
inner index `n` passes `Q`, when a step keeps `P` iff `P` held before and the entry passes `Q`. -/
theorem foldInner_pred_iff (L : CompressedLayout X nOuter nInner) (n : Fin nInner) (P : Y → Prop)
    (Q : Fin nOuter → X → Prop) (g : Y → Fin nOuter → X → Y)
    (hg : ∀ (a : Y) (o : Fin nOuter) (v : X), P (g a o v) ↔ P a ∧ Q o v) (a : Y) :
    P (L.foldInner n a g) ↔
      P a ∧ ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz), L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        L.pattern.indices.get k = n → Q o L.values[k] := by
  unfold CompressedLayout.foldInner
  refine Fin.foldl_pred_iff _ P (fun o => ∀ k : Fin L.pattern.nnz,
    L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o → L.pattern.indices.get k = n → Q o L.values[k])
    (fun a o => ?_) a
  refine (foldSegment_pred_iff L o P (fun n' v => n' = n → Q o v) _ (fun a n' v => ?_) a)
  by_cases h : n' = n
  · simp only [h, ite_true, hg, forall_const]
  · simp [h]

section Sum

variable {M : Type w} [AddCommMonoid M]

/-- The inner indices of the stored entries of a segment are distinct. -/
theorem indices_get_segmentIndex_injective (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) :
    Function.Injective fun t => L.pattern.indices.get (L.pattern.pointers.segmentIndex o t) := by
  intro t t' h
  have h' : L.pattern.indices.table[L.pattern.pointers.segmentIndex o t] =
      L.pattern.indices.table[L.pattern.pointers.segmentIndex o t'] := congrArg Fin.val h
  have hlen := Tensor.Lemmas.Offsets.start_add_segmentLength L.pattern.pointers o
  have hs := L.pattern.sorted o
  rcases Nat.lt_trichotomy t.1 t'.1 with hl | he | hg
  · exact absurd h' (Nat.ne_of_lt (hs _ _ (by simp [Tensor.Offsets.segmentIndex])
      (Fin.lt_def.2 (by simp [Tensor.Offsets.segmentIndex]; omega))
      (by simp only [Tensor.Offsets.segmentIndex]; omega)))
  · exact Fin.ext he
  · exact absurd h' (Nat.ne_of_gt (hs _ _ (by simp [Tensor.Offsets.segmentIndex])
      (Fin.lt_def.2 (by simp [Tensor.Offsets.segmentIndex]; omega))
      (by simp only [Tensor.Offsets.segmentIndex]; omega)))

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
theorem get_indices_segmentIndex (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.pointers.segmentLength o)) :
    L.get o (L.pattern.indices.get (L.pattern.pointers.segmentIndex o t)) =
      L.values[L.pattern.pointers.segmentIndex o t] := by
  have hlen := Tensor.Lemmas.Offsets.start_add_segmentLength L.pattern.pointers o
  refine get_of_find_eq_some L o _ _
    ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ _).2 ⟨?_, ?_, rfl⟩)
  · simp [Tensor.Offsets.segmentIndex]
  · simp only [Tensor.Offsets.segmentIndex]; omega

/-- An inner index that is not the index of a stored entry of the segment `o` has the entry `0`. -/
theorem get_eq_zero_of_not_mem (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner)
    (hn : n ∉ Finset.univ.image fun t =>
      L.pattern.indices.get (L.pattern.pointers.segmentIndex o t)) : L.get o n = 0 := by
  refine get_of_find_eq_none L o n
    ((CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n).2 fun k hk1 hk2 hk => hn ?_)
  have hlen := Tensor.Lemmas.Offsets.start_add_segmentLength L.pattern.pointers o
  refine Finset.mem_image.2 ⟨⟨k.1 - L.pattern.pointers.start o, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
  have e : L.pattern.pointers.segmentIndex o ⟨k.1 - L.pattern.pointers.start o, by omega⟩ = k :=
    Fin.ext (show L.pattern.pointers.start o + (k.1 - L.pattern.pointers.start o) = k.1 by omega)
  exact congrArg Fin.val ((congrArg L.pattern.indices.get e).trans (Fin.ext hk))

/-- **The positional sum over a segment is the dense sum.** The sum of `g n v` over the stored positions `k` of the
segment `o`, `n` the inner index and `v` the value of `k`, is the sum of `g n` at the entries `L.get o n` over all
the inner indices: the stored ones are visited once each, and the others contribute `g n 0 = 0`. -/
theorem sum_segmentOf_eq_sum (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (g : Fin nInner → X → M) (hg : ∀ n, g n 0 = 0) :
    ∑ k : Fin L.pattern.nnz with L.pattern.pointers.segmentOf k = o, g (L.pattern.indices.get k) L.values[k] =
      ∑ n : Fin nInner, g n (L.get o n) := by
  rw [← Tensor.Lemmas.Offsets.foldSegment_add_eq_sum L.pattern.pointers o
    (fun k => g (L.pattern.indices.get k) L.values[k]), Tensor.Offsets.foldSegment, Fin.foldl_add_eq_add_sum,
    zero_add]
  simp_rw [← get_indices_segmentIndex L o]
  rw [← Finset.sum_image (f := fun n => g n (L.get o n))
    fun t _ t' _ h => indices_get_segmentIndex_injective L o h]
  exact Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by
    rw [get_eq_zero_of_not_mem L o n hn, hg]

/-- **The positional sum over an inner index is the dense sum.** The sum of `g o v` over the stored positions `k`
whose inner index is `n`, `o` the segment and `v` the value of `k`, is the sum of `g o` at the entries `L.get o n` over
all the segments. -/
theorem sum_indices_eq_sum (L : CompressedLayout X nOuter nInner) (n : Fin nInner)
    (g : Fin nOuter → X → M) (hg : ∀ o, g o 0 = 0) :
    ∑ k : Fin L.pattern.nnz with L.pattern.indices.get k = n, g (L.pattern.pointers.segmentOf k) L.values[k] =
      ∑ o : Fin nOuter, g o (L.get o n) := by
  rw [Finset.sum_filter]
  refine (Finset.sum_fiberwise Finset.univ L.pattern.pointers.segmentOf
    (fun k => if L.pattern.indices.get k = n then g (L.pattern.pointers.segmentOf k) L.values[k] else 0)).symm.trans
    (Finset.sum_congr rfl fun o _ => ?_)
  have h := sum_segmentOf_eq_sum L o (fun n' v => if n' = n then g o v else 0) fun n' => by split_ifs <;> simp [hg]
  rw [Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ, ite_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]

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
