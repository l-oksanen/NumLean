/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseMatrixLemmas
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Scalar.ROpsLemmas

/-!
# When the symmetry check is true

The check `isSymmetric` folds `acc && v == w` over the stored entries, `v` at `(o, n)` and `w` the mirrored
entry `L.get n o` (`Internal/Symmetry/Dispatch.lean`). This file says when that fold is `true`:

* `foldStored_and_eq_true_iff`: a fold of `acc && p o n v` from `true` is `true` iff every stored entry passes
  `p` (`foldl_and_eq_true_iff` for a `Fin.foldl`, `foldSegment_and_eq_true_iff` for a segment);
* `forall_stored_eq_get_iff`: for a square layout, every stored value equals its mirror iff the entries of the
  layout are symmetric, `∀ o n, L.get o n = L.get n o`. The cases of an entry `(o, n)` are: stored (then its
  mirror is checked at that position), only `(n, o)` stored (checked at that one: both entries are then equal
  to the stored value, which equals the `0` of the first), neither stored (both `0`);
* `foldStored_mirror_eq_true_iff`: the two together, for a lawful `==`;
* `SparseMatrix.Internal.foldStored_mirror_iff`: the same for the fold that a sparse matrix, by rows or by columns,
  states (`isSymmetric_eq_foldStored`), in the entries `A[(i, j)]`.

The fold of the defect, `ROps.max acc (ROps.abs (v - w))`, is described the same way through an upper bound `c`
(`Lemmas.foldSegment_pred_iff`, `Lemmas.foldStored_pred_iff`, `forall_stored_mirror_iff` for a symmetric relation that holds at
`(0, 0)`): at exact real scalars it is at most `c` iff `0 ≤ c` and every entry is within `c` of its mirror
(`toReal_foldStored_max_le_iff`), so it is the sup norm of the differences over all pairs
(`SparseMatrix.Internal.toReal_symmetryDefectFold`, behind
`symmetryDefect_eq_norm`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open CompressedLayout

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- A fold over a segment of `acc && p n v` from `acc` is `true` iff `acc` is and every stored entry of the
segment passes `p`. -/
theorem foldSegment_and_eq_true_iff (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (acc : Bool)
    (p : Fin nInner → X → Bool) :
    L.foldSegment o acc (fun acc' n v => acc' && p n v) = true ↔
      acc = true ∧ ∀ k : Fin L.pattern.nnz, L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        p (L.pattern.indices.get k) L.values[k] = true := by
  rw [CompressedLayout.foldSegment, Tensor.Offsets.foldSegment, Fin.foldl_eq_true_iff _ (fun t => p (L.pattern.indices.get (L.pattern.pointers.segmentIndex o t))
    L.values[L.pattern.pointers.segmentIndex o t] = true) (fun a t => Iff.of_eq (Bool.and_eq_true _ _)) acc,
    Lemmas.forall_segmentPosition_iff L o fun k => p (L.pattern.indices.get k) L.values[k] = true]

/-- A fold over all the stored entries of `acc && p o n v` from `true` is `true` iff every stored entry passes
`p`. -/
theorem foldStored_and_eq_true_iff (L : CompressedLayout X nOuter nInner)
    (p : Fin nOuter → Fin nInner → X → Bool) :
    L.foldStored true (fun acc o n v => acc && p o n v) = true ↔
      ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz), L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        p o (L.pattern.indices.get k) L.values[k] = true := by
  rw [CompressedLayout.foldStored, Fin.foldl_eq_true_iff _ (fun o => ∀ k : Fin L.pattern.nnz,
    L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o → p o (L.pattern.indices.get k) L.values[k] = true)
    (fun a o => foldSegment_and_eq_true_iff L o a (p o)) true]
  simp

variable [Zero X]

/-- For a square layout: every stored value equals the entry across the diagonal iff the entries of the layout
are symmetric. -/
theorem forall_stored_eq_get_iff {n : Nat} (L : CompressedLayout X n n) :
    (∀ (o : Fin n) (k : Fin L.pattern.nnz), L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        L.values[k] = L.get (L.pattern.indices.get k) o) ↔ ∀ o m : Fin n, L.get o m = L.get m o := by
  refine ⟨fun h o m => ?_, fun h o k h1 h2 => ?_⟩
  · rcases hom : L.pattern.find o m.1 with _ | k
    · rw [CompressedLayout.Lemmas.get_of_find_eq_none L o m hom]
      rcases hmo : L.pattern.find m o.1 with _ | k'
      · rw [CompressedLayout.Lemmas.get_of_find_eq_none L m o hmo]
      · obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern m o.1 k').1 hmo
        have e := h m k' h1 h2
        have hi : L.pattern.indices.get k' = o := Fin.ext h3
        rw [hi, CompressedLayout.Lemmas.get_of_find_eq_none L o m hom] at e
        rw [CompressedLayout.Lemmas.get_of_find_eq_some L m o k' hmo, e]
    · obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o m.1 k).1 hom
      have hi : L.pattern.indices.get k = m := Fin.ext h3
      have e := h o k h1 h2
      rw [hi] at e
      rw [CompressedLayout.Lemmas.get_of_find_eq_some L o m k hom, e]
  · have hi : L.pattern.find o (L.pattern.indices.get k).1 = some k :=
      (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ k).2 ⟨h1, h2, rfl⟩
    rw [← h o (L.pattern.indices.get k), CompressedLayout.Lemmas.get_of_find_eq_some L o _ k hi]

/-- For a square layout and a relation `Q` that is symmetric and holds at `(0, 0)`: every stored value is in `Q`
with the entry across the diagonal iff every entry is in `Q` with its mirror. The cases of an entry `(o, m)` are those
of `forall_stored_eq_get_iff`: stored, only `(m, o)` stored (then `Q` holds the other way round), neither (`Q 0 0`). -/
theorem forall_stored_mirror_iff {n : Nat} (L : CompressedLayout X n n) (Q : X → X → Prop)
    (hQ : ∀ a b, Q a b → Q b a) (h0 : Q 0 0) :
    (∀ (o : Fin n) (k : Fin L.pattern.nnz), L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
        Q L.values[k] (L.get (L.pattern.indices.get k) o)) ↔ ∀ o m : Fin n, Q (L.get o m) (L.get m o) := by
  refine ⟨fun h o m => ?_, fun h o k h1 h2 => ?_⟩
  · rcases hom : L.pattern.find o m.1 with _ | k
    · rw [CompressedLayout.Lemmas.get_of_find_eq_none L o m hom]
      rcases hmo : L.pattern.find m o.1 with _ | k'
      · rw [CompressedLayout.Lemmas.get_of_find_eq_none L m o hmo]
        exact h0
      · obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern m o.1 k').1 hmo
        have e := h m k' h1 h2
        have hi : L.pattern.indices.get k' = o := Fin.ext h3
        rw [hi, CompressedLayout.Lemmas.get_of_find_eq_none L o m hom] at e
        rw [CompressedLayout.Lemmas.get_of_find_eq_some L m o k' hmo]
        exact hQ _ _ e
    · obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o m.1 k).1 hom
      have hi : L.pattern.indices.get k = m := Fin.ext h3
      have e := h o k h1 h2
      rw [hi] at e
      rw [CompressedLayout.Lemmas.get_of_find_eq_some L o m k hom]
      exact e
  · have hi : L.pattern.find o (L.pattern.indices.get k).1 = some k :=
      (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ k).2 ⟨h1, h2, rfl⟩
    have := h o (L.pattern.indices.get k)
    rwa [CompressedLayout.Lemmas.get_of_find_eq_some L o _ k hi] at this

variable [BEq X] [LawfulBEq X]

/-- For a square layout, the fold of `acc && v == L.get n o` over the stored entries `v` at `(o, n)`, from
`true`, is `true` iff the entries of the layout are symmetric. -/
theorem foldStored_mirror_eq_true_iff {n : Nat} (L : CompressedLayout X n n) :
    (L.foldStored true fun acc o m v => acc && v == L.get m o) = true ↔
      ∀ o m : Fin n, L.get o m = L.get m o := by
  rw [foldStored_and_eq_true_iff L (fun o m v => v == L.get m o), ← forall_stored_eq_get_iff]
  simp only [beq_iff_eq]

end CompressedLayout.Internal

namespace SparseMatrix.Internal

universe v

variable {o : SparseMatrix.Orientation} {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v}
  {nI : Nat} [IndexType I nI] [Zero R] [BEq R] [LawfulBEq R]

/-- The fold of `isSymmetric` of a sparse matrix, by rows or by columns, is `true` iff `A[(i, j)] = A[(j, i)]` for
every `i` and `j`. -/
theorem foldStored_mirror_iff (A : SparseMatrix o R I I) :
    (A.foldStored true fun acc i j v => acc && v == A[((j : I), (i : I))]) = true ↔
      ∀ i j : I, A[(i, j)] = A[(j, i)] := by
  unfold SparseMatrix.foldStored
  cases o
  · have e : (fun (acc : Bool) (a b : Fin nI) (v : R) => acc && v == A[((fromFin b : I), (fromFin a : I))]) =
        fun acc a b v => acc && v == A.layout.get b a := by
      funext acc a b v
      simp only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin]
    refine Iff.trans (Iff.of_eq (congrArg (· = true) (congrArg (fun f => A.layout.foldStored true f) e))) ?_
    rw [CompressedLayout.Internal.foldStored_mirror_eq_true_iff]
    refine ⟨fun h i j => h (toFin i) (toFin j), fun h a b => ?_⟩
    have := h (fromFin a) (fromFin b)
    simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin] using this
  · have e : (fun (acc : Bool) (a b : Fin nI) (v : R) => acc && v == A[((fromFin a : I), (fromFin b : I))]) =
        fun acc a b v => acc && v == A.layout.get b a := by
      funext acc a b v
      simp only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin]
    refine Iff.trans (Iff.of_eq (congrArg (· = true) (congrArg (fun f => A.layout.foldStored true f) e))) ?_
    rw [CompressedLayout.Internal.foldStored_mirror_eq_true_iff]
    refine ⟨fun h i j => ?_, fun h a b => ?_⟩
    · have := h (toFin j) (toFin i)
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin] using this
    · have := h (fromFin b) (fromFin a)
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin] using this

end SparseMatrix.Internal

/-! ### The symmetry defect at exact real scalars

The defect folds `ROps.max acc (ROps.abs (v - w))` over the stored values `v` with their mirrors `w`, from `0`. At a
scalar with exact `toReal` (`LawfulROps`) its value is at most `c` iff `0 ≤ c` and every stored entry is within `c`
of its mirror (`foldStored_pred_iff`), iff `0 ≤ c` and every entry, stored or not, is within `c` of its mirror
(`forall_stored_mirror_iff`: an entry with only its mirror stored is seen from the mirror, one with neither is
`|0 - 0| = 0`). That is the sup norm of the differences, by `pi_norm_le_iff_of_nonneg`. -/

namespace CompressedLayout.Internal

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [ROps X] [ToReal X] [LawfulROps X]

/-- The defect fold of a square layout is at most `c` iff `0 ≤ c` and every entry is within `c` of its mirror. -/
theorem toReal_foldStored_max_le_iff {n : Nat} (L : CompressedLayout X n n) (c : ℝ) :
    toReal (L.foldStored 0 fun acc o m v => ROps.max acc (ROps.abs (v - L.get m o))) ≤ c ↔
      0 ≤ c ∧ ∀ o m : Fin n, |toReal (L.get o m) - toReal (L.get m o)| ≤ c := by
  rw [Lemmas.foldStored_pred_iff L (fun acc => toReal acc ≤ c) (fun o m v => |toReal v - toReal (L.get m o)| ≤ c) _
    (fun a o m v => by
      simp only [LawfulROps.toReal_max, LawfulROps.toReal_abs, LawfulROps.toReal_sub, max_le_iff]) 0,
    LawfulRCOps.toReal_zero (K := X)]
  exact and_congr_right fun hc => forall_stored_mirror_iff L (fun v w => |toReal v - toReal w| ≤ c)
    (fun a b h => by rwa [abs_sub_comm]) (by simp [LawfulRCOps.toReal_zero (K := X), hc])

end CompressedLayout.Internal

universe v

namespace SparseMatrix.Internal

variable {o : SparseMatrix.Orientation} {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v}
  {nI : Nat} [IndexType I nI] [ROps R] [ToReal R] [LawfulROps R]

/-- The fold of `symmetryDefect` of a sparse matrix, by rows or by columns, at exact real scalars, is the sup norm of the
differences `toReal A[i, j] - toReal A[j, i]` over all pairs. -/
theorem toReal_symmetryDefectFold [Fintype I] (A : SparseMatrix o R I I) :
    toReal (A.foldStored 0 fun acc i j v => ROps.max acc (ROps.abs (v - A[((j : I), (i : I))]))) =
      ‖fun ij : I × I => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])‖ := by
  unfold SparseMatrix.foldStored
  cases o
  · have e : (fun (acc : R) (a b : Fin nI) (v : R) =>
        ROps.max acc (ROps.abs (v - A[((fromFin b : I), (fromFin a : I))]))) =
        fun acc a b v => ROps.max acc (ROps.abs (v - A.layout.get b a)) := by
      funext acc a b v
      simp only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin]
    refine Eq.trans (congrArg (fun f => toReal (A.layout.foldStored 0 f)) e) ?_
    refine eq_of_forall_ge_iff fun c => (CompressedLayout.Internal.toReal_foldStored_max_le_iff A.layout c).trans ?_
    constructor
    · rintro ⟨hc, h⟩
      refine (pi_norm_le_iff_of_nonneg hc).2 fun ij => ?_
      rw [Real.norm_eq_abs]
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get] using h (toFin ij.1) (toFin ij.2)
    · intro h
      have hc := (norm_nonneg _).trans h
      refine ⟨hc, fun a b => ?_⟩
      have := (pi_norm_le_iff_of_nonneg hc).1 h ((fromFin a : I), (fromFin b : I))
      rw [Real.norm_eq_abs] at this
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin] using this
  · have e : (fun (acc : R) (a b : Fin nI) (v : R) =>
        ROps.max acc (ROps.abs (v - A[((fromFin a : I), (fromFin b : I))]))) =
        fun acc a b v => ROps.max acc (ROps.abs (v - A.layout.get b a)) := by
      funext acc a b v
      simp only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin]
    refine Eq.trans (congrArg (fun f => toReal (A.layout.foldStored 0 f)) e) ?_
    refine eq_of_forall_ge_iff fun c => (CompressedLayout.Internal.toReal_foldStored_max_le_iff A.layout c).trans ?_
    constructor
    · rintro ⟨hc, h⟩
      refine (pi_norm_le_iff_of_nonneg hc).2 fun ij => ?_
      rw [Real.norm_eq_abs]
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get] using h (toFin ij.2) (toFin ij.1)
    · intro h
      have hc := (norm_nonneg _).trans h
      refine ⟨hc, fun a b => ?_⟩
      have := (pi_norm_le_iff_of_nonneg hc).1 h ((fromFin b : I), (fromFin a : I))
      rw [Real.norm_eq_abs] at this
      simpa only [SparseMatrix.Lemmas.getElem_eq_get, SparseMatrix.get, IndexType.toFin_fromFin] using this

end SparseMatrix.Internal

end NumLean
