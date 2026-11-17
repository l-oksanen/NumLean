module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.Compressed.Fold

/-!
# When the symmetry check is true

The check `isSymmetric` folds `acc && v == w` over the stored entries, `v` at `(o, n)` and `w` the mirrored
entry `L.get n o` (`Internal/SparseMatrixSymmetry/Dispatch.lean`). This file says when that fold is `true`:

* `foldStored_and_eq_true_iff`: a fold of `acc && p o n v` from `true` is `true` iff every stored entry passes
  `p` (`foldl_and_eq_true_iff` for a `Fin.foldl`, `foldSegment_and_eq_true_iff` for a segment);
* `forall_stored_eq_get_iff`: for a square layout, every stored value equals its mirror iff the entries of the
  layout are symmetric, `∀ o n, L.get o n = L.get n o`. The cases of an entry `(o, n)` are: stored (then its
  mirror is checked at that position), only `(n, o)` stored (checked at that one: both entries are then equal
  to the stored value, which equals the `0` of the first), neither stored (both `0`);
* `foldStored_mirror_eq_true_iff`: the two together, for a lawful `==`;
* `CsrMatrix.Internal.foldStored_mirror_iff` and `CscMatrix.Internal.foldStored_mirror_iff`: the same for the
  folds that the matrices state (`isSymmetric_eq_foldStored`), in the entries `A[(i, j)]`.
-/

@[expose] public section

namespace NumLean

/-- A `Fin.foldl` of a step `g` from `a` is `true` iff `a` is and every step passes, when a step keeps the
accumulator `true` iff its own test `Q o` holds. -/
theorem Fin.foldl_eq_true_iff {n : Nat} (g : Bool → Fin n → Bool) (Q : Fin n → Prop)
    (hg : ∀ (a : Bool) (o : Fin n), g a o = true ↔ a = true ∧ Q o) (a : Bool) :
    Fin.foldl n g a = true ↔ a = true ∧ ∀ o, Q o := by
  induction n generalizing a with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, ih (fun x i => g x i.succ) (fun i => Q i.succ) (fun a o => hg a o.succ),
      hg, Fin.forall_fin_succ]
    tauto

namespace CompressedLayout.Internal

open CompressedLayout

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The stored positions of the segment `o` are the positions `k` with `start o ≤ k < stop o`. -/
theorem forall_segmentPosition_iff (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (P : Fin L.pattern.nnz → Prop) :
    (∀ t : Fin (L.pattern.segmentLength o), P (L.segmentPosition o t)) ↔
      ∀ k : Fin L.pattern.nnz, L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o → P k := by
  have hlen := L.pattern.start_add_segmentLength o
  refine ⟨fun h k h1 h2 => ?_, fun h t => h _ ?_ ?_⟩
  · have e : L.segmentPosition o ⟨k.1 - L.pattern.start o, by omega⟩ = k :=
      Fin.ext (by simp [segmentPosition]; omega)
    exact e ▸ h _
  · simp [segmentPosition]
  · simp only [segmentPosition]; omega

/-- A fold over a segment of `acc && p n v` from `acc` is `true` iff `acc` is and every stored entry of the
segment passes `p`. -/
theorem foldSegment_and_eq_true_iff (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (acc : Bool)
    (p : Fin nInner → X → Bool) :
    L.foldSegment o acc (fun acc' n v => acc' && p n v) = true ↔
      acc = true ∧ ∀ k : Fin L.pattern.nnz, L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o →
        p (L.innerIndex k) L.values[k] = true := by
  rw [CompressedLayout.foldSegment, Fin.foldl_eq_true_iff _ (fun t => p (L.innerIndex (L.segmentPosition o t))
    L.values[L.segmentPosition o t] = true) (fun a t => Iff.of_eq (Bool.and_eq_true _ _)) acc,
    forall_segmentPosition_iff L o fun k => p (L.innerIndex k) L.values[k] = true]

/-- A fold over all the stored entries of `acc && p o n v` from `true` is `true` iff every stored entry passes
`p`. -/
theorem foldStored_and_eq_true_iff (L : CompressedLayout X nOuter nInner)
    (p : Fin nOuter → Fin nInner → X → Bool) :
    L.foldStored true (fun acc o n v => acc && p o n v) = true ↔
      ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz), L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o →
        p o (L.innerIndex k) L.values[k] = true := by
  rw [CompressedLayout.foldStored, Fin.foldl_eq_true_iff _ (fun o => ∀ k : Fin L.pattern.nnz,
    L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o → p o (L.innerIndex k) L.values[k] = true)
    (fun a o => foldSegment_and_eq_true_iff L o a (p o)) true]
  simp

variable [Zero X]

/-- For a square layout: every stored value equals the entry across the diagonal iff the entries of the layout
are symmetric. -/
theorem forall_stored_eq_get_iff {n : Nat} (L : CompressedLayout X n n) :
    (∀ (o : Fin n) (k : Fin L.pattern.nnz), L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o →
        L.values[k] = L.get (L.innerIndex k) o) ↔ ∀ o m : Fin n, L.get o m = L.get m o := by
  refine ⟨fun h o m => ?_, fun h o k h1 h2 => ?_⟩
  · rcases hom : L.pattern.find o m.1 with _ | k
    · rw [L.get_of_find_eq_none o m hom]
      rcases hmo : L.pattern.find m o.1 with _ | k'
      · rw [L.get_of_find_eq_none m o hmo]
      · obtain ⟨h1, h2, h3⟩ := (L.pattern.find_eq_some_iff m o.1 k').1 hmo
        have e := h m k' h1 h2
        have hi : L.innerIndex k' = o := Fin.ext h3
        rw [hi, L.get_of_find_eq_none o m hom] at e
        rw [L.get_of_find_eq_some m o k' hmo, e]
    · obtain ⟨h1, h2, h3⟩ := (L.pattern.find_eq_some_iff o m.1 k).1 hom
      have hi : L.innerIndex k = m := Fin.ext h3
      have e := h o k h1 h2
      rw [hi] at e
      rw [L.get_of_find_eq_some o m k hom, e]
  · have hi : L.pattern.find o (L.innerIndex k).1 = some k :=
      (L.pattern.find_eq_some_iff o _ k).2 ⟨h1, h2, rfl⟩
    rw [← h o (L.innerIndex k), L.get_of_find_eq_some o _ k hi]

variable [BEq X] [LawfulBEq X]

/-- For a square layout, the fold of `acc && v == L.get n o` over the stored entries `v` at `(o, n)`, from
`true`, is `true` iff the entries of the layout are symmetric. -/
theorem foldStored_mirror_eq_true_iff {n : Nat} (L : CompressedLayout X n n) :
    (L.foldStored true fun acc o m v => acc && v == L.get m o) = true ↔
      ∀ o m : Fin n, L.get o m = L.get m o := by
  rw [foldStored_and_eq_true_iff L (fun o m v => v == L.get m o), ← forall_stored_eq_get_iff]
  simp only [beq_iff_eq]

end CompressedLayout.Internal

namespace CsrMatrix.Internal

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]
  [Zero R] [BEq R] [LawfulBEq R]

/-- The fold of `isSymmetric` of a CSR matrix is `true` iff `A[(i, j)] = A[(j, i)]` for every `i` and `j`. -/
theorem foldStored_mirror_iff (A : CsrMatrix R I I) :
    (A.layout.foldStored true fun acc i j v => acc && v == A[((fromFin j : I), (fromFin i : I))]) = true ↔
      ∀ i j : I, A[(i, j)] = A[(j, i)] := by
  have e : (fun (acc : Bool) (i j : Fin nI) (v : R) => acc && v == A[((fromFin j : I), (fromFin i : I))]) =
      fun acc i j v => acc && v == A.layout.get j i := by
    funext acc i j v
    simp only [CsrMatrix.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]
  rw [e, CompressedLayout.Internal.foldStored_mirror_eq_true_iff]
  refine ⟨fun h i j => h (toFin i) (toFin j), fun h o m => ?_⟩
  have := h (fromFin o) (fromFin m)
  simpa only [CsrMatrix.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin] using this

end CsrMatrix.Internal

namespace CscMatrix.Internal

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]
  [Zero R] [BEq R] [LawfulBEq R]

/-- The fold of `isSymmetric` of a CSC matrix is `true` iff `A[(i, j)] = A[(j, i)]` for every `i` and `j`. -/
theorem foldStored_mirror_iff (A : CscMatrix R I I) :
    (A.layout.foldStored true fun acc o n v => acc && v == A[((fromFin o : I), (fromFin n : I))]) = true ↔
      ∀ i j : I, A[(i, j)] = A[(j, i)] := by
  have e : (fun (acc : Bool) (o n : Fin nI) (v : R) => acc && v == A[((fromFin o : I), (fromFin n : I))]) =
      fun acc o n v => acc && v == A.layout.get n o := by
    funext acc o n v
    simp only [CscMatrix.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]
  rw [e, CompressedLayout.Internal.foldStored_mirror_eq_true_iff]
  refine ⟨fun h i j => ?_, fun h o m => ?_⟩
  · have := h (toFin j) (toFin i)
    simpa only [CscMatrix.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin] using this
  · have := h (fromFin m) (fromFin o)
    simpa only [CscMatrix.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin] using this

end CscMatrix.Internal

end NumLean
