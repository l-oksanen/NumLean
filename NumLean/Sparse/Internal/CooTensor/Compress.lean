module

public import NumLean.Sparse.Internal.CooTensor.ToDense
public import NumLean.Sparse.Internal.SparseVector.OfDense
public import NumLean.Sparse.Internal.SparseVector.Algebra

/-!
# `CooTensor.compress`: the folds over sorted, distinct positions

The facts behind `CooTensor.compress` and `CooTensor.toSparseVector` (`NumLean/Sparse/CooTensor.lean`),
on index arrays and tensors, so that they do not mention `CooTensor`. The positions of `compress` are
the kept positions of `SparseVector.ofDense` (`keptPositions`, `keptIndices`) for the predicate "some
entry is stored there"; they are sorted and distinct, so the entries of the compressed tensor at one
position are one entry, and its fold is that entry.
-/

@[expose] public section

namespace NumLean

universe u

namespace CooTensor.Internal

open SparseVector.Internal

/-- The positions `p < n` at which `idx` has an entry. -/
def hasEntry {m : Nat} (n : Nat) (idx : IndexArray m) : Fin n → Bool :=
  fun p => decide (∃ k : Fin m, idx[k] = p.1)

/-- The positions of the compressed tensor: those with an entry, in increasing order. -/
abbrev compressedIndices {m : Nat} (n : Nat) (idx : IndexArray m) :
    IndexArray (keptPositions n (hasEntry n idx)).length :=
  keptIndices n (hasEntry n idx)

theorem exists_compressedIndices_iff {m n : Nat} (idx : IndexArray m) (hb : idx.Bounded n)
    (q : Nat) :
    (∃ j : Fin (keptPositions n (hasEntry n idx)).length, (compressedIndices n idx)[j] = q) ↔
      ∃ k : Fin m, idx[k] = q := by
  constructor
  · rintro ⟨j, hj⟩
    rw [getElem_keptIndices] at hj
    have := (mem_keptPositions n _ _).1 (List.getElem_mem j.2)
    simp only [hasEntry, decide_eq_true_eq] at this
    exact hj ▸ this
  · rintro ⟨k, hk⟩
    have hq : q < n := hk ▸ hb k
    have hmem : (⟨q, hq⟩ : Fin n) ∈ keptPositions n (hasEntry n idx) :=
      (mem_keptPositions n _ _).2 (by simpa [hasEntry] using ⟨k, hk⟩)
    obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, hj⟩, by rw [getElem_keptIndices]; simp [hjk]⟩

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X]

/-- With exactly one entry `j` at the position `c`, the fold is the start plus that entry. -/
theorem condFold_of_unique {n : Nat} (idx : IndexArray n) (v : Tensor X (Fin n)) (c : Nat)
    (j : Fin n) (hj : ∀ k : Fin n, idx[k] = c ↔ k = j) (a : X) :
    condFold idx v c a = a + v[j] :=
  by
    unfold condFold
    simp only [hj]
    exact Fin.foldl_update_of_eq (idx := id) (fun k acc => acc + v[k]) j a j Function.injective_id rfl

variable [Zero X]

omit [Add X] in
/-- The entry found in the values of a sorted index array: `e` if the values at the positions equal to
`c` are `e`, and `e` is `0` if there is none. -/
theorem entry_findSorted {len : Nat} (idx : IndexArray len) (hs : idx.Sorted 0 len)
    (v : Tensor X (Fin len)) (c : Nat) (e : X) (hsome : ∀ j : Fin len, idx[j] = c → v[j] = e)
    (hnone : (∀ j : Fin len, idx[j] ≠ c) → e = 0) :
    Tensor.Internal.entry v (idx.findSorted 0 len c) = e := by
  cases hf : idx.findSorted 0 len c with
  | some j => exact hsome j ((IndexArray.findSorted_eq_some_iff hs c j).1 hf).2.2
  | none =>
    exact (hnone fun j hj => (IndexArray.findSorted_eq_none_iff hs c).1 hf j (Nat.zero_le _) j.2 hj).symm

omit [Add X] [Zero X] in
/-- A position stored as `(toFin i).1` is `i`. -/
theorem fromFin_eq_of_val {I : Type*} {nI : Nat} [IndexType I nI] (i : I) (q : Nat) (hq : q < nI)
    (h : q = (toFin i).1) : (fromFin ⟨q, hq⟩ : I) = i := by
  rw [show (⟨q, hq⟩ : Fin nI) = toFin i from Fin.ext h]
  exact IndexType.fromFin_toFin i

end CooTensor.Internal

end NumLean
