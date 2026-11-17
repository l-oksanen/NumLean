module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas

/-!
# `SparseVector.ofDense`: the kept positions

The facts behind `SparseVector.ofDense` (`NumLean/Sparse/SparseVector.lean`), stated on the positions
and the indices, so that they do not mention `SparseVector`: the positions `k < n` with `p k` in
increasing order, the `IndexArray` of them (sorted and bounded), and the characterization of a dense
tensor from the kept positions.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

universe u v

/-- The positions `k` with `p k`, in increasing order. -/
def keptPositions (n : Nat) (p : Fin n → Bool) : List (Fin n) := (List.finRange n).filter p

theorem mem_keptPositions (n : Nat) (p : Fin n → Bool) (k : Fin n) :
    k ∈ keptPositions n p ↔ p k = true := by
  simp [keptPositions]

theorem pairwise_keptPositions (n : Nat) (p : Fin n → Bool) :
    (keptPositions n p).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter p

theorem sum_ite_eq_length_filter {α : Type u} (r : α → Bool) (l : List α) :
    (l.map fun i => if r i = true then 1 else 0).sum = (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : r a = true
    · simp [h, ih]; omega
    · simp [h, ih]

/-- The number of kept positions. -/
theorem length_keptPositions (n : Nat) (p : Fin n → Bool) :
    (keptPositions n p).length = (Finset.univ.filter fun k : Fin n => p k = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_def, sum_ite_eq_length_filter]
  rfl

/-- The number of positions of `I` with `q`, counted on the positions `fromFin k`. -/
theorem card_filter_fromFin {I : Type v} {nI : Nat} [IndexType I nI] (q : I → Bool) :
    (Finset.univ.filter fun k : Fin nI => q (fromFin k) = true).card =
      (Finset.univ.filter fun i : I => q i = true).card :=
  Finset.card_bij (fun k _ => (fromFin k : I)) (fun k hk => by simpa using hk)
    (fun a _ b _ h => by simpa using congrArg toFin h)
    (fun i hi => ⟨toFin i, by simpa using hi, by simp⟩)

/-- The kept positions as an `IndexArray`; the storage is chosen from the bound `n`. -/
def keptIndices (n : Nat) (p : Fin n → Bool) : IndexArray (keptPositions n p).length :=
  IndexArray.ofFn n (fun j => ((keptPositions n p)[j]).1) (fun j => ((keptPositions n p)[j]).2)

theorem getElem_keptIndices (n : Nat) (p : Fin n → Bool) (j : Fin (keptPositions n p).length) :
    (keptIndices n p)[j] = ((keptPositions n p)[j]).1 :=
  IndexArray.getElem_ofFn ..

theorem sorted_keptIndices (n : Nat) (p : Fin n → Bool) :
    (keptIndices n p).Sorted 0 (keptPositions n p).length := by
  intro i j _ hij _
  rw [getElem_keptIndices, getElem_keptIndices]
  exact List.pairwise_iff_getElem.mp (pairwise_keptPositions n p) i j i.2 j.2 hij

theorem bounded_keptIndices (n : Nat) (p : Fin n → Bool) : (keptIndices n p).Bounded n := by
  intro j
  rw [getElem_keptIndices]
  exact ((keptPositions n p)[j]).2

variable {X : Type u} {I : Type v} {Ks : Type*} {K : Type*} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [Zero X] [BEq X] [LawfulBEq X]

/-- Let `kept` be the positions where `x` is not `0`. A tensor `d` that agrees with `x` at the kept
positions and is `0` at every position that is not kept is `x`. -/
theorem eq_of_kept (x d : Tensor X I) (kept : List (Fin nI))
    (hkept : ∀ k, k ∈ kept ↔ !(x[(fromFin k : I)] == 0) = true)
    (h1 : ∀ j : Fin kept.length, d[(fromFin kept[j] : I)] = x[(fromFin kept[j] : I)])
    (h2 : ∀ i : I, (∀ j : Fin kept.length, kept[j].1 ≠ (toFin i).1) → d[i] = 0) : d = x := by
  ext i
  by_cases hx : (x[i] == 0) = true
  · rw [h2 i, eq_of_beq hx]
    intro j hj
    have hmem := (hkept _).1 (List.getElem_mem j.2)
    rw [show kept[j.1]'j.2 = toFin i from Fin.ext hj] at hmem
    simp [hx] at hmem
  · obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp ((hkept (toFin i)).2 (by simpa using hx))
    have := h1 ⟨j, hj⟩
    simp only [Fin.getElem_fin, hjk, IndexType.fromFin_toFin] at this
    exact this

/-- `eq_of_kept` with the entries at the kept positions given through an index array `idx` that lists
them: `idx[j] = kept[j]` and `d` at the position `idx[j]` is `x` at `kept[j]`. -/
theorem eq_of_kept_indices (x d : Tensor X I) (kept : List (Fin nI)) (idx : IndexArray kept.length)
    (hidx : ∀ j : Fin kept.length, idx[j] = kept[j].1) (hb : idx.Bounded nI)
    (hkept : ∀ k, k ∈ kept ↔ !(x[(fromFin k : I)] == 0) = true)
    (h1 : ∀ j : Fin kept.length, d[(fromFin ⟨idx[j], hb j⟩ : I)] = x[(fromFin kept[j] : I)])
    (h2 : ∀ i : I, (∀ j : Fin kept.length, idx[j] ≠ (toFin i).1) → d[i] = 0) : d = x :=
  eq_of_kept x d kept hkept
    (fun j => by
      have := h1 j
      rwa [show (⟨idx[j], hb j⟩ : Fin nI) = kept[j] from Fin.ext (hidx j)] at this)
    (fun i h => h2 i fun j hj => h j ((hidx j).symm.trans hj))

end SparseVector.Internal

end NumLean
