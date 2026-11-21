module

public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Tensor.IndirectLemmas

/-!
# The partial inverse of a pattern: the rank table

For a pattern `p` of a vector of length `n`, `rank p` has entry `j` (`j ≤ n`) the number of positions of `p`
below `j`. Where `j` is a position of `p` it is the number `k` with `p[k] = j`, and `rank p` of `j + 1` is
`k + 1`; elsewhere the two neighbouring entries are equal. So `j ∈ p` is `rank[j] < rank[j + 1]`
(`rank_lt_rank_succ_iff`), and then the entry is the inverse of `k ↦ p[k]` (`getElem_rank_getElem`,
`indices_getElem_rank`). It is `Tensor.countOffsets` of the positions: the counting loops of
the conversions, run on the selection of a submatrix once per call.

For the segmented selection of `Tensor/Internal/Offsets/Select/`, the rank table is `rankOffsets p`, the offsets of
the `n` positions of the vector into the `nnz` positions of `p` (`j` is kept iff `rankOffsets_kept_iff`), and the
positions are `positionMap p`, a lookup map into `Fin n` (injective, `injective_positionMap`).
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Pattern.Internal

variable {n : Nat}

/-- The rank table of `p`: entry `j` is the number of positions of `p` below `j`
(`Tensor.countOffsets` of the positions). -/
def rank (p : Pattern n) : IndexArray (n + 1) :=
  Tensor.countOffsets n p.indices p.bounded

/-- The positions of a pattern are strictly increasing, hence monotone. -/
theorem monotone_indices (p : Pattern n) : Monotone fun k : Fin p.nnz => p.indices[k] := by
  intro k k' h
  rcases h.lt_or_eq with h | h
  · exact (p.sorted k k' (Nat.zero_le _) h k'.2).le
  · rw [h]

variable (p : Pattern n)

/-- The positions of `p` below `j` are the first `rank p [j]` ones. -/
theorem lt_rank_iff (j : Nat) (hj : j < n + 1) (k : Fin p.nnz) :
    k.1 < (rank p)[j] ↔ p.indices[k] < j :=
  Tensor.Lemmas.lt_countOffsets_iff p.bounded (monotone_indices p) ⟨j, hj⟩ k

/-- The entries of the rank table are at most the number of positions. -/
theorem rank_le_nnz (j : Nat) (hj : j < n + 1) : (rank p)[j] ≤ p.nnz :=
  (Tensor.Lemmas.offsetsValid_countOffsets n p.indices p.bounded).getElem_le ⟨j, hj⟩

variable {p}

/-- The rank table is monotone. -/
theorem rank_le_rank {j j' : Nat} (h : j ≤ j') (hj' : j' < n + 1) : (rank p)[j] ≤ (rank p)[j'] := by
  have hj : j < n + 1 := by omega
  change (Tensor.countOffsets n p.indices p.bounded)[(⟨j, hj⟩ : Fin (n + 1))] ≤
    (Tensor.countOffsets n p.indices p.bounded)[(⟨j', hj'⟩ : Fin (n + 1))]
  rw [Tensor.Lemmas.getElem_countOffsets, Tensor.Lemmas.getElem_countOffsets]
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

/-- Below a position `p[k] = j` there are exactly `k` positions. -/
theorem getElem_rank_getElem_eq (k : Fin p.nnz) (j : Fin n) (hj : p.indices[k] = j.1) :
    (rank p)[j.1] = k.1 := by
  have h1 : ¬ k.1 < (rank p)[j.1] := by
    rw [lt_rank_iff p _ (by omega)]; omega
  refine le_antisymm (Nat.not_lt.1 h1) ?_
  rcases Nat.eq_zero_or_pos k.1 with h0 | h0
  · omega
  · have h2 := p.sorted ⟨k.1 - 1, by omega⟩ k (Nat.zero_le _) (by simp [Fin.lt_def]; omega) k.2
    have := (lt_rank_iff p j.1 (by omega) ⟨k.1 - 1, by omega⟩).2 (by omega)
    simp only at this
    omega

/-- Up to and including a position `p[k] = j` there are exactly `k + 1` positions. -/
theorem getElem_rank_getElem_succ (k : Fin p.nnz) (j : Fin n) (hj : p.indices[k] = j.1) :
    (rank p)[j.1 + 1] = k.1 + 1 := by
  have h1 : k.1 < (rank p)[j.1 + 1] := by
    rw [lt_rank_iff p _ (by omega)]; omega
  by_cases hk : k.1 + 1 < p.nnz
  · have h2 : ¬ k.1 + 1 < (rank p)[j.1 + 1] := by
      have := p.sorted k ⟨k.1 + 1, hk⟩ (Nat.zero_le _) (by simp [Fin.lt_def]) hk
      have h3 := lt_rank_iff p (j.1 + 1) (by omega) ⟨k.1 + 1, hk⟩
      simp only at this h3
      omega
    omega
  · have := rank_le_nnz p (j.1 + 1) (by omega)
    omega

/-- The rank table at a position of `p`: `k` at `p[k]`, `k + 1` at `p[k] + 1`. -/
theorem getElem_rank_getElem (k : Fin p.nnz) (j : Fin n) (hj : p.indices[k] = j.1) :
    (rank p)[j.1] = k.1 ∧ (rank p)[j.1 + 1] = k.1 + 1 :=
  ⟨getElem_rank_getElem_eq k j hj, getElem_rank_getElem_succ k j hj⟩

/-- The rank table steps at `j` exactly if `j` is a position: `rank[j] < rank[j + 1]` iff `j ∈ p`. -/
theorem rank_lt_rank_succ_iff (j : Fin n) : (rank p)[j.1] < (rank p)[j.1 + 1] ↔ j.1 ∈ p := by
  constructor
  · intro h
    have hk : (rank p)[j.1] < p.nnz := lt_of_lt_of_le h (rank_le_nnz p _ (by omega))
    refine ⟨⟨_, hk⟩, ?_⟩
    exact (Tensor.Lemmas.countOffsets_le_and_lt_iff p.bounded (monotone_indices p) j ⟨_, hk⟩).1
      ⟨le_rfl, h⟩
  · rintro ⟨k, hk⟩
    rw [getElem_rank_getElem_eq k j hk, getElem_rank_getElem_succ k j hk]
    exact Nat.lt_succ_self _

/-- Where `rank[j] < rank[j + 1]`, the entry is a number of a position. -/
theorem rank_lt_nnz {j : Fin n} (h : (rank p)[j.1] < (rank p)[j.1 + 1]) : (rank p)[j.1] < p.nnz :=
  lt_of_lt_of_le h (rank_le_nnz p _ (by omega))

/-- Where `rank[j] < rank[j + 1]`, the position with the number `rank[j]` is `j`. -/
theorem indices_getElem_rank {j : Fin n} (h : (rank p)[j.1] < (rank p)[j.1 + 1]) :
    p.indices[(rank p)[j.1]]'(rank_lt_nnz h) = j.1 :=
  (Tensor.Lemmas.countOffsets_le_and_lt_iff p.bounded (monotone_indices p) j
    ⟨_, rank_lt_nnz h⟩).1 ⟨le_rfl, h⟩

/-- The rank is strictly increasing at a position: `j ∈ p` and `j < j'` give `rank[j] < rank[j']`. -/
theorem rank_lt_rank {j j' : Nat} (hs : j ∈ p) (h : j < j') (hj' : j' < n + 1) :
    (rank p)[j] < (rank p)[j'] := by
  obtain ⟨k, hk⟩ := hs
  have h1 : ¬ k.1 < (rank p)[j] := by rw [lt_rank_iff p _ (by omega)]; omega
  have h2 : k.1 < (rank p)[j'] := by rw [lt_rank_iff p _ hj']; omega
  omega

/-! ### The rank table as offsets, the positions as a lookup map -/

variable (p) in
/-- The rank table of `p` as the offsets of the `n` positions of the vector into the `nnz` positions of `p`:
segment `j` is the position of `p` at `j`, of length one if `j ∈ p` and empty otherwise. -/
abbrev rankOffsets : Tensor.Offsets n p.nnz :=
  ⟨rank p, Tensor.Lemmas.offsetsValid_countOffsets n p.indices p.bounded,
    Tensor.Lemmas.getElem_countOffsets_last n p.indices p.bounded⟩

variable (p) in
/-- The positions of `p` as a lookup map: entry `k` is `p[k]`. -/
abbrev positionMap : Tensor.LookupMap p.nnz n := ⟨p.indices, p.bounded⟩

/-- Entry `k` of the positions is `p[k]`. -/
@[simp] theorem positionMap_get (k : Fin p.nnz) : (positionMap p).get k = p[k.1] := rfl

/-- The kept test of the rank table is membership: `j` is a non-empty segment of `rankOffsets p` iff `j ∈ p`. -/
theorem rankOffsets_kept_iff (j : Fin n) :
    (rankOffsets p).start j < (rankOffsets p).finish j ↔ j.1 ∈ p :=
  rank_lt_rank_succ_iff j

/-- The positions of a pattern are distinct. -/
theorem injective_positionMap : Function.Injective (positionMap p).get := by
  intro k k' h
  have h' : p.indices[k] = p.indices[k'] := congrArg Fin.val h
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd h' (Nat.ne_of_lt (p.sorted k k' (Nat.zero_le _) hk k'.2))
  · exact hk
  · exact absurd h'.symm (Nat.ne_of_lt (p.sorted k' k (Nat.zero_le _) hk k.2))

end SparseVector.Pattern.Internal

end NumLean
