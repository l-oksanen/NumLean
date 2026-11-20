module

public import NumLean.Sparse.Internal.Compressed.CompressByInnerFormula
public import NumLean.Tensor.RadixSort
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Tensor.CompressedLemmas

/-!
# The CSR↔CSC conversion under a stable sort of the inner indices

The conversion `compressByInner` (`CompressByInner.lean`) sorts the stored positions of a layout
`L : CompressedLayout X a b` stably by their inner index: a permutation `σ` (sorted position ↦ stored
position) with `Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ` (`Tensor.StableSortOf`).
These are the facts that make the arrays it builds those of the formula
(`Internal.compressByInnerFormula`, `CompressByInnerFormula.lean`):

* `countOffsets_segment_iff_of_sort`: the segment `s` of the counted pointers
  `countOffsets b L.pattern.indices` is the sorted positions whose inner index is `s`;
* `outer_lt_of_sort`: within one inner index, the outer indices along the sort increase strictly
  (stability, `outer_mono`, and two positions of a segment with one inner index are equal);
* `linear_eq_keptPositions_of_sort`: the inner-major positions `outer + a * inner` read along the sort are
  the kept positions of the formula (`keptPositions (b * a) (Internal.storedByInner L)`), so there are
  `nnz` of them (`length_keptPositions_storedByInner`);
* `eq_of_entries`: two layouts are equal when their arrays agree entry by entry.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal

namespace Internal

variable (L : CompressedLayout X a b) {σ : Fin L.pattern.nnz → Fin L.pattern.nnz}

/-! ### The counted pointers along the sort -/

/-- The sorted positions below the pointer `t` of the counted pointers are those whose inner index is
below `t`: the count of `getElem_countOffsets` does not change along the bijection `σ`, and the inner
indices read along `σ` are non-decreasing. -/
theorem lt_countOffsets_iff_of_sort (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ)
    (t : Fin (b + 1)) (p : Fin L.pattern.nnz) :
    p.1 < (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[t] ↔
      L.pattern.indices[σ p] < t.1 := by
  have hcard : (Finset.univ.filter fun k : Fin L.pattern.nnz => L.pattern.indices[k] < t.1).card =
      (Finset.univ.filter fun q : Fin L.pattern.nnz => L.pattern.indices[σ q] < t.1).card := by
    refine (Finset.card_bij (fun q _ => σ q) (fun q hq => ?_) (fun q _ q' _ h => hσ.injective h)
      (fun k hk => ?_)).symm
    · simpa using hq
    · obtain ⟨q, rfl⟩ := (Tensor.Lemmas.StableSortOf.surjective hσ) k
      exact ⟨q, by simpa using hk, rfl⟩
  have hm : Monotone fun q : Fin L.pattern.nnz => L.pattern.indices[σ q] :=
    fun q q' h => hσ.monotone q q' h
  rw [Tensor.Lemmas.getElem_countOffsets, hcard]
  constructor
  · intro hp
    refine Nat.lt_of_not_le fun hs => Nat.lt_irrefl p.1 (Nat.lt_of_lt_of_le hp ?_)
    refine ((Finset.card_le_card fun j hj => ?_).trans_eq (Fin.card_Iio p))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Iio.2 (Fin.not_le.1 fun hpj => Nat.not_lt.2 (hs.trans (hm hpj)) hj)
  · intro hp
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1) ((Fin.card_Iic p).symm.trans_le ?_)
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_of_le_of_lt (hm (Finset.mem_Iic.1 hj)) hp

/-- The segment `s` of the counted pointers is the sorted positions whose inner index is `s`. -/
theorem countOffsets_segment_iff_of_sort (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ)
    (s : Fin b) (p : Fin L.pattern.nnz) :
    (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[s.castSucc] ≤ p.1 ∧
        p.1 < (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[s.succ] ↔
      L.pattern.indices[σ p] = s.1 := by
  rw [← Nat.not_lt, lt_countOffsets_iff_of_sort L hσ, lt_countOffsets_iff_of_sort L hσ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-! ### The outer indices along the sort -/

/-- Two stored positions of one segment with the same inner index are equal: the indices increase
strictly within a segment. -/
theorem eq_of_outer_eq_of_indices_eq {k k' : Fin L.pattern.nnz}
    (ho : L.pattern.outer k = L.pattern.outer k') (hi : L.pattern.indices[k] = L.pattern.indices[k']) :
    k = k' := by
  have hs := L.pattern.sorted (L.pattern.outer k)
  have h1 := CompressedPattern.Lemmas.start_outer_le L.pattern k
  have h2 := CompressedPattern.Lemmas.lt_stop_outer L.pattern k
  have h1' := CompressedPattern.Lemmas.start_outer_le L.pattern k'
  have h2' := CompressedPattern.Lemmas.lt_stop_outer L.pattern k'
  rw [← ho] at h1' h2'
  rcases lt_trichotomy k k' with c | c | c
  · exact absurd hi (Nat.ne_of_lt (hs k k' h1 c h2'))
  · exact c
  · exact absurd hi.symm (Nat.ne_of_lt (hs k' k h1' c h2))

/-- Within one inner index, the outer indices read along the sort increase strictly: the sort is
stable, the segments of the stored positions are in order, and one segment holds an inner index once. -/
theorem outer_lt_of_sort (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ)
    {p q : Fin L.pattern.nnz} (hpq : p < q)
    (he : L.pattern.indices[σ p] = L.pattern.indices[σ q]) :
    L.pattern.outer (σ p) < L.pattern.outer (σ q) := by
  have hst := hσ.stable p q hpq he
  rcases (CompressedPattern.Lemmas.outer_mono L.pattern hst.le).lt_or_eq with c | c
  · exact c
  · exact absurd (eq_of_outer_eq_of_indices_eq L c he) (Fin.ne_of_lt hst)

/-! ### The kept positions of the formula -/

/-- The inner-major position of the stored position `k`: its inner index and its segment. -/
abbrev innerMajor (k : Fin L.pattern.nnz) : Fin (b * a) :=
  toFin ((⟨L.pattern.indices[k], L.pattern.bounded k⟩ : Fin b), L.pattern.outer k)

/-- An inner-major position holds a stored entry exactly when it is the position of a stored position. -/
private theorem storedByInner_iff (r : Fin (b * a)) :
    storedByInner L r = true ↔ ∃ k : Fin L.pattern.nnz, innerMajor L k = r := by
  rw [storedByInner, Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).1 hk
    refine ⟨k, ?_⟩
    have ho := CompressedPattern.Lemmas.outer_eq_of_mem L.pattern k _ h1 h2
    have hr : r = toFin (r.divNat, r.modNat) := (IndexType.toFin_fromFin r).symm
    rw [hr, innerMajor, ho]
    congr 2
    exact Fin.ext h3
  · rintro ⟨k, rfl⟩
    obtain ⟨hn, ho⟩ := divNat_modNat_toFin (L.pattern.outer k)
      (⟨L.pattern.indices[k], L.pattern.bounded k⟩ : Fin b)
    refine ⟨k, ?_⟩
    rw [innerMajor, hn, ho]
    exact (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).2
      ⟨CompressedPattern.Lemmas.start_outer_le L.pattern k, CompressedPattern.Lemmas.lt_stop_outer L.pattern k, rfl⟩

/-- The inner-major positions `outer + a * inner` of the stored positions, read along the sort, are the
kept positions of the formula, in the same order: both lists are strictly increasing and have the same
members. -/
theorem linear_eq_keptPositions_of_sort (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ) :
    List.ofFn (fun p : Fin L.pattern.nnz =>
        (toFin ((⟨L.pattern.indices[σ p], L.pattern.bounded (σ p)⟩ : Fin b),
          L.pattern.outer (σ p)) : Fin (b * a))) =
      keptPositions (b * a) (storedByInner L) := by
  have hL1 : (List.ofFn (fun p : Fin L.pattern.nnz => innerMajor L (σ p))).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro p q hpq
    rw [Fin.lt_def, IndexType.val_toFin_pair, IndexType.val_toFin_pair]
    have hfin : ∀ {m : Nat} (x : Fin m), (toFin x).1 = x.1 := fun _ => rfl
    simp only [hfin]
    have hm := hσ.monotone p q hpq.le
    have ho := (L.pattern.outer (σ p)).2
    rcases hm.lt_or_eq with c | c
    · have : a * (L.pattern.indices[σ p] + 1) ≤ a * L.pattern.indices[σ q] := Nat.mul_le_mul_left _ c
      rw [Nat.mul_succ] at this
      have e1 := Nat.mul_comm a L.pattern.indices[σ p]
      have e2 := Nat.mul_comm a L.pattern.indices[σ q]
      omega
    · have := outer_lt_of_sort L hσ hpq c
      simp only [c]
      exact Nat.add_lt_add_left (Fin.lt_def.1 this) _
  refine hL1.eq_of_mem_iff (pairwise_keptPositions _ _) fun r => ?_
  rw [mem_keptPositions, storedByInner_iff, List.mem_ofFn]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨σ p, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨p, rfl⟩ := (Tensor.Lemmas.StableSortOf.surjective hσ) k
    exact ⟨p, rfl⟩

/-- The formula keeps `nnz` positions. -/
theorem length_keptPositions_storedByInner
    (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ) :
    (keptPositions (b * a) (storedByInner L)).length = L.pattern.nnz := by
  rw [← linear_eq_keptPositions_of_sort L hσ, List.length_ofFn]

end Internal

/-! ### Equality of layouts -/

/-- Two layouts are equal when the numbers of entries, the pointers, the indices and the values agree
entry by entry. -/
theorem Internal.eq_of_entries {L M : CompressedLayout X a b} (hn : L.pattern.nnz = M.pattern.nnz)
    (hp : ∀ i : Fin (a + 1), L.pattern.pointers[i] = M.pattern.pointers[i])
    (hi : ∀ j : Fin L.pattern.nnz,
      L.pattern.indices[j] = M.pattern.indices[(⟨j.1, hn ▸ j.2⟩ : Fin M.pattern.nnz)])
    (hv : ∀ j : Fin L.pattern.nnz, L.values[j] = M.values[(⟨j.1, hn ▸ j.2⟩ : Fin M.pattern.nnz)]) :
    L = M := by
  obtain ⟨⟨n, ptr, idx, h1, h2, h3, h4⟩, v⟩ := L
  obtain ⟨⟨m, ptr', idx', h1', h2', h3', h4'⟩, w⟩ := M
  simp only at hn
  subst hn
  have hptr : ptr = ptr' := IndexArray.Lemmas.ext hp
  subst hptr
  have hidx : idx = idx' := IndexArray.Lemmas.ext hi
  subst hidx
  have hvw : v = w := Tensor.Lemmas.ext fun j => hv j
  subst hvw
  rfl

end CompressedLayout

end NumLean
