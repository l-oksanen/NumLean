module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Tensor.RadixSort

/-!
# The formula of `CompressedLayout.compressByInner` and its laws

The meaning of `compressByInner` (`Sparse/Compressed.lean`): the formula, its facts under a stable sort of the inner
indices, and the sort facts that the kernel (`Kernels.lean`) is built from. They are here and not in
`KernelsSpec.lean` because the definition of `compressByInnerKernel` uses them as proofs of the facts of the pattern
that it returns, so they must be built before the kernel. The rest of the family: `Kernels.lean` (the kernel),
`KernelsSpec.lean` (a result of the kernel is the formula), `Dispatch.lean` (the dispatch and the equation).

* **The formula.** A layout with `a` segments over inner indices below `b` (the rows of a CSR matrix over its columns)
  has the same entries as a layout with `b` segments over inner indices below `a` (the columns over the
  rows). `Internal.compressByInnerFormula L` lists the inner-major positions `r = outer + a * inner` (a
  position of `Fin (b * a)`, whose segment of the result is `r.divNat` and inner index `r.modNat`) of the
  stored entries of `L` in increasing order (`SparseVector.Internal.keptPositions` of
  `Internal.storedByInner`), reads them as a linear pattern of the result (`CompressedLayout.Internal.ofLinear`),
  and takes the stored value `L.get (r % a) (r / a)` at each: one search per position of `b * a`. The
  values are moved, never added, so the entries are equal for every `X`
  (`Internal.get_compressByInnerFormula`).
  
  It is the formula of `compressByInner` (`Sparse/Compressed.lean`, written there with `Pattern.filter` and `ofLinear`,
  the same term) and the cold branch of its dispatch, `@[noinline, nospecialize]` so that it is compiled once.
* **The formula under a stable sort of the inner indices.** The conversion sorts the stored positions of a layout
  `L : CompressedLayout X a b` stably by their inner index: `countOffsets_segment_iff_of_sort`,
  `outer_lt_of_sort`, `linear_eq_keptPositions_of_sort` (the kept positions of the formula, read along the sort),
  `eq_of_entries` (two layouts are equal when their arrays agree entry by entry).
* **The sort facts of the kernel.** `stableSortOf_radixSortAt?`, `sorted_gather_of_sort`.
-/

@[expose] public section

namespace NumLean

/-! ## The formula -/

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal

/-- The inner-major position `r` of `Fin (b * a)` holds a stored entry of `L`: the inner index
`r.divNat` is stored in the segment `r.modNat`. -/
def Internal.storedByInner (L : CompressedLayout X a b) (r : Fin (b * a)) : Bool :=
  (L.pattern.find r.modNat r.divNat.1).isSome

/-- The inner-major positions `outer + a * inner` of the stored entries of `L`, in increasing order: the
linear pattern of `compressByInner L`. The storage is chosen from the bound `b * a`. -/
def Internal.patternByInner (L : CompressedLayout X a b) : SparseVector.Pattern (b * a) :=
  ⟨(keptPositions (b * a) (Internal.storedByInner L)).length,
    keptIndices (b * a) (Internal.storedByInner L), sorted_keptIndices _ _, bounded_keptIndices _ _⟩

/-- The formula of `compressByInner`, its meaning and the cold branch of its dispatch: the inner-major
positions of the stored entries (`Internal.patternByInner`), the pattern `ofLinear` of them, and the
stored values `L.get (r % a) (r / a)`, moved and never added. One search per position of `b * a`.
`nospecialize`: a specialised copy would build the closure of `storedByInner`, and the formula is called once
per conversion, in the cold branch. -/
@[noinline, nospecialize] def Internal.compressByInnerFormula [Zero X] (L : CompressedLayout X a b) :
    CompressedLayout X b a :=
  Internal.ofLinear (Internal.patternByInner L) (Tensor.ofFn fun j =>
    let r := (keptPositions (b * a) (Internal.storedByInner L))[j]
    L.get r.modNat r.divNat)

/-- The outer index of every stored entry is below the number of segments: the bound of
`positions 1 0 a`. -/
theorem Internal.outer_lt (L : CompressedLayout X a b) (k : Fin L.pattern.nnz) :
    (L.pattern.outer k).1 * 1 + L.pattern.indices[k] * 0 < a := by
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  exact (L.pattern.outer k).2

/-- The inner-major position of `(n, o)` splits back into `o` and `n`. -/
theorem Internal.divNat_modNat_toFin (o : Fin a) (n : Fin b) :
    (toFin (n, o) : Fin (b * a)).divNat = n ∧ (toFin (n, o) : Fin (b * a)).modNat = o := by
  have h := IndexType.fromFin_toFin (n, o)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The entries of `Internal.compressByInnerFormula L` are those of `L` with the outer and inner index
exchanged: exact for every `X`, since the values are moved and never added. -/
theorem Internal.get_compressByInnerFormula [Zero X] (L : CompressedLayout X a b) (o : Fin a)
    (n : Fin b) : (Internal.compressByInnerFormula L).get n o = L.get o n := by
  rw [Internal.compressByInnerFormula, Internal.get_ofLinear, SparseVector.Lemmas.getElem_eq_get,
    SparseVector.Internal.get_eq_entry]
  obtain ⟨hn, ho⟩ := Internal.divNat_modNat_toFin o n
  refine CooTensor.Internal.entry_findSorted _ (sorted_keptIndices _ _) _ _ _
    (fun j hj => ?_) (fun h => ?_)
  · refine (Tensor.Lemmas.getElem_ofFn _ j).trans ?_
    have hr : (keptPositions (b * a) (Internal.storedByInner L))[j] = toFin (n, o) :=
      Fin.ext ((getElem_keptIndices _ _ j).symm.trans hj)
    have key : ∀ r : Fin (b * a), r = toFin (n, o) → L.get r.modNat r.divNat = L.get o n := by
      rintro r rfl
      rw [hn, ho]
    exact key _ hr
  · -- `(n, o)` is not kept, so `n` is not stored in the segment `o`
    have hs : Internal.storedByInner L (toFin (n, o)) = false := by
      refine Bool.eq_false_iff.2 fun hs => ?_
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((mem_keptPositions _ _ _).2 hs)
      exact h ⟨i, hi⟩ ((getElem_keptIndices _ _ ⟨i, hi⟩).trans (congrArg Fin.val he))
    rw [Internal.storedByInner, hn, ho, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    exact CompressedLayout.Lemmas.get_of_find_eq_none L o n hs

end CompressedLayout

/-! ## The formula under a stable sort of the inner indices -/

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

/-! ## The sort facts of the kernel -/

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal IndexInteger IndexArray.Internal Tensor
open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι]

/-- On the store `s` of the inner indices of `L` (the link `hx`), a result of `Tensor.Internal.radixSortAt?` is a stable
sort of the inner indices. -/
theorem Internal.stableSortOf_radixSortAt? (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hx : Quot.mk _ (wrap s hs) = L.pattern.indices)
    {perm : LookupMap L.pattern.nnz L.pattern.nnz} (h : Tensor.Internal.radixSortAt? s hs b = some perm) :
    Tensor.StableSortOf (fun k => L.pattern.indices[k]) perm.get :=
  Tensor.Internal.radixSortAt?_spec s hs b (fun k => L.pattern.indices[k])
    (fun k hk => (toNat_uget_eq_entry hx k hk).symm) L.pattern.bounded h

/-- The outer indices gathered along a stable sort of the inner indices increase strictly within each
segment of the counted pointers. -/
theorem Internal.sorted_gather_of_sort (L : CompressedLayout X a b)
    {perm : LookupMap L.pattern.nnz L.pattern.nnz}
    (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) perm.get) (o : Fin b) :
    (LookupMap.comp (⟨CompressedPattern.Internal.positionsCompiled L.pattern 1 0 a (Internal.outer_lt L),
      CompressedPattern.Internal.bounded_positionsCompiled L.pattern 1 0 a (Internal.outer_lt L)⟩ : LookupMap L.pattern.nnz a)
      perm).table.Sorted
      (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[o.castSucc]
      (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[o.succ] := by
  intro i j hi hij hj
  rw [Tensor.Lemmas.LookupMap.getElem_table_comp, Tensor.Lemmas.LookupMap.getElem_table_comp,
    CompressedPattern.Internal.getElem_positionsCompiled, CompressedPattern.Internal.getElem_positionsCompiled]
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have hij' := Fin.lt_def.1 hij
  have ei := (Internal.countOffsets_segment_iff_of_sort L hσ o i).1 ⟨hi, by omega⟩
  have ej := (Internal.countOffsets_segment_iff_of_sort L hσ o j).1 ⟨by omega, hj⟩
  exact Fin.lt_def.1 (Internal.outer_lt_of_sort L hσ hij (ei.trans ej.symm))

end CompressedLayout

end NumLean
