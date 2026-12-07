/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas

/-!
# The meaning of the segmented selection

What the loops of `Kernels.lean` select, as lists of positions, before any store. The inputs:

* `o : Offsets nSegments nValues`, the segments of the positions `k < nValues`;
* `inner : LookupMap nValues nInner`, the inner index `inner.get k` of each position;
* `rows : LookupMap m nSegments`, the selected segments, in the order of the output;
* `keep : Offsets nInner m'`, the rank table of the selected inner indices: the inner index `j` is kept iff
  `keep.start j < keep.finish j`, and its new index is then `keep.start j`.

The definitions and their facts:

* `keptInSegment o inner keep s`: the kept positions of the segment `s`, in order (`mem_keptInSegment_iff`,
  `pairwise_keptInSegment`, `keptInSegment_eq_map` as the offsets from the start of the segment,
  `length_keptInSegment` as a count);
* `keptSources o inner rows keep`: the kept positions of the segments `rows[0]`, `rows[1]`, … one after the other.
  Where `rows` is injective the segments are distinct, so the sources are distinct positions
  (`nodup_keptSources`, `length_keptSources_le`, `sum_length_keptInSegment_le`).

The laws of the loops on these lists are `KernelsSpec.lean`. The submatrix of a compressed layout
(`Sparse/Internal/Submatrix/`) is the case of the pointers and the indices of the pattern, the selection of the outer
indices and the rank table of the inner selection.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

variable {nSegments nValues nInner m m' : Nat}

/-- The positions `o.start s ≤ k < o.finish s` of the segment `s` whose inner index `j := inner.get k` is kept,
`keep.start j < keep.finish j`, in increasing order. -/
def keptInSegment (o : Offsets nSegments nValues) (inner : LookupMap nValues nInner) (keep : Offsets nInner m')
    (s : Fin nSegments) : List (Fin nValues) :=
  (List.finRange nValues).filter fun k =>
    decide (o.start s ≤ k.1 ∧ k.1 < o.finish s ∧ keep.start (inner.get k) < keep.finish (inner.get k))

/-- The kept positions of the selected segments `rows.get 0`, `rows.get 1`, …, one list after the other: entry `t`
of the selection is the position `(keptSources o inner rows keep)[t]`. -/
def keptSources (o : Offsets nSegments nValues) (inner : LookupMap nValues nInner) (rows : LookupMap m nSegments)
    (keep : Offsets nInner m') : List (Fin nValues) :=
  (List.finRange m).flatMap fun t => keptInSegment o inner keep (rows.get t)

variable (o : Offsets nSegments nValues) (inner : LookupMap nValues nInner) (rows : LookupMap m nSegments)
  (keep : Offsets nInner m')

open NumLean.Tensor.Lemmas

/-- The members of `keptInSegment`: the positions of the segment whose inner index is kept. -/
theorem mem_keptInSegment_iff (s : Fin nSegments) (k : Fin nValues) :
    k ∈ keptInSegment o inner keep s ↔
      o.start s ≤ k.1 ∧ k.1 < o.finish s ∧ keep.start (inner.get k) < keep.finish (inner.get k) := by
  simp only [keptInSegment, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- The positions kept from a segment are strictly increasing. -/
theorem pairwise_keptInSegment (s : Fin nSegments) : (keptInSegment o inner keep s).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- The kept positions of the segment `s`, as the offsets `t` from its start whose inner index is kept. -/
theorem keptInSegment_eq_map (s : Fin nSegments) :
    keptInSegment o inner keep s =
      ((List.finRange (o.finish s - o.start s)).filter fun t =>
          let k : Fin nValues := ⟨o.start s + t.1, by have := Offsets.finish_le o s; omega⟩
          decide (keep.start (inner.get k) < keep.finish (inner.get k))).map
        fun t => (⟨o.start s + t.1, by have := Offsets.finish_le o s; omega⟩ : Fin nValues) := by
  have hs := Offsets.finish_le o s
  refine (pairwise_keptInSegment o inner keep s).eq_of_mem_iff ?_ fun k => ?_
  · refine List.Pairwise.map _ (fun a b h => ?_) ((List.pairwise_lt_finRange _).filter _)
    exact Fin.lt_def.2 (by have := Fin.lt_def.1 h; simp only; omega)
  · rw [mem_keptInSegment_iff, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨k.1 - o.start s, by omega⟩, ?_, Fin.ext (by simp only; omega)⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have e : (⟨o.start s + (k.1 - o.start s), by omega⟩ : Fin nValues) = k := Fin.ext (by simp only; omega)
      rw [e]
      exact h3
    · rintro ⟨t, ht, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      exact ⟨Nat.le_add_right _ _, by simp only; omega, ht⟩

/-- The number of the kept positions of the segment `s`: the offsets `t` from its start whose inner index is
kept. -/
theorem length_keptInSegment (s : Fin nSegments) :
    (keptInSegment o inner keep s).length =
      (Finset.univ.filter fun t : Fin (o.finish s - o.start s) =>
        let k : Fin nValues := ⟨o.start s + t.1, by have := Offsets.finish_le o s; omega⟩
        keep.start (inner.get k) < keep.finish (inner.get k)).card := by
  rw [keptInSegment_eq_map, List.length_map]
  rfl

/-- A position is kept from at most one segment: the segments are disjoint. -/
theorem eq_of_mem_keptInSegment {s s' : Fin nSegments} {k : Fin nValues}
    (h : k ∈ keptInSegment o inner keep s) (h' : k ∈ keptInSegment o inner keep s') : s = s' := by
  obtain ⟨h1, h2, -⟩ := (mem_keptInSegment_iff o inner keep s k).1 h
  obtain ⟨h1', h2', -⟩ := (mem_keptInSegment_iff o inner keep s' k).1 h'
  exact ((Offsets.segmentOf_eq_iff o k s).2 ⟨h1, h2⟩).symm.trans ((Offsets.segmentOf_eq_iff o k s').2 ⟨h1', h2'⟩)

/-- Where the selected segments are distinct (`rows` injective), the sources are distinct positions. -/
theorem nodup_keptSources (hrows : Function.Injective rows.get) : (keptSources o inner rows keep).Nodup := by
  rw [keptSources, List.nodup_flatMap]
  refine ⟨fun t _ => ((pairwise_keptInSegment o inner keep _).imp fun h => Fin.ne_of_lt h).nodup, ?_⟩
  refine (List.nodup_finRange m).pairwise_of_forall_ne fun t _ t' _ htt' => ?_
  intro k hk hk'
  exact htt' (hrows (eq_of_mem_keptInSegment o inner keep hk hk'))

/-- Where the selected segments are distinct (`rows` injective), the sources are at most the positions. -/
theorem length_keptSources_le (hrows : Function.Injective rows.get) :
    (keptSources o inner rows keep).length ≤ nValues := by
  simpa using (nodup_keptSources o inner rows keep hrows).length_le_card

/-- Where the selected segments are distinct (`rows` injective), the kept positions of all of them are at most the
positions. -/
theorem sum_length_keptInSegment_le (hrows : Function.Injective rows.get) :
    ∑ t : Fin m, (keptInSegment o inner keep (rows.get t)).length ≤ nValues := by
  have := length_keptSources_le o inner rows keep hrows
  rw [keptSources, List.length_flatMap] at this
  rw [Fin.sum_univ_def]
  exact this

end Tensor.Offsets.Internal

end NumLean
