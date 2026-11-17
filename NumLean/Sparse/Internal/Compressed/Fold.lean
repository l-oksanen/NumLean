module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Sparse.Internal.Compressed.Segment

/-!
# The folds of a compressed layout

`foldSegment L o init f` folds the stored entries of the segment `o` (a row of CSR, a column of CSC) in
stored order; `foldInner L n init f` folds the stored entries whose inner index is `n`, segment by
segment, so in increasing stored position; `foldStored L init f` folds all the stored entries,
segment by segment. They are the loops the products and the symmetry check are stated with:
the fold fixes the order of the additions, so at floats they are the specification of a sequential
evaluation and nothing more.

For a commutative monoid the order does not matter and the folds that add are sums over the dense
entries `L.get o n` (`foldSegment_add_eq_sum`, `foldInner_add_eq_sum`): an index that is not stored
contributes `g n 0`, which is `0`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u w

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] {Y : Type w}

/-- The stored position of the entry `t` of the segment `o`: `start o + t`. -/
def segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) : Fin L.pattern.nnz :=
  ⟨L.pattern.start o + t.1, by have := L.pattern.start_add_segmentLength_le o; omega⟩

/-- The inner index of the stored position `k`, as a `Fin nInner` (the pattern is bounded). -/
def innerIndex (L : CompressedLayout X nOuter nInner) (k : Fin L.pattern.nnz) : Fin nInner :=
  ⟨L.pattern.indices[k], L.pattern.bounded k⟩

/-- Fold `f` over the stored entries of the segment `o`, in stored order: `f acc n v` for the inner
index `n` and the value `v` at `start o`, then `start o + 1`, …, up to `stop o`. The additions of a
fold that adds happen in stored order. -/
@[specialize] def foldSegment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (init : Y)
    (f : Y → Fin nInner → X → Y) : Y :=
  Fin.foldl (L.pattern.segmentLength o)
    (fun acc t => f acc (L.innerIndex (L.segmentPosition o t)) L.values[L.segmentPosition o t]) init

/-- Fold `f` over the stored entries whose inner index is `n`: `f acc o v` for every segment `o` that
stores `n`, with the value `v` stored there. The segments are visited in order and each one by
`foldSegment`, so the additions of a fold that adds happen in increasing stored position; the work is
one pass over the stored entries, with no search of the segment of a position. -/
@[specialize] def foldInner (L : CompressedLayout X nOuter nInner) (n : Fin nInner) (init : Y)
    (f : Y → Fin nOuter → X → Y) : Y :=
  Fin.foldl nOuter
    (fun acc o => L.foldSegment o acc fun acc' n' v => if n' = n then f acc' o v else acc') init

/-- Fold `f` over all the stored entries, segment by segment and in stored order within a segment:
`f acc o n v` for the segment `o`, the inner index `n` and the value `v` of every stored entry, in
increasing stored position. -/
@[specialize] def foldStored (L : CompressedLayout X nOuter nInner) (init : Y)
    (f : Y → Fin nOuter → Fin nInner → X → Y) : Y :=
  Fin.foldl nOuter (fun acc o => L.foldSegment o acc fun acc' n v => f acc' o n v) init

section Sum

variable {M : Type w} [AddCommMonoid M]

/-- A `Fin.foldl` loop that adds `h t` from `a` is `a` plus the sum of the `h t`. -/
theorem _root_.Fin.foldl_add_eq_add_sum (m : Nat) (a : M) (h : Fin m → M) :
    Fin.foldl m (fun acc t => acc + h t) a = a + ∑ t, h t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc, add_assoc]

/-- The inner indices of the stored entries of a segment are distinct. -/
theorem innerIndex_segmentPosition_injective (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) : Function.Injective fun t => L.innerIndex (L.segmentPosition o t) := by
  intro t t' h
  have h' : L.pattern.indices[L.segmentPosition o t] = L.pattern.indices[L.segmentPosition o t'] :=
    congrArg Fin.val h
  have hlen := L.pattern.start_add_segmentLength o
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

/-- The stored entries of a segment are entries of the layout. -/
theorem get_innerIndex_segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) :
    L.get o (L.innerIndex (L.segmentPosition o t)) = L.values[L.segmentPosition o t] := by
  have hlen := L.pattern.start_add_segmentLength o
  refine L.get_of_find_eq_some o _ _ ((L.pattern.find_eq_some_iff o _ _).2 ⟨?_, ?_, rfl⟩)
  · simp [segmentPosition]
  · simp only [segmentPosition]; omega

/-- An inner index that is not the index of a stored entry of the segment `o` has the entry `0`. -/
theorem get_eq_zero_of_not_mem (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner)
    (hn : n ∉ Finset.univ.image fun t => L.innerIndex (L.segmentPosition o t)) : L.get o n = 0 := by
  refine L.get_of_find_eq_none o n ((L.pattern.find_eq_none_iff o n).2 fun k hk1 hk2 hk => hn ?_)
  have hlen := L.pattern.start_add_segmentLength o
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
  simp_rw [← L.get_innerIndex_segmentPosition o]
  rw [← Finset.sum_image (f := fun n => g n (L.get o n))
    fun t _ t' _ h => L.innerIndex_segmentPosition_injective o h]
  exact Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by
    rw [L.get_eq_zero_of_not_mem o n hn, hg]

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
    rw [e, L.foldSegment_add_eq_sum o acc (fun n' v => if n' = n then g o v else 0)
      (fun n' => by split_ifs <;> simp [hg]), Finset.sum_ite_eq']
    simp
  rw [foldInner]
  simp_rw [step]
  exact Fin.foldl_add_eq_add_sum nOuter a _

end Sum

end CompressedLayout

end NumLean
