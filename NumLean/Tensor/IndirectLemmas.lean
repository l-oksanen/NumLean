/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Indirect
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.ViewLemmas
public import NumLean.Tensor.LookupLemmas
public import NumLean.Tensor.Internal.Bucket.Formula
public import NumLean.Scalar.Integers
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemmas of indirect access

The theorems about `Tensor/Indirect.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `getElem_gather`: entry `i` of `gather xs map` is `xs[map.get i]`;
* `getElem_scatterAdd`: entry `i` of `dst.scatterAdd map src` is `dst[i] + ∑ k with map.get k = i, src[k]`;
* `getNat!_data_eq`: the entry of a `UInt64` tensor as a word of its data;
* `Offsets.getElem_positions`: entry `k` of `o.positions values so si bound h` is `o.segmentOf k * so + values[k] * si`;
* `Ragged.mk?_eq_some`, `mk?_eq_none` and the segment lemmas of `Ragged` (`start_le_finish`,
  `finish_le_nValues`, `start_add_segmentLength`, `segment_data`, `segment_layout`,
  `segment_layout_apply`); the lemmas of the offsets are in `Tensor/LookupLemmas.lean`;
* `Ragged.getElem_segmentFold_add_eq_sum`: entry `s` of `xs.segmentFold 0 (· + ·)` is the sum of the values of segment `s`
  (the segment sum), then `Ragged.getElem_segmentFold`: entry `s` of `segmentFold` is the fold of the segment, for every `X`;
* `Ragged.getElem_segmentGatherDot`: entry `s` of `xs.segmentGatherDot map x` is the sum of
  `xs.values[k] * x[map.get k]` over the positions of segment `s` (at a semiring), then
  `Ragged.getElem_segmentGatherDot_eq_foldSegment`: it is the fold of the segment in increasing position from `0`, for
  every `R` with `Zero`, `Add` and `Mul`;
* `Ragged.getElem_scatterAddScaled`: entry `i` of `xs.scatterAddScaled map scale dst` is `dst[i]` plus the sum of the values
  `xs.values[k]` scaled by the entry of `scale` of their segment, over the positions `k` with `map.get k = i`, then
  `Ragged.getElem_scatterAddScaled_eq_foldl`: it is the fold over the segments, in increasing position from `dst[i]`, for
  every `R` with `Add` and `Mul`;
* `Ragged.getElem_segmentGatherRowsDot` and `Ragged.getElem_scatterAddScaledRows`: the entries `(s, l)` and `(i, l)` of the
  row-block forms are the sums of the scalar forms at the column `l` (at a semiring, an additive commutative monoid with
  `Mul`), then `Ragged.getElem_segmentGatherRowsDot_eq_foldSegment` and `Ragged.getElem_scatterAddScaledRows_eq_foldl`:
  the folds, in the order of the scalar forms, for every `R`;
* `Bucketed.mk?_eq_some`, `mk?_eq_none`, `sourceMap_get`, `stableSortOf_sourceMap`, `sourceMap_get_eq_sort`,
  `getElem_gather`, and `bucket?_eq_none_iff`, `keys_of_bucket?_eq_some`;
* `getElem_countOffsets`, `offsetsValid_countOffsets`,
  `getElem_countOffsets_last`, `lt_countOffsets_iff`, `countOffsets_le_and_lt_iff`, and along a stable sort of the keys
  (`StableSortOf`, `Tensor/Lookup.lean`) `lt_countOffsets_iff_of_sort`, `countOffsets_le_and_lt_iff_of_sort`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

/-! ## Gathering entries through a lookup map -/

section Gather

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

@[simp]
theorem getElem_gather {m n : Nat} (xs : X^[n]) (map : LookupMap m n) (i : Fin m) :
    (gather xs map)[i] = xs[map.get i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro component hcomponent
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  have h := TensorType.getElem_copyGather (Ks := Ks) (width := nX) xs.flat map i
    ⟨component, hcomponent⟩
  have hk : (map.get i : Nat) * nX + component < ArrayType.size xs.data := by
    rw [xs.size_data]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get i).2 hcomponent
  rw [← get_data_eq_getElem_flat xs _ hk] at h
  exact (get_data_eq_getElem_flat _ _ _).trans h

end Gather

/-! ## Scatter-add through a lookup map -/

section Scatter

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- At a commutative monoid, entry `i` of `dst.scatterAdd map src` is `dst[i]` plus the sum of the entries of `src`
that the map sends to `i`. The order in which the run-time loop adds them (table order, the accumulator on the left,
`Tensor.Internal.getElem_scatterAdd`) does not show here. -/
theorem getElem_scatterAdd [AddCommMonoid X] {m n : Nat} (dst : X^[n]) (map : LookupMap m n) (src : X^[m])
    (i : Fin n) :
    (dst.scatterAdd map src)[i] = dst[i] + ∑ k : Fin m with map.get k = i, src[k] := by
  rw [scatterAdd, Internal.getElem_scatterAdd, Finset.sum_filter, ← Fin.foldl_add_eq_add_sum]
  congr 1
  funext acc k
  split_ifs <;> simp

end Scatter

/-! ## Words of a tensor of `UInt64` -/

section Words

/-- The entry `i` of a `UInt64` tensor is the word `i` of its data, read by `Buffer.getNat!`. -/
theorem getNat!_data_eq {n : Nat} (t : UInt64^[n]) (i : Fin n) :
    t.data.getNat! i = t[i].toNat := by
  rw [getElem_eq_get]
  simp only [Tensor.get, HasFlatRepr.get]
  have : i.1 < t.data.size := by have := t.size_data; simp [ArrayType.size] at this; omega
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ this]
  congr 1
  simp [ArrayType.get, Tensor.offset]
  rfl

end Words

/-! ## The positions of offsets -/

/-- Entry `k` of `o.positions values so si bound h` is `o.segmentOf k * so + values[k] * si`. -/
theorem Offsets.getElem_positions {nSegments nValues : Nat} (o : Offsets nSegments nValues)
    (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) (k : Fin nValues) :
    (o.positions values so si bound h)[k] = (o.segmentOf k).1 * so + values[k] * si :=
  Offsets.Internal.getElem_positions o values so si bound h k

/-! ## Ragged tensors -/

section Ragged

namespace Ragged

open NumLean.Tensor.Ragged

variable {X : Type u} {nSegments nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Valid offsets whose last entry is `nValues` are accepted. -/
@[simp]
theorem mk?_eq_some (values : X^[nValues]) (offsets : IndexArray (nSegments + 1))
    (h : offsets.OffsetsValid nValues) (hl : offsets[nSegments] = nValues) :
    mk? values offsets = some { values, offsets := ⟨offsets, h, hl⟩ } := by
  simp [mk?, Offsets.mk?_eq_some offsets h hl]

/-- Offsets that are not valid, or whose last entry is not `nValues`, are rejected. -/
theorem mk?_eq_none (values : X^[nValues]) (offsets : IndexArray (nSegments + 1))
    (h : ¬ (offsets.OffsetsValid nValues ∧ offsets[nSegments] = nValues)) : mk? values offsets = none := by
  simp [mk?, Offsets.mk?_eq_none offsets h]

theorem start_le_finish (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    xs.start i ≤ xs.finish i :=
  Offsets.start_le_finish xs.offsets i

theorem finish_le_nValues (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    xs.finish i ≤ nValues :=
  Offsets.finish_le xs.offsets i

theorem start_add_segmentLength (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    xs.start i + xs.segmentLength i = xs.finish i :=
  Nat.add_sub_of_le (start_le_finish xs i)

@[simp]
theorem segment_data (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    (xs.segment i).data = xs.values := rfl

/-- The layout of a segment is precisely its CSR half-open interval. -/
theorem segment_layout (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    (xs.segment i).layout =
      Layout.contiguous1D (xs.start i) (Lemmas.Offsets.start_add_segmentLength_le xs.offsets i) := rfl

/-- Evaluating a segment layout selects the corresponding packed payload index. -/
theorem segment_layout_apply (xs : Ragged X nSegments nValues) (i : Fin nSegments)
    (j : Fin (xs.segmentLength i)) :
    (xs.segment i).layout h(j.1) = h((xs.offsets.segmentIndex i j).1) := by
  exact FinHTupleMap.Lemmas.eval_contiguous1D (len := xs.segmentLength i) (xs.start i)
    (Lemmas.Offsets.start_add_segmentLength_le xs.offsets i) h(j.1)

/-- **The segment sum.** Entry `s` of `xs.segmentFold 0 (· + ·)` is the sum of the values of segment `s`, the values
`xs.values[k]` at the positions `k` with `xs.offsets.segmentOf k = s`. -/
theorem getElem_segmentFold_add_eq_sum [AddCommMonoid X]
    (xs : Ragged X nSegments nValues) (s : Fin nSegments) :
    (xs.segmentFold (Ys := Ks) (0 : X) (· + ·))[s] = ∑ k : Fin nValues with xs.offsets.segmentOf k = s, xs.values[k] :=
  (Tensor.Lemmas.getElem_ofFn _ s).trans (Offsets.foldSegment_add_eq_sum xs.offsets s fun k => xs.values[k])

/-- Entry `s` of `segmentFold` is the fold over the values of segment `s`, in stored order. -/
theorem getElem_segmentFold {Y : Type y} {Ys : Type v'} {L : Type w'} {nY : Nat}
    [HasDefaultFlatRepr Y Ys] [ArrayType Ys L] [HasFlatRepr Y Ys nY]
    (xs : Ragged X nSegments nValues) (init : Y) (f : Y → X → Y) (s : Fin nSegments) :
    (xs.segmentFold init f)[s] = xs.offsets.foldSegment s init fun acc k => f acc xs.values[k] :=
  Tensor.Lemmas.getElem_ofFn _ s

section SegmentGatherDot

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {n : Nat}

/-- **The segment sum of the gathered operand.** Entry `s` of `xs.segmentGatherDot map x` is the sum, over the
positions `k` of segment `s`, of the value `xs.values[k]` times the entry `x[map.get k]` of the operand gathered
through `map`. -/
theorem getElem_segmentGatherDot [NonUnitalNonAssocSemiring R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (x : R^[n]) (s : Fin nSegments) :
    (xs.segmentGatherDot map x)[s] =
      ∑ k : Fin nValues with xs.offsets.segmentOf k = s, xs.values[k] * x[map.get k] := by
  rw [segmentGatherDot, Ragged.Internal.getElem_segmentGatherDot]
  exact Offsets.foldSegment_add_eq_sum xs.offsets s fun k => xs.values[k] * x[map.get k]

/-- Entry `s` of `segmentGatherDot` is the fold over the positions of segment `s`, in increasing position from `0`,
the value on the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_segmentGatherDot_eq_foldSegment [Zero R] [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (x : R^[n]) (s : Fin nSegments) :
    (xs.segmentGatherDot map x)[s] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k] * x[map.get k] :=
  Ragged.Internal.getElem_segmentGatherDot xs.offsets xs.values map x s

end SegmentGatherDot

section ScatterAddScaled

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {n : Nat}

/-- **The scatter-add of the scaled values.** Entry `i` of `xs.scatterAddScaled map scale dst` is `dst[i]` plus the sum of
the values `xs.values[k]`, each scaled by the entry `scale[s]` of its segment `s = xs.offsets.segmentOf k`, over the
positions `k` that `map` sends to `i`: the form of `Tensor.Lemmas.getElem_scatterAdd`. -/
theorem getElem_scatterAddScaled [AddCommMonoid R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments]) (dst : R^[n]) (i : Fin n) :
    (xs.scatterAddScaled map scale dst)[i] =
      dst[i] + ∑ k : Fin nValues with map.get k = i, xs.values[k] * scale[xs.offsets.segmentOf k] := by
  rw [scatterAddScaled, Ragged.Internal.getElem_scatterAddScaled]
  -- every segment adds the sum of its terms: `h s k` is the term of the position `k` in the segment `s`
  let h : Fin nSegments → Fin nValues → R := fun s k =>
    if map.get k = i then xs.values[k] * scale[s] else 0
  have hseg : ∀ (s : Fin nSegments) (acc : R),
      xs.offsets.foldSegment s acc (fun acc' k => if map.get k = i then acc' + xs.values[k] * scale[s] else acc') =
        acc + ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k := fun s acc => by
    rw [← Offsets.foldSegment_add_eq_add_sum xs.offsets s acc (h s)]
    congr 1
    funext acc' k
    simp only [h]
    split_ifs <;> simp
  simp_rw [hseg]
  rw [Fin.foldl_add_eq_add_sum nSegments dst[i] fun s => ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k]
  congr 1
  -- regroup the sum over the segments and their positions into the sum over the positions
  rw [Finset.sum_filter]
  calc ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k
      = ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s,
          h (xs.offsets.segmentOf k) k :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.1 hk).2]
    _ = ∑ k : Fin nValues, h (xs.offsets.segmentOf k) k :=
        Finset.sum_fiberwise Finset.univ xs.offsets.segmentOf fun k => h (xs.offsets.segmentOf k) k
    _ = _ := Finset.sum_congr rfl fun k _ => rfl

/-- Entry `i` of `scatterAddScaled` is the fold over the segments `s`, each of `foldSegment s`, of the additions of
`xs.values[k] * scale[s]` at the positions `k` with `map.get k = i`, in increasing position, from `dst[i]`, the value on
the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_scatterAddScaled_eq_foldl [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments]) (dst : R^[n]) (i : Fin n) :
    (xs.scatterAddScaled map scale dst)[i] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + xs.values[k] * scale[s] else acc') dst[i] :=
  Ragged.Internal.getElem_scatterAddScaled xs.offsets xs.values map scale dst i

end ScatterAddScaled

section Rows

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {n w : Nat}

/-- The entry of a matrix read flat: `x` reindexed to `Fin (a * m)` has at `a' * m + l` the entry `(a', l)`. -/
private theorem getElem_reindex_flat {X : Type} {Xs : Type} {K : Type} {nX : Nat} {a m : Nat}
    [HasDefaultFlatRepr X Xs] [ArrayType Xs K] [HasFlatRepr X Xs nX] (x : X^[a, m]) (a' : Fin a) (l : Fin m) :
    (x.reindex (J := Fin (a * m)) rfl)[(⟨a'.1 * m + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right a'.2 l.2⟩ :
      Fin (a * m))] = x[a', l] := by
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  have hf := IndexType.fromFin_toFin ((a', l) : Fin a × Fin m)
  rw [IndexType.toFin_pair] at hf
  exact congrArg (fun z => x[z]) hf

/-- The entry `(s, l)` of `segmentGatherRowsDot` is the fold of the segment `s` at the column `l`: the dispatch states it on
flat positions, here on the entries of the dense operand. -/
private theorem entry_segmentGatherRowsDot [Zero R] [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (B : R^[n, w]) (s : Fin nSegments) (l : Fin w) :
    (xs.segmentGatherRowsDot map B)[s, l] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k] * B[map.get k, l] := by
  rw [segmentGatherRowsDot, Tensor.Lemmas.getElem_reindex_of_fin]
  have hs : (IndexType.toFin (s, l) : Fin (nSegments * w)) =
      ⟨s.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ := IndexType.toFin_pair s l
  rw [hs, Ragged.Internal.getElem_segmentGatherRowsDot]
  simp only [getElem_reindex_flat]

/-- The entry `(i, l)` of `scatterAddScaledRows` is the fold at the column `l`, on the entries of the dense operands. -/
private theorem entry_scatterAddScaledRows [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments, w]) (dst : R^[n, w]) (i : Fin n) (l : Fin w) :
    (xs.scatterAddScaledRows map scale dst)[i, l] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + xs.values[k] * scale[s, l] else acc') (dst[i, l]) := by
  rw [scatterAddScaledRows, Tensor.Lemmas.getElem_reindex_of_fin]
  have hs : (IndexType.toFin (i, l) : Fin (n * w)) =
      ⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ := IndexType.toFin_pair i l
  rw [hs, Ragged.Internal.getElem_scatterAddScaledRows]
  simp only [getElem_reindex_flat]

/-- **The segment sum of the gathered rows.** Entry `(s, l)` of `xs.segmentGatherRowsDot map B` is the sum, over the
positions `k` of segment `s`, of the value `xs.values[k]` times the entry `B[map.get k, l]` of the row of `B` that `map`
gathers: the scalar form at the column `l`. -/
theorem getElem_segmentGatherRowsDot [NonUnitalNonAssocSemiring R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (B : R^[n, w]) (s : Fin nSegments) (l : Fin w) :
    (xs.segmentGatherRowsDot map B)[s, l] =
      ∑ k : Fin nValues with xs.offsets.segmentOf k = s, xs.values[k] * B[map.get k, l] := by
  rw [entry_segmentGatherRowsDot]
  exact Offsets.foldSegment_add_eq_sum xs.offsets s fun k => xs.values[k] * B[map.get k, l]

/-- **The scatter-add of the scaled rows.** Entry `(i, l)` of `xs.scatterAddScaledRows map scale dst` is `dst[i, l]` plus
the sum of the values `xs.values[k]`, each scaled by the entry `scale[s, l]` of its segment `s = xs.offsets.segmentOf k`,
over the positions `k` that `map` sends to `i`: the scalar form at the column `l`. -/
theorem getElem_scatterAddScaledRows [AddCommMonoid R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments, w]) (dst : R^[n, w]) (i : Fin n) (l : Fin w) :
    (xs.scatterAddScaledRows map scale dst)[i, l] =
      dst[i, l] + ∑ k : Fin nValues with map.get k = i,
        xs.values[k] * scale[xs.offsets.segmentOf k, l] := by
  rw [entry_scatterAddScaledRows]
  -- every segment adds the sum of its terms: `h s k` is the term of the position `k` in the segment `s`
  let h : Fin nSegments → Fin nValues → R := fun s k =>
    if map.get k = i then xs.values[k] * scale[s, l] else 0
  have hseg : ∀ (s : Fin nSegments) (acc : R),
      xs.offsets.foldSegment s acc (fun acc' k =>
          if map.get k = i then acc' + xs.values[k] * scale[s, l] else acc') =
        acc + ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k := fun s acc => by
    rw [← Offsets.foldSegment_add_eq_add_sum xs.offsets s acc (h s)]
    congr 1
    funext acc' k
    simp only [h]
    split_ifs <;> simp
  simp_rw [hseg]
  rw [Fin.foldl_add_eq_add_sum nSegments (dst[i, l])
    fun s => ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k]
  congr 1
  -- regroup the sum over the segments and their positions into the sum over the positions
  rw [Finset.sum_filter]
  calc ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k
      = ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s,
          h (xs.offsets.segmentOf k) k :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.1 hk).2]
    _ = ∑ k : Fin nValues, h (xs.offsets.segmentOf k) k :=
        Finset.sum_fiberwise Finset.univ xs.offsets.segmentOf fun k => h (xs.offsets.segmentOf k) k
    _ = _ := Finset.sum_congr rfl fun k _ => rfl

/-- Entry `(s, l)` of `segmentGatherRowsDot` is the fold over the positions of segment `s`, in increasing position from
`0`, the value on the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_segmentGatherRowsDot_eq_foldSegment [Zero R] [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (B : R^[n, w]) (s : Fin nSegments) (l : Fin w) :
    (xs.segmentGatherRowsDot map B)[s, l] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k] * B[map.get k, l] :=
  entry_segmentGatherRowsDot xs map B s l

/-- Entry `(i, l)` of `scatterAddScaledRows` is the fold over the segments `s`, each of `foldSegment s`, of the additions of
`xs.values[k] * scale[s, l]` at the positions `k` with `map.get k = i`, in increasing position, from `dst[i, l]`, the value
on the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_scatterAddScaledRows_eq_foldl [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments, w]) (dst : R^[n, w]) (i : Fin n) (l : Fin w) :
    (xs.scatterAddScaledRows map scale dst)[i, l] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + xs.values[k] * scale[s, l] else acc') (dst[i, l]) :=
  entry_scatterAddScaledRows xs map scale dst i l

end Rows

end Ragged

end Ragged

/-! ## Stable bucketing -/

section Bucket

namespace Bucketed

open NumLean.Tensor.Bucketed

variable {nBuckets n : Nat}

/-- Tables whose offsets are valid and that satisfy the certificate are accepted. -/
@[simp]
theorem mk?_eq_some (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n)
    (h : Certificate keys permutation inverse offsets) :
    mk? nBuckets keys permutation inverse offsets.table =
      some { keys, permutation, inverse, offsets, valid := h } := by
  unfold mk?
  rw [Offsets.mk?_eq_some offsets.table offsets.valid offsets.getElem_last]
  simp [h]

/-- Tables that are not the tables of any certified offsets with this table are rejected. -/
theorem mk?_eq_none (keys permutation inverse : IndexArray n) (offsets : IndexArray (nBuckets + 1))
    (h : ¬ ∃ o : Offsets nBuckets n, o.table = offsets ∧ Certificate keys permutation inverse o) :
    mk? nBuckets keys permutation inverse offsets = none := by
  unfold mk?
  split
  · rename_i o ho
    have hot : o.table = offsets := by
      unfold Offsets.mk? at ho
      split_ifs at ho
      cases ho
      rfl
    have hn : ¬ Certificate keys permutation inverse o := fun hc => h ⟨o, hot, hc⟩
    simp [hn]
  · rfl

/-- The source position at the sorted position `p` is entry `p` of the permutation. -/
@[simp]
theorem sourceMap_get (bucketed : Bucketed nBuckets n) (p : Fin n) :
    (bucketed.sourceMap.get p).1 = bucketed.permutation[p] := rfl

/-- The source map is a stable sort of the keys. -/
theorem stableSortOf_sourceMap (bucketed : Bucketed nBuckets n) :
    StableSortOf (fun i => bucketed.keys[i]) bucketed.sourceMap.get :=
  bucketed.valid.stableSortOf

/-- The source map is Mathlib's `Tuple.sort` of the keys. -/
theorem sourceMap_get_eq_sort (bucketed : Bucketed nBuckets n) (p : Fin n) :
    bucketed.sourceMap.get p = Tuple.sort (fun i => bucketed.keys[i]) p :=
  StableSortOf.eq_sort (stableSortOf_sourceMap bucketed) p

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Entry `p` of the gathered values is the value at the source position of the sorted position `p`. -/
theorem getElem_gather (bucketed : Bucketed nBuckets n) (xs : X^[n]) (p : Fin n) :
    (bucketed.gather xs)[p] = xs[bucketed.sourceMap.get p] :=
  Tensor.Lemmas.getElem_gather xs bucketed.sourceMap p

end Bucketed

/-- `bucket?` rejects the keys exactly when one of them is not below `nBuckets`. -/
theorem bucket?_eq_none_iff {n : Nat} (nBuckets : Nat) (keys : IndexArray n) :
    bucket? nBuckets keys = none ↔ ¬ keys.Bounded nBuckets := by
  unfold bucket?
  split <;> simp_all

/-- The keys of the result of `bucket?` are its input. -/
theorem keys_of_bucket?_eq_some {n nBuckets : Nat} {keys : IndexArray n} {bucketed : Bucketed nBuckets n}
    (h : bucket? nBuckets keys = some bucketed) : bucketed.keys = keys := by
  unfold bucket? at h
  split at h
  · cases h; rfl
  · cases h

/-! ### The counting step on an index array -/

section CountOffsets

variable {n : Nat}

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- Entry `s` of `countOffsets` is the number of positions with a key below `s`. -/
theorem getElem_countOffsets (s : Fin (nBuckets + 1)) :
    (countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card := by
  unfold countOffsets
  exact Internal.getElem_countOffsets nBuckets keys h s

/-- The counts are valid offsets into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countOffsets : (countOffsets nBuckets keys h).OffsetsValid n := by
  unfold countOffsets
  exact Internal.offsetsValid_countOffsets nBuckets keys h

/-- Every key is below `nBuckets`, so the last count is `n`. -/
theorem getElem_countOffsets_last : (countOffsets nBuckets keys h)[nBuckets] = n := by
  unfold countOffsets
  exact Internal.getElem_countOffsets_last nBuckets keys h

variable {nBuckets keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countOffsets[s]`. -/
theorem lt_countOffsets_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nBuckets + 1))
    (k : Fin n) : k.1 < (countOffsets nBuckets keys h)[s] ↔ keys[k] < s.1 := by
  unfold countOffsets
  exact Internal.lt_countOffsets_iff h hm s k

/-- For non-decreasing keys the bucket `s` is the positions with the key `s`. -/
theorem countOffsets_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nBuckets)
    (k : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[k] = s.1 := by
  unfold countOffsets
  exact Internal.countOffsets_le_and_lt_iff h hm s k

variable {σ : Fin n → Fin n}

/-- Along a stable sort of the keys, the sorted positions below the offset `t` are those whose key is below `t`. -/
theorem lt_countOffsets_iff_of_sort (hσ : StableSortOf (fun k => keys[k]) σ) (t : Fin (nBuckets + 1))
    (p : Fin n) : p.1 < (countOffsets nBuckets keys h)[t] ↔ keys[σ p] < t.1 := by
  unfold countOffsets
  exact Internal.lt_countOffsets_iff_of_sort h hσ t p

/-- Along a stable sort of the keys, the segment `s` of the offsets is the sorted positions whose key is `s`. -/
theorem countOffsets_le_and_lt_iff_of_sort (hσ : StableSortOf (fun k => keys[k]) σ) (s : Fin nBuckets)
    (p : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ p.1 ∧ p.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[σ p] = s.1 := by
  unfold countOffsets
  exact Internal.countOffsets_le_and_lt_iff_of_sort h hσ s p

end CountOffsets

end Bucket

end NumLean.Tensor.Lemmas
