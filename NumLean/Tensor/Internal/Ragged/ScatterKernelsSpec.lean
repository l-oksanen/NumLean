/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Ragged.ScatterKernels
public import NumLean.Tensor.Internal.Offsets.Walk
public import NumLean.Tensor.Internal.Flat

/-!
# What the kernel of `Ragged.scatterAddScaled` computes

On the store `sp` of the table of the offsets `o` and the store `sx` of the table of a lookup map `map` (linked by `hlp`
and `hlx`), entry `i` of `scatterAddScaledKernel` with the values `values` is
`Fin.foldl nSegments (fun acc s => o.foldSegment s acc fun acc' k => if map.get k = i then acc' + values[k] * scale[s]
else acc') dst[i]` (`getElem_scatterAddScaledKernel`). The statement is exact for every `R` with `Add` and `Mul` and no
laws: the entry `i` receives its additions in increasing position, from `dst[i]`, with the value on the left. No
distinctness of the table entries is used: two positions with the same entry add into it one after the other, as the
fold does.

The statements take the offsets and the values of a ragged tensor apart, not the `Ragged` structure: `Ragged` is
defined in `Tensor/Indirect.lean`, which imports the dispatch built on these lemmas.

The proof is the scatter form of the walk theorem (`obs_segmentWalk_eq_foldl_foldSegment`,
`Tensor/Internal/Offsets/Walk.lean`) with one step lemma: the step of the kernel (`scatterAddScaledStep`) at the position
`k` of the segment `s` changes only the output entry `map.get k`, by adding `values[k] * scale[s]`. The entry `i` is
observed through `ArrayType.get`; that a result `some y` has passed the size test is core's
`SegmentFit`, and the scalar entries are read as the elements of their storages
(`Tensor.Lemmas.getElem_eq_get_data`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nSegments nValues n : Nat}

/-- **The scatter kernel adds in the order of the fold.** On the stores `sp` of the table of the offsets `o` and `sx`
of the table of `map` (linked by `hlp` and `hlx`), entry `i` of `scatterAddScaledKernel` with the values
`values` is the fold over the segments `s` of `o.foldSegment s` of `acc + values[k] * scale[s]` at the positions `k`
with `map.get k = i`, from `dst[i]`: the additions to the entry `i` happen in increasing position, the value on the
left. `hb` is any proof (at the dispatch, `IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx map.bounded`). -/
theorem getElem_scatterAddScaledKernel (hfit : SegmentFit nSegments n nValues)
    (o : Offsets nSegments nValues) (values : Tensor R (Fin nValues)) (map : LookupMap nValues n)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < n)
    (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (i : Fin n) :
    (scatterAddScaledKernel hfit sp hp sx hx hb values scale dst)[i] =
      Fin.foldl nSegments (fun acc s => o.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + values[k] * scale[s] else acc') dst[i] := by
  unfold scatterAddScaledKernel
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hvals : ArrayType.size values.data = nValues := by rw [values.size_data, Nat.mul_one]
  have hxs : ArrayType.size scale.data = nSegments := by rw [scale.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (IndexInteger.uget sx k hk)).toNat < n :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = n }
  let load : (s : USize) → s.toNat < nSegments → R := fun s hs =>
    ArrayType.uget scale.data s (by rw [hxs]; exact hs)
  let obs : Fin n → σ → R := fun q s => ArrayType.get s.1 q.1 (by rw [s.2]; exact q.2)
  let s0 : σ := ⟨dst.data, by rw [dst.size_data, Nat.mul_one]⟩
  -- one step changes the slot of its table entry, by adding `values[k] * scale[s]`
  have hstep : ∀ (s : Fin nSegments) (k : Fin nValues) (st : σ) (q : Fin n),
      obs q (scatterAddScaledStep values.data hvals k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2)
        (load s.1.toUSize (USize.toNat_toUSize_lt_of_lt s.2 (hno ▸ nSegments.toUSize.toNat_lt_size))) st) =
        if map.get k = q then obs q st + values[k] * scale[s] else obs q st := by
    intro s k st q
    have hj : (map.get k).1.toUSize.toNat = (map.get k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get k).2 hfit.2.2)
    have hxo : load s.1.toUSize (USize.toNat_toUSize_lt_of_lt s.2 (hno ▸ nSegments.toUSize.toNat_lt_size)) =
        scale[s] := by
      simp only [load]
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data scale s (by rw [scale.size_data, Nat.mul_one]; exact s.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)) _ _
    have hvk : ArrayType.uget values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size)) =
        values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data values k (by rw [values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    rw [hxo]
    simp only [obs, scatterAddScaledStep, ArrayType.uset_eq, ArrayType.uget_eq]
    rw [ArrayType.get_set]
    by_cases h : map.get k = q
    · have hjn : (map.get k).1.toUSize.toNat = q.1 := hj.trans (congrArg Fin.val h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), ite_eq_left_of_eq_true _ _ (eq_true h)]
      congr 1
      · exact ArrayType.get_congr _ hjn _ _
      · congr 1
        rw [← hvk, ArrayType.uget_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (Fin.ext (hj.symm.trans e)))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  have key := obs_segmentWalk_eq_foldl_foldSegment o map sp hp sx hx hlp hlx hb' load
    (scatterAddScaledStep values.data hvals) (ns := nSegments.toUSize) (nx := nValues.toUSize) hno hnx
    hfit.2.2 obs (fun acc s k => acc + values[k] * scale[s]) hstep s0 i
  have h0i : obs i s0 = dst[i] :=
    (Tensor.Lemmas.getElem_eq_get_data dst i (by rw [dst.size_data, Nat.mul_one]; exact i.2)).symm
  rw [h0i] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ i (by
    show i.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load (scatterAddScaledStep values.data hvals)
      nSegments.toUSize nValues.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load (scatterAddScaledStep values.data hvals)
      nSegments.toUSize nValues.toUSize _ _ _ s0).2]; exact i.2)]
  exact key

end Tensor.Ragged.Internal

end NumLean
