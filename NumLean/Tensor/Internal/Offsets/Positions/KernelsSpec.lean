/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Offsets.Positions.Kernels
public import NumLean.Tensor.LookupLemmas
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.IndexIntegerLemmas

/-!
# What the expansion loops of `positions` push

The loops `positionsSegment`, `positionsLoop` and `positionsRun` of `Kernels.lean` push, in the order of the
positions `k`, the entries `entry (base s) values[k]`, `s` the segment of `k`. The statements are on the list of the
values of the output store (`IndexInteger.toList`):

* `toList_positionsSegment` (in `Kernels.lean`, where the loop over the segments takes the size of a segment
  from it): one segment appends the entries `entry b values[k']` of its positions `k ≤ k' < stop`. It is a
  range loop whose state carries the size of `out`, tied to the counter (`rangeLoop_eq_foldl_dep`), and the pushes
  are `toList_foldl_push`;
* `toList_positionsLoop`: from the segment `o` on, on offsets `P` that are monotone and at most `nx` (so the
  test of a segment end, `cur ≤ next ≤ nx`, holds at every segment), the loop appends one entry per
  position `P o ≤ k < P no`, `entry (f k) values[k]`, `f k` the base of the segment of `k`. This loop keeps a
  recursion of its own: it stops early where the test of a segment end fails (which keeps every read in range
  whatever the offsets), and its counter `cur` is the end read from the offsets, not the position of a range,
  so it is not a range loop and the range theorems do not apply;
* `positionsRun_fit`, `positionsRun_get`: on the store of the table of offsets `o`, entry `k` of the result is
  `entry (base (o.segmentOf k)) values[k]`;
* `positionsKernel_eq`, `positionsKernelNat_eq`: a result of the kernel with the `USize` arithmetic, and
  of the kernel with the `Nat` arithmetic, is `IndexArray.ofFn` of the formula `o.segmentOf k * so + values[k] *
  si`. The `USize` arithmetic is exact by `USize.toNat_affine_toUSize`, and the output entry by `ofNatUSize`
  being exact below the bound (`IndexInteger.toNat_ofNatUSize_uint32`,
  `IndexInteger.toNat_ofNatUSize_uint64_of_le`, `IndexInteger.toNat_ofNatUSize_nat`, in `Storage/IndexInteger.lean`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

open IndexInteger IndexArray.Internal

variable {ι κ μ β : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-! ### All segments from `o` on -/

section Loop

variable (sp : Store ι) (sx : Store κ) (no nx : USize) (hno : no.toNat < size sp)
  (hnx : nx.toNat ≤ size sx) (base : USize → β) (entry : β → κ → μ)
  (P : Nat → Nat) (hP : ∀ (i : USize) (hi : i.toNat < size sp), toNat (uget sp i hi) = P i.toNat)
  (hmono : ∀ i j, i ≤ j → j ≤ no.toNat → P i ≤ P j) (hnxP : ∀ i, i ≤ no.toNat → P i ≤ nx.toNat)

include hP hmono hnxP in
/-- **What the loop over the segments pushes.** From the segment `o` on, on offsets `P` that are monotone and at
most `nx` (so the test of a segment end, `cur ≤ next ≤ nx`, holds at every segment), `positionsLoop` appends to
`out` one entry per position `P o ≤ k < P no`, in order: `entry (f k) values[k]`, where `f k` is the
base of the segment of `k` (`hf`: `f k = base o'` where `P o' ≤ k < P (o' + 1)`). -/
theorem toList_positionsLoop (f : Nat → β)
    (hf : ∀ (o' k : Nat), o' < no.toNat → P o' ≤ k → k < P (o' + 1) → f k = base o'.toUSize)
    (o cur : USize) (out : Store μ) (hout : size out = cur.toNat) (hoo : o.toNat ≤ no.toNat)
    (hcur : cur.toNat = P o.toNat) :
    toList (positionsLoop sp sx no nx hno hnx base entry o cur out hout) =
      toList out ++ List.ofFn fun j : Fin (P no.toNat - P o.toNat) =>
        toNat (entry (f (P o.toNat + j)) (uget sx (P o.toNat + j).toUSize
          (toNat_toUSize_lt_size_of_lt hnx (by have := hnxP no.toNat le_rfl; have := j.2; omega)))) := by
  by_cases ho : o < no
  · have ho' := USize.lt_iff_toNat_lt.mp ho
    have ho1 := USize.toNat_add_one_of_lt ho
    have h1 : (o + 1).toNat < size sp := by omega
    -- the end of the segment `o` is the pointer `P (o + 1)`, at least `cur` and at most `nx`
    have hv : toNat (uget sp (o + 1) h1) = P (o.toNat + 1) := by rw [hP, ho1]
    have hb := hnxP (o.toNat + 1) (by omega)
    have hm := hmono o.toNat (o.toNat + 1) (by omega) (by omega)
    have hm' := hmono (o.toNat + 1) no.toNat (by omega) (by omega)
    have hnext : (toUSize (uget sp (o + 1) h1)).toNat = P (o.toNat + 1) := by
      rw [toNat_toUSize _ (by rw [hv]; exact Nat.lt_of_le_of_lt hb nx.toNat_lt_size), hv]
    have hle : toUSize (uget sp (o + 1) h1) ≤ nx := USize.le_iff_toNat_le.mpr (by rw [hnext]; exact hb)
    have hcn : cur ≤ toUSize (uget sp (o + 1) h1) := USize.le_iff_toNat_le.mpr (by omega)
    have hstop : (toUSize (uget sp (o + 1) h1)).toNat ≤ size sx := by rw [hnext]; omega
    rw [positionsLoop]
    simp only [ho, hcn, hle, and_self, ↓reduceDIte]
    rw [toList_positionsLoop f hf (o + 1) _ _ _ (by omega) (by rw [hnext, ho1]), toList_positionsSegment,
      List.append_assoc]
    congr 1
    -- the segment `o`, then the segments from `o + 1` on
    have hsplit : P no.toNat - P o.toNat = (P (o.toNat + 1) - P o.toNat) + (P no.toNat - P (o.toNat + 1)) := by
      omega
    rw [List.ofFn_congr hsplit, List.ofFn_add, ← List.ofFn_eq_map]
    congr 1
    · refine List.ext_getElem (by simp only [List.length_ofFn]; omega) fun t ht _ => ?_
      rw [List.length_ofFn, hnext, hcur] at ht
      have hfk := hf o.toNat (P o.toNat + t) ho' (by omega) (by omega)
      have hfk' : f (P o.toNat + t) = base o := by rw [hfk, Nat.toUSize_eq, USize.ofNat_toNat]
      simp only [List.getElem_ofFn, Fin.val_cast, Fin.val_castLE, hcur, hfk']
    · refine List.ext_getElem (by simp only [List.length_ofFn, ho1]) fun t ht _ => ?_
      have hpos : P (o + 1).toNat + t = P o.toNat + (P (o.toNat + 1) - P o.toNat + t) := by rw [ho1]; omega
      simp only [List.getElem_ofFn, Fin.val_cast, Fin.val_natAdd, hpos]
  · have : o.toNat = no.toNat := by
      have : ¬ o.toNat < no.toNat := fun h => ho (USize.lt_iff_toNat_lt.mpr h)
      omega
    rw [positionsLoop]
    simp only [ho, ↓reduceDIte, this, Nat.sub_self, List.ofFn_zero, List.append_nil]
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

end Loop

/-! ### On the stores of offsets -/

/-- `positionsRun` gives a result only when the sizes fit a `USize`. -/
theorem positionsRun_fit {nSegments nValues : Nat} (sp : Store ι) (hp : size sp = nSegments + 1)
    (sx : Store κ) (hx : size sx = nValues) (base : USize → β) (entry : β → κ → μ)
    {r : IndexArray.Storage nValues} (hr : positionsRun sp hp sx hx base entry = some r) :
    PositionsFit nSegments nValues := by
  unfold positionsRun at hr
  split at hr
  · assumption
  · exact absurd hr (by simp)

variable {nSegments nValues : Nat}

open NumLean.Tensor.Lemmas

/-- Entry `k` of the result of `positionsRun` on the store `sp` of the table of the offsets `o` (linked by `hlp`)
and a store `sx` of `nValues` values is `entry (base (o.segmentOf k)) sx[k]`. Only the offsets need the link: the
entry reads `sx` itself, and `entry_eq_toNat_uget` turns `sx[k]` into `values[k]` where `sx` is the store of the
values. -/
theorem positionsRun_get (o : Offsets nSegments nValues) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table)
    (base : USize → β) (entry : β → κ → μ) {r : IndexArray.Storage nValues}
    (hr : positionsRun sp hp sx hx base entry = some r) (k : Fin nValues) :
    r.get k = toNat (entry (base (o.segmentOf k).1.toUSize) (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx nValues k.1 (Nat.le_of_eq hx.symm)
        (positionsRun_fit sp hp sx hx base entry hr).2 k.2))) := by
  have hfit := positionsRun_fit sp hp sx hx base entry hr
  have hno' : (nSegments.toUSize).toNat = nSegments :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_trans (Nat.lt_succ_self _) hfit.1)
  have hnx' : (nValues.toUSize).toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2
  -- the offsets as a function of `Nat`, constant from `nSegments` on
  let P : Nat → Nat := fun i => o.table[min i nSegments]'(Nat.lt_succ_of_le (Nat.min_le_right _ _))
  have hPi : ∀ i (hi : i ≤ nSegments), P i = o.table[i] := fun i hi => by
    simp only [P, Nat.min_eq_left hi]
  unfold positionsRun at hr
  simp only [hfit, ↓reduceDIte] at hr
  split at hr
  · rename_i h
    obtain rfl := Option.some.inj hr
    rw [get_wrap_eq_toNat_uget _ h hfit.2 k]
    have hk := USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2)
    -- the base of the segment of a position
    let f : Nat → β := fun k => if hk : k < nValues then base (o.segmentOf ⟨k, hk⟩).1.toUSize else base 0
    have hf : ∀ (s k : Nat), s < nSegments.toUSize.toNat → P s ≤ k → k < P (s + 1) →
        f k = base s.toUSize := by
      intro s k hs h1 h2
      rw [hno'] at hs
      rw [hPi _ (by omega)] at h1
      rw [hPi _ (by omega)] at h2
      have hk : k < nValues := Nat.lt_of_lt_of_le h2 (o.valid.getElem_le _)
      simp only [f, hk, ↓reduceDIte]
      rw [(Offsets.segmentOf_eq_iff o ⟨k, hk⟩ ⟨s, hs⟩).2 ⟨h1, h2⟩]
    have hP0 : P (0 : USize).toNat = 0 := by
      rw [USize.toNat_zero, hPi 0 (Nat.zero_le _)]
      exact o.valid.getElem_zero
    -- the output holds, in order, the entry of every position
    have hL := toList_positionsLoop sp sx nSegments.toUSize nValues.toUSize (by rw [hno', hp]; omega)
      (by rw [hnx', hx]) base entry P
      (fun i hi => (toNat_uget_eq_entry hlp i hi).trans (hPi _ (by omega)).symm)
      (fun i j hij _ => IndexArray.Lemmas.OffsetsValid.le_of_le o.valid
        (Fin.le_def.2 (show min i nSegments ≤ min j nSegments by omega)))
      (fun i _ => by simp only [hnx']; exact o.valid.getElem_le _) f hf 0 0
      (emptyWithCapacity nValues) (by rw [size_emptyWithCapacity, USize.toNat_zero]) (Nat.zero_le _)
      (by rw [hP0, USize.toNat_zero])
    rw [toList_emptyWithCapacity, List.nil_append] at hL
    have hfk : f k.1 = base (o.segmentOf k).1.toUSize := by simp only [f, k.2, ↓reduceDIte]
    rw [← getElem_toList, List.getElem_of_eq hL, List.getElem_ofFn]
    simp only [hP0, Nat.zero_add, hk, hfk]
  · exact absurd hr (by simp)

/-! ### The arithmetic of the kernels -/

/-- On the stores of the table of the offsets `o` and of the values `values`, a result of `positionsKernel` is the
formula `o.segmentOf k * so + values[k] * si`, if every value is below `bound ≤ USize.size` and `ofNatUSize` is
exact at `μ` below `bound` (`hμ`: `toNat_ofNatUSize_uint32 hb`, `toNat_ofNatUSize_uint64_of_le hb`, and
`fun v _ => toNat_ofNatUSize_nat v _` at `Nat`). The `USize` arithmetic is exact by `USize.toNat_affine_toUSize`. -/
theorem positionsKernel_eq (μ : Type) [IndexInteger μ] (o : Offsets nSegments nValues)
    (values : IndexArray nValues) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = values)
    {so si bound : Nat} (hb : bound ≤ USize.size)
    (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    {r : IndexArray.Storage nValues}
    (hr : positionsKernel μ sp hp sx hx so.toUSize si.toUSize = some r) :
    (Quot.mk _ r : IndexArray nValues) =
      IndexArray.ofFn bound (fun k => (o.segmentOf k).1 * so + values[k] * si) h := by
  unfold positionsKernel at hr
  have hfit := positionsRun_fit sp hp sx hx _ _ hr
  refine Quot.sound fun k => ?_
  rw [IndexArray.Storage.get_ofFn, positionsRun_get o sp hp sx hx hlp _ _ hr k]
  have hi : toNat (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx nValues k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) = values[k] :=
    (entry_eq_toNat_uget hlx hfit.2 k).symm
  have hk := h k
  have he : (o.segmentOf k).1.toUSize * so.toUSize + toUSize (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx nValues k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) * si.toUSize =
      ((o.segmentOf k).1 * so + values[k] * si).toUSize := by
    rw [toUSize_eq, hi]
    apply USize.toNat_inj.mp
    rw [USize.toNat_affine_toUSize _ _ _ _ (by omega), USize.toNat_toUSize_of_lt _ (by omega)]
  simp only [he]
  rw [USize.toNat_toUSize_of_lt _ (by omega)]
  exact hμ _ hk

/-- On the stores of the table of the offsets `o` and of the values `values`, a result of `positionsKernelNat` is
the formula `o.segmentOf k * so + values[k] * si`. The segment `o.segmentOf k` is exact as a `USize`, since the
number of offsets fits one (`positionsRun_fit`); the rest of the arithmetic is on `Nat`. -/
theorem positionsKernelNat_eq (o : Offsets nSegments nValues) (values : IndexArray nValues) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = values)
    {so si bound : Nat} (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    {r : IndexArray.Storage nValues} (hr : positionsKernelNat sp hp sx hx so si = some r) :
    (Quot.mk _ r : IndexArray nValues) =
      IndexArray.ofFn bound (fun k => (o.segmentOf k).1 * so + values[k] * si) h := by
  unfold positionsKernelNat at hr
  have hfit := positionsRun_fit sp hp sx hx _ _ hr
  refine Quot.sound fun k => ?_
  rw [IndexArray.Storage.get_ofFn, positionsRun_get o sp hp sx hx hlp _ _ hr k]
  have hi : toNat (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx nValues k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) = values[k] :=
    (entry_eq_toNat_uget hlx hfit.2 k).symm
  have ho : (o.segmentOf k).1.toUSize.toNat = (o.segmentOf k).1 :=
    USize.toNat_toUSize_of_lt _ (by have := (o.segmentOf k).2; have := hfit.1; omega)
  show (o.segmentOf k).1.toUSize.toNat * so + toNat (uget sx k.1.toUSize _) * si = _
  rw [ho, hi]

end Tensor.Offsets.Internal

end NumLean
