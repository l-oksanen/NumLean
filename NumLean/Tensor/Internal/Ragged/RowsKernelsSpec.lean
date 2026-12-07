/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Ragged.RowsKernels
public import NumLean.Tensor.Internal.Offsets.Walk
public import NumLean.Tensor.Internal.Flat

/-!
# What the kernels of the row-block forms compute

`get_addScaledBlock` is the component law of the block operation: component `dst + c` (`c < w`) of the result is
`out[dst + c] + a * vals[src + c]`, and every other component is unchanged. It is an instance of
`ArrayType.Internal.get_blockLoop`, as `ArrayType.Internal.get_addBlock` is, with the sum the other way round.

On the store `sp` of the table of the offsets `offs` and the store `sx` of the table of a lookup map `map` (linked by
`hlp` and `hlx`), the entry `(s, l)` of a result of `segmentGatherRowsKernel`, at the flat position `s * w + l`, is
`offs.foldSegment s 0 fun acc k => acc + values[k] * B[map.get k * w + l]` (`getElem_segmentGatherRowsKernel`), and the
entry `(i, l)` of `scatterAddScaledRowsKernel`, at `i * w + l`, is the fold over the segments `s` of `offs.foldSegment s`
of `acc + values[k] * scale[s * w + l]` at the positions `k` with `map.get k = i`, from `dst[i * w + l]`
(`getElem_scatterAddScaledRowsKernel`): the additions in increasing position (segment by segment for the scatter kernel),
the value on the left. The statements are exact for every `R` with `Add` and `Mul` (and `Zero` for the gather kernel)
and no laws.

Both kernels are the segment walk (`Tensor/Internal/Offsets/Walk.lean`), so the proofs are its row form
`obs_segmentWalk_eq_foldSegment` and its scatter form `obs_segmentWalk_eq_foldl_foldSegment`, observing the entry `(s, l)`
(`(i, l)`) for a fixed `l`, with one step lemma each from `get_addScaledBlock`: the step at a position adds its product to
the block of its segment (of its table entry), and the block of another row does not hold the entry
(`ArrayType.Internal.mem_block_iff`). The `USize` block offsets are exact by `USize.toNat_mul_block`; that a result of
the gather kernel `some y` has passed the size test is `Option.dite_none_right_eq_some`, and the scatter kernel's fit is
its hypothesis. No distinctness of the table entries is used.

The statements take the offsets and the values of a ragged tensor apart, not the `Ragged` structure: `Ragged` is defined
in `Tensor/Indirect.lean`, which imports the dispatch built on these lemmas.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nSegments nValues n : Nat}

omit [HasDefaultFlatRepr R Rs] in
/-- **The component law of `addScaledBlock`.** Component `dst + c` (`c < w`) of the result is
`out[dst + c] + a * vals[src + c]`; every other component is that of `out`. -/
theorem get_addScaledBlock (a : R) (vals : Rs) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Rs)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        ArrayType.get out i (by omega) +
          a * ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)
      else ArrayType.get out i (by omega) :=
  ArrayType.Internal.get_blockLoop (fun v o => o + a * v) vals src dst w m hsrc hv hdst hm
    (fun j s => addScaledBlock.loop a vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [addScaledBlock.loop]) out hout i hi

section Gather

variable [Zero R]

/-- **The gather kernel computes the fold.** On the store `sp` of the table of the offsets `offs` and the store `sx` of the
table of `map` (linked by `hlp` and `hlx`), the entry `(s, l)` of a result of `segmentGatherRowsKernel` with the values
`values`, at the flat position `s * w + l`, is `offs.foldSegment s 0 fun acc k => acc + values[k] * B[map.get k * w + l]`:
the additions of the fold, in increasing position from `0`, the value on the left. `hb` is any proof. -/
theorem getElem_segmentGatherRowsKernel {w : Nat} (offs : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (sp : Store ι) (hp : size sp = nSegments + 1)
    (sx : Store κ) (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = offs.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < n)
    (B : Tensor R (Fin (n * w))) {y : Tensor R (Fin (nSegments * w))}
    (hy : segmentGatherRowsKernel sp hp sx hx hb values B = some y) (o : Fin nSegments) (l : Fin w) :
    y[(⟨o.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nSegments * w))] =
      offs.foldSegment o 0 fun acc k =>
        acc + values[k] * B[(⟨(map.get k).1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2⟩ :
          Fin (n * w))] := by
  unfold segmentGatherRowsKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hw : w.toUSize.toNat = w := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  have hvals : ArrayType.size values.data = nValues := by rw [values.size_data, Nat.mul_one]
  have hbs : ArrayType.size B.data = n * w.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hw]
  have hm : nSegments * w.toUSize.toNat < USize.size := by rw [hw]; exact hfit.2.2.2.2.1
  have hnj : n * w.toUSize.toNat < USize.size := by rw [hw]; exact hfit.2.2.2.2.2
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (IndexInteger.uget sx k hk)).toNat < n :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nSegments * w }
  let load : (o : USize) → o.toNat < nSegments → { d : USize // d.toNat + w.toUSize.toNat ≤ nSegments * w } :=
    fun o ho => ⟨o * w.toUSize, by
      have := (USize.toNat_mul_block o w.toUSize nSegments ho hm).2
      rw [hw] at this ⊢; exact this⟩
  let step := segmentGatherRowsStep (nValues := nValues) values.data B.data w.toUSize n (nSegments * w) hvals
    hbs hnj hfit.2.2.2.2.1
  let obs : Fin nSegments → σ → R := fun q s =>
    ArrayType.get s.1 (q.1 * w + l.1) (by rw [s.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2)
  let s0 : σ := ⟨ArrayType.replicate (nSegments * w) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its segment
  have hstep : ∀ (o' : Fin nSegments) (k : Fin nValues) (s : σ) (q : Fin nSegments),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nSegments.toUSize.toNat_lt_size))) s) =
        if o' = q then
          obs q s + values[k] *
            B[(⟨(map.get k).1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2⟩ :
              Fin (n * w))]
        else obs q s := by
    intro o' k s q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hj : (map.get k).1.toUSize.toNat = (map.get k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get k).2 hfit.2.2.1)
    have hdst : (o'.1.toUSize * w.toUSize).toNat = o'.1 * w := by
      rw [(USize.toNat_mul_block o'.1.toUSize w.toUSize nSegments (by rw [ho']; exact o'.2) hm).1, ho', hw]
    have hsrc : ((map.get k).1.toUSize * w.toUSize).toNat = (map.get k).1 * w := by
      rw [(USize.toNat_mul_block _ w.toUSize n (by rw [hj]; exact (map.get k).2) hnj).1, hj, hw]
    have hvk : ArrayType.uget values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size)) =
        values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data values k (by rw [values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    simp only [obs, step, load, segmentGatherRowsStep]
    rw [get_addScaledBlock (hi := Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2), hvk]
    by_cases h : o' = q
    · subst h
      rw [dite_eq_left (by rw [hdst, hw]; omega), ite_eq_left rfl]
      congr 2
      have hB : (map.get k).1 * w + l.1 < ArrayType.size B.data := by
        rw [B.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2
      rw [Tensor.Lemmas.getElem_eq_get_data B _ hB]
      exact ArrayType.get_congr _ (by rw [hsrc, hdst]; dsimp only; omega) _ _
    · rw [dite_eq_right (fun hh => h (Fin.ext ((ArrayType.Internal.mem_block_iff w q.1 o'.1 l.1 l.2).1
        (by rw [hdst, hw] at hh; exact hh)))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldSegment offs map sp hp sx hx hlp hlx hb' load step
    (ns := nSegments.toUSize) (nx := nValues.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc k =>
      acc + values[k] * B[(⟨(map.get k).1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2⟩ :
        Fin (n * w))])
    hstep s0 o
  have h0 : obs o s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    show o.1 * w + l.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load step nSegments.toUSize
      nValues.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load step nSegments.toUSize nValues.toUSize _ _ _ s0).2]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2)]
  exact key

end Gather

/-- **The scatter kernel adds in the order of the fold.** On the store `sp` of the table of the offsets `offs` and the store
`sx` of the table of `map` (linked by `hlp` and `hlx`), the entry `(i, l)` of `scatterAddScaledRowsKernel` with the values
`values`, at the flat position `i * w + l`, is the fold over the segments `s` of `offs.foldSegment s` of
`acc + values[k] * scale[s * w + l]` at the positions `k` with `map.get k = i`, from `dst[i * w + l]`: the additions to
the entry happen in increasing position, the value on the left. `hb` is any proof. -/
theorem getElem_scatterAddScaledRowsKernel {w : Nat} (hfit : SegmentRowsFit nSegments n w nValues)
    (offs : Offsets nSegments nValues) (values : Tensor R (Fin nValues)) (map : LookupMap nValues n)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = offs.table) (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < n)
    (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w))) (i : Fin n) (l : Fin w) :
    (scatterAddScaledRowsKernel hfit sp hp sx hx hb values scale dst)[(⟨i.1 * w + l.1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] =
      Fin.foldl nSegments (fun acc s => offs.foldSegment s acc fun acc' k =>
        if map.get k = i then
          acc' + values[k] * scale[(⟨s.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ :
            Fin (nSegments * w))]
        else acc')
        dst[(⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] := by
  unfold scatterAddScaledRowsKernel
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hw : w.toUSize.toNat = w := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  have hvals : ArrayType.size values.data = nValues := by rw [values.size_data, Nat.mul_one]
  have hbs : ArrayType.size scale.data = nSegments * w.toUSize.toNat := by rw [scale.size_data, Nat.mul_one, hw]
  have hnsw : nSegments * w.toUSize.toNat < USize.size := by rw [hw]; exact hfit.2.2.2.2.1
  have hnM : n * w.toUSize.toNat = n * w := by rw [hw]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (IndexInteger.uget sx k hk)).toNat < n :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = n * w }
  let load : (o : USize) → o.toNat < nSegments →
      { d : USize // d.toNat + w.toUSize.toNat ≤ ArrayType.size scale.data } :=
    fun o ho => ⟨o * w.toUSize, by rw [hbs]; exact (USize.toNat_mul_block o w.toUSize nSegments ho hnsw).2⟩
  let step := scatterAddScaledRowsStep (nValues := nValues) values.data scale.data w.toUSize n (n * w)
    hvals (by rw [hbs]; exact hnsw) hnM hfit.2.2.2.2.2
  let obs : Fin n → σ → R := fun q s =>
    ArrayType.get s.1 (q.1 * w + l.1) (by rw [s.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2)
  let s0 : σ := ⟨dst.data, by rw [dst.size_data, Nat.mul_one]⟩
  -- one step adds its product to the block of its table entry
  have hstep : ∀ (o' : Fin nSegments) (k : Fin nValues) (s : σ) (q : Fin n),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nSegments.toUSize.toNat_lt_size))) s) =
        if map.get k = q then
          obs q s + values[k] *
            scale[(⟨o'.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o'.2 l.2⟩ : Fin (nSegments * w))]
        else obs q s := by
    intro o' k s q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hj : (map.get k).1.toUSize.toNat = (map.get k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get k).2 hfit.2.2.1)
    have hsrc : (o'.1.toUSize * w.toUSize).toNat = o'.1 * w := by
      rw [(USize.toNat_mul_block o'.1.toUSize w.toUSize nSegments (by rw [ho']; exact o'.2) hnsw).1, ho', hw]
    have hdst : ((map.get k).1.toUSize * w.toUSize).toNat = (map.get k).1 * w := by
      rw [(USize.toNat_mul_block _ w.toUSize n (by rw [hj]; exact (map.get k).2)
        (hnM ▸ hfit.2.2.2.2.2)).1, hj, hw]
    have hvk : ArrayType.uget values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size)) =
        values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data values k (by rw [values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    simp only [obs, step, load, scatterAddScaledRowsStep]
    rw [get_addScaledBlock (hi := Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2), hvk]
    by_cases h : map.get k = q
    · subst h
      rw [dite_eq_left (by rw [hdst, hw]; omega), ite_eq_left rfl]
      congr 2
      have hB : o'.1 * w + l.1 < ArrayType.size scale.data := by
        rw [scale.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right o'.2 l.2
      rw [Tensor.Lemmas.getElem_eq_get_data scale _ hB]
      exact ArrayType.get_congr _ (by rw [hsrc, hdst]; dsimp only; omega) _ _
    · rw [dite_eq_right (fun hh => h (Fin.ext ((ArrayType.Internal.mem_block_iff w q.1 (map.get k).1 l.1 l.2).1
        (by rw [hdst, hw] at hh; exact hh)))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldl_foldSegment offs map sp hp sx hx hlp hlx hb' load step
    (ns := nSegments.toUSize) (nx := nValues.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc s k =>
      acc + values[k] * scale[(⟨s.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ :
        Fin (nSegments * w))])
    hstep s0 i
  have h0 : obs i s0 = dst[(⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] :=
    (Tensor.Lemmas.getElem_eq_get_data dst
      (⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w)) (by
        rw [dst.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2)).symm
  rw [h0] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    show i.1 * w + l.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load step nSegments.toUSize
      nValues.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load step nSegments.toUSize nValues.toUSize _ _ _ s0).2]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2)]
  exact key
end Tensor.Ragged.Internal

end NumLean
