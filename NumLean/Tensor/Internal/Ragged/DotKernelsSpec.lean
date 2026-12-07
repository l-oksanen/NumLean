/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Ragged.DotKernels
public import NumLean.Tensor.Internal.Offsets.Walk
public import NumLean.Tensor.Internal.Flat

/-!
# What the kernel of `Ragged.segmentGatherDot` computes

On the store `sp` of the table of the offsets `o` and the store `sx` of the table of a lookup map `map` (linked by
`hlp` and `hlx`), entry `s` of a result of `segmentGatherDotKernel` with the values `values` is
`o.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k]` (`getElem_segmentGatherDotKernel`). The statement is
exact for every `R` with `Zero`, `Add` and `Mul` and no laws: the kernel performs the additions of the fold, in
increasing position from `0`, with the value on the left.

The statements take the offsets and the values of a ragged tensor apart, not the `Ragged` structure: `Ragged` is
defined in `Tensor/Indirect.lean`, which imports the dispatch built on these lemmas.

The proof uses the lemmas of the segment walk (`Tensor/Internal/Offsets/Walk.lean`):

* `segmentGatherDotLoop` from the start `offsets[0]` is the `Fin.foldl` over the segments of its body, at the start
  `o.start s` and the end `o.finish s` of each segment (`segmentLoop_eq_foldl`);
* the body writes `out[s]` and nothing else, so the entry `s` of the result is the value written at `s`
  (`Fin.obs_foldl_eq_foldl`, then `Fin.foldl_write_of_eq`);
* `segmentDotLoop` from `o.start s` to `o.finish s` is the `Fin.foldl` of its steps over the `segmentLength s`
  positions (`rangeLoop_eq_foldl`), which are those of `foldSegment`: the value read at `start s + t` is
  `values[o.segmentIndex s t]`, and the entry of the table read there is `map.get (o.segmentIndex s t)` through
  `toNat_uget_eq_entry hlx` (`segmentDotLoop_eq_foldSegment`).

The `USize` conversions are exact by the size test of the kernel, which a result `some y` has passed
(`Option.dite_none_right_eq_some`). The entries of `x`, of the values and of the output are read as the elements
of their storages (`Tensor.Lemmas.getElem_eq_get_data`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nSegments nValues n : Nat}

variable [Zero R] [Add R] [Mul R]

/-- The inner loop of the kernel over the segment `s` of `o`, from `o.start s` to `o.finish s` and from `0`, on the
store `sx` of the table of `map` (linked by `hlx`), is `o.foldSegment s` of `acc + values[k] * x[map.get k]`. The
proofs of the bounds are any proofs; `hnValues` and `hn` are the fit of the kernel. -/
theorem segmentDotLoop_eq_foldSegment (o : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (sx : Store κ) (hx : size sx = nValues)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) (hnValues : nValues < USize.size) (hn : n < USize.size)
    (x : Tensor R (Fin n)) (s : Fin nSegments) (hstop : (o.finish s).toUSize.toNat ≤ size sx)
    (hv : (o.finish s).toUSize.toNat ≤ ArrayType.size values.data)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx),
      (toUSize (IndexInteger.uget sx k hk)).toNat < ArrayType.size x.data) :
    segmentDotLoop sx values.data x.data (o.finish s).toUSize hstop hv hb (o.start s).toUSize 0 =
      o.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k] := by
  have hstart : (o.start s).toUSize.toNat = o.start s :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (Tensor.Lemmas.Offsets.start_le o s) hnValues)
  have hstop' : (o.finish s).toUSize.toNat = o.finish s :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (Tensor.Lemmas.Offsets.finish_le o s) hnValues)
  have hlen : (o.finish s).toUSize.toNat - (o.start s).toUSize.toNat = o.segmentLength s := by
    rw [hstart, hstop']; rfl
  rw [rangeLoop_eq_foldl (o.finish s).toUSize
    (fun k acc => segmentDotLoop sx values.data x.data (o.finish s).toUSize hstop hv hb k acc)
    _ (fun k acc => by rw [segmentDotLoop]) _ hlen 0]
  unfold Offsets.foldSegment
  congr 1
  funext acc t
  -- the position `start s + t`, as a `USize`
  have hK : ((o.start s).toUSize.toNat + t.1).toUSize.toNat = o.start s + t.1 := by
    have := Tensor.Lemmas.Offsets.start_add_segmentLength_le o s
    rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
  have hpos : (o.segmentIndex s t).1 = o.start s + t.1 := rfl
  simp only [ArrayType.uget_eq]
  congr 2
  · rw [Tensor.Lemmas.getElem_eq_get_data values _
      (by rw [values.size_data, Nat.mul_one]; exact (o.segmentIndex s t).2)]
    exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
  · rw [Tensor.Lemmas.getElem_eq_get_data x _ (by rw [x.size_data, Nat.mul_one]; exact (map.get _).2)]
    refine ArrayType.get_congr _ ?_ _ _
    have hks : ((o.start s).toUSize.toNat + t.1).toUSize.toNat < size sx := by
      rw [hK, hx]; exact (o.segmentIndex s t).2
    have he := toNat_uget_eq_entry hlx _ hks
    rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (map.bounded _) hn), he]
    show entry map.table _ = entry map.table (o.segmentIndex s t)
    exact congrArg _ (Fin.ext (hK.trans hpos.symm))

/-- **The kernel computes the fold.** On the store `sp` of the table of the offsets `o` and the store `sx` of the
table of `map` (linked by `hlp` and `hlx`), entry `s` of a result of `segmentGatherDotKernel` with the values `values`
is `o.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k]`: the additions of the fold, in increasing position
from `0`, the value on the left. `hb` is any proof (at the dispatch,
`IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx map.bounded`). -/
theorem getElem_segmentGatherDotKernel (o : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = o.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < n)
    (x : Tensor R (Fin n)) {y : Tensor R (Fin nSegments)} (hy : segmentGatherDotKernel sp hp sx hx hb values x = some y)
    (s : Fin nSegments) :
    y[s] = o.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k] := by
  unfold segmentGatherDotKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  -- the loop over the segments, its state, its body and the observation of the entry `s`
  have hnolt : nSegments.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : nValues.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : nValues.toUSize.toNat ≤ ArrayType.size values.data := by
    rw [hnx, values.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx),
      (toUSize (IndexInteger.uget sx k hk)).toNat < ArrayType.size x.data := fun k hk => by
    rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2), x.size_data, Nat.mul_one]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nSegments.toUSize.toNat }
  let loop : USize → USize → σ → σ := fun o cur st =>
    segmentGatherDotLoop sp sx values.data x.data nSegments.toUSize nValues.toUSize hnolt hnxs hnv hb' o
      cur st.1 st.2
  let body : (o : USize) → o < nSegments.toUSize → (cur stop : USize) →
      stop.toNat ≤ nValues.toUSize.toNat → σ → σ := fun o ho cur stop hstop st =>
    ⟨ArrayType.uset st.1 o (segmentDotLoop sx values.data x.data stop (Nat.le_trans hstop hnxs)
        (Nat.le_trans hstop hnv) hb' cur 0) (by rw [st.2]; exact USize.lt_iff_toNat_lt.mp ho),
      by rw [ArrayType.size_uset]; exact st.2⟩
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate nSegments 0, by rw [ArrayType.size_replicate, hno]⟩
  let obs : σ → R := fun st => ArrayType.get st.1 s.1 (by rw [st.2, hno]; exact s.2)
  -- the value written at the segment `k`
  let w : Fin nSegments → R := fun k =>
    segmentDotLoop sx values.data x.data (o.finish k).toUSize
      (Nat.le_trans (toNat_toUSize_finish_le o hnx k) hnxs)
      (Nat.le_trans (toNat_toUSize_finish_le o hnx k) hnv) hb' (o.start k).toUSize 0
  have hloop := segmentLoop_eq_foldl o hlp hno hnx loop body
    (fun o cur st => by simp only [loop, body]; rw [segmentGatherDotLoop]; rfl) h0 s0
  have hstep : ∀ (k : Fin nSegments) (st : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (o.start k).toUSize
        (o.finish k).toUSize (toNat_toUSize_finish_le o hnx k) st) =
        if id k = s then (fun k (_ : R) => w k) k (obs st) else obs st := by
    intro k st
    have hk : k.1.toUSize.toNat = k.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    simp only [obs, body, ArrayType.uset_eq, ArrayType.get_set, hk, id, Fin.val_inj]
    by_cases hks : k = s
    · simp only [hks, ↓reduceIte, w]
    · simp only [hks, ↓reduceIte]
  rw [Tensor.Lemmas.getElem_eq_get_data _ s (by
    show s.1 < ArrayType.size (loop 0 (toUSize (IndexInteger.uget sp 0 h0)) s0).1
    rw [(loop 0 (toUSize (IndexInteger.uget sp 0 h0)) s0).2, hno]; exact s.2)]
  change obs (loop 0 (toUSize (IndexInteger.uget sp 0 h0)) s0) = _
  rw [hloop, Fin.obs_foldl_eq_foldl _ obs id (fun k _ => w k) s hstep s0,
    Fin.foldl_write_of_eq id w s (obs s0) s Function.injective_id rfl]
  exact segmentDotLoop_eq_foldSegment o values map sx hx hlx hfit.2.1 hfit.2.2 x s _ _ hb'

end Tensor.Ragged.Internal

end NumLean
