/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor

@[expose] public section

/-! Compile-time tests: the walk `Tensor.Offsets.Internal.segmentWalk` (the loop of the kernels of the segmented
operations and of the compressed formats, `Tensor/Internal/Offsets/Walk.lean`) has the unfolding equation of
`Tensor.Offsets.Internal.segmentLoop_eq_foldl` and its inner loop `segmentWalkSegment` the one of
`rangeLoop_eq_foldl`; so have the loops of the exception, the scalar row kernel (`segmentGatherDotLoop` and
`segmentDotLoop`, `Tensor/Internal/Ragged/DotKernels.lean`), which keeps loops of its own. Each `example` is the
hypothesis `hloop` of the lemma at one loop, with the step or the body of that loop written out, and is proved by
unfolding the loop once. -/

namespace NumLean.Tests.OffsetsWalk

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal Tensor.Ragged.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

/-! ### The loops over the stored positions of a segment: `rangeLoop_eq_foldl` -/

section Range

variable (sx : Store κ) (vals : Rs) (stop : USize) (hstop : stop.toNat ≤ size sx)
  (hv : stop.toNat ≤ ArrayType.size vals)

example (xs : Rs)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs) :
    ∀ (k : USize) (acc : R), segmentDotLoop sx vals xs stop hstop hv hb k acc =
      if hk : k < stop then
        segmentDotLoop sx vals xs stop hstop hv hb (k + 1)
          (acc + ArrayType.uget vals k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv) *
            ArrayType.uget xs _ (hb k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop)))
      else acc := by
  intro k acc; rw [segmentDotLoop]

example {σ X : Type} {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (x : X) :
    ∀ (k : USize) (s : σ), segmentWalkSegment sx hx hb step x stop hstop k s =
      if hk : k < stop then
        segmentWalkSegment sx hx hb step x stop hstop (k + 1)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) x s)
      else s := by
  intro k s; rw [segmentWalkSegment]

end Range

/-! ### The loops over the segments: `segmentLoop_eq_foldl` -/

section Segments

variable {nOuter : Nat} (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (vals : Rs)
  (no nx : USize) (hno : no.toNat = nOuter) (hnx : nx.toNat ≤ size sx)
  (hnv : nx.toNat ≤ ArrayType.size vals)

/-- The bound `no < size sp` that the kernels take, from the number of segments. -/
theorem no_lt_size {nOuter : Nat} (sp : Store ι) (hp : size sp = nOuter + 1) (no : USize)
    (hno : no.toNat = nOuter) : no.toNat < size sp := by
  rw [hno, hp]; exact Nat.lt_succ_self _

example (xs : Rs)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs) :
    ∀ (o cur : USize) (s : { y : Rs // ArrayType.size y = no.toNat }),
      segmentGatherDotLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hb o cur s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Rs // ArrayType.size y = no.toNat }) =>
            segmentGatherDotLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hb (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_table hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            (⟨ArrayType.uset s.1 o (segmentDotLoop sx vals xs stop (Nat.le_trans hstop hnx)
                (Nat.le_trans hstop hnv) hb cur 0) (by rw [s.2]; exact USize.lt_iff_toNat_lt.mp ho),
              by rw [ArrayType.size_uset]; exact s.2⟩ : { y : Rs // ArrayType.size y = no.toNat }))
            (min (toUSize (uget sp (o + 1) (succ_lt_size_table hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [segmentGatherDotLoop]; rfl

example {σ X : Type} {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) :
    ∀ (o cur : USize) (s : σ),
      segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o cur s =
        if ho : o < no then
          segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx (o + 1)
            (toUSize (uget sp (o + 1) (succ_lt_size_table hno hp ho)))
            ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
              segmentWalkSegment sx hx hb step (load o (by have := USize.lt_iff_toNat_lt.mp ho; omega)) stop
                (Nat.le_trans hstop hnx) cur s)
              (min (toUSize (uget sp (o + 1) (succ_lt_size_table hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [segmentWalk]; rfl

/-- The lemmas applied: the walk from `pointers[0]` is the fold over the segments of its inner loop at
`o.start s` and `o.finish s`, and the inner loop is a fold over its stored positions (what
`segmentWalk_eq_foldl` puts together). -/
example {σ X : Type} {nInner nnz : Nat} (o : Tensor.Offsets nOuter nnz)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hnxe : nx.toNat = nnz) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ)
    (h0 : (0 : USize).toNat < size sp) (s : σ) :
    segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx 0
        (toUSize (uget sp 0 h0)) s =
      Fin.foldl nOuter (fun s s' => segmentWalkSegment sx hx hb step
        (load s'.1.toUSize (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hno s'.2); omega))
        (o.finish s').toUSize (Nat.le_trans (toNat_toUSize_finish_le o hnxe s') hnx) (o.start s').toUSize s) s :=
  segmentLoop_eq_foldl o hlp hno hnxe
    (fun o cur s => segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o
      cur s)
    (fun o ho cur stop hstop s => segmentWalkSegment sx hx hb step
      (load o (by have := USize.lt_iff_toNat_lt.mp ho; omega)) stop (Nat.le_trans hstop hnx) cur s)
    (fun o cur s => by rw [segmentWalk]; rfl) h0 s

example {σ X : Type} {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (x : X) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (start : USize) (s : σ) :
    segmentWalkSegment sx hx hb step x stop hstop start s =
      Fin.foldl (stop.toNat - start.toNat) (fun s t =>
        have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (toUSize_add_lt start stop rfl t.2)) hstop
        step (start.toNat + t.1).toUSize (toUSize (uget sx (start.toNat + t.1).toUSize hks))
          (hx ▸ hks) (hb _ hks) x s) s :=
  rangeLoop_eq_foldl stop (fun k s => segmentWalkSegment sx hx hb step x stop hstop k s)
    (fun k hk s =>
      have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
      step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) x s)
    (fun k s => by rw [segmentWalkSegment]) start rfl s

end Segments

end NumLean.Tests.OffsetsWalk
