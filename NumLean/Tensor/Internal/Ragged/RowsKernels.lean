/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ScatterLemmas
public import NumLean.Tensor.Basic
public import NumLean.Tensor.Internal.Offsets.Walk

/-!
# The kernels of the row-block forms of the segmented reductions

`Ragged.segmentGatherRowsDot xs map B` and `Ragged.scatterAddScaledRows xs map scale dst` (`Tensor/Indirect.lean`) are the
two segmented kernels of `Ragged.segmentGatherDot` (`DotKernels.lean`) and `Ragged.scatterAddScaled`
(`ScatterKernels.lean`) with a block of `w` entries in place of a scalar: the dense operand is a flat row-major matrix,
so the entry `(j, l)` is at the flat position `j * w + l`, and the inner loop runs over the `w` entries of a row of the
operand and of the output. Every addition is `out + v * b`, with the value `v` of the ragged tensor on the left.

* The gather kernel (a CSR matrix times a dense matrix `B`): for every segment `s`, every position `k` of it and every
  `l < w`, `out[s * w + l] := out[s * w + l] + vals[k] * B[idx[k] * w + l]`, from `0`. The entry `(s, l)` receives its
  additions in increasing position from `0`: the order of `Offsets.foldSegment`.
* The scatter kernel (a CSC matrix times a dense matrix `B`, or a dense matrix times a CSR matrix): for every segment
  `s`, every position `k` of it and every `l < w`, `out[idx[k] * w + l] := out[idx[k] * w + l] + vals[k] * scale[s * w + l]`,
  from `dst`. The entry `(i, l)` receives its additions in increasing position, segment by segment, from `dst`: the order
  of the scatter observation of the walk.

At `Float64` the kernels give the bits of the folds.

## The inner loop

For a position the loop over `l` is an axpy of a row of the operand: `addScaledBlock`, with the scale `vals[k]` and the
order of the references, `out + a * b`. `ArrayType.Internal.addBlock` is the same loop with the sum the other way round
(`a * b + out`), which `SparseVector.axpy` depends on, so it is not reused: the two differ for a `+` that is not
commutative, and at `Float64` in the payload of a NaN that is added to a NaN. The axpy `tensorAxpy` is called through a
`Layout` per entry, so each entry would pay for the layout and the dispatch; the block form is a loop of its own on
`USize`.

## Structure

Both kernels are the segment walk (`Tensor.Offsets.Internal.segmentWalk`, `Tensor/Internal/Offsets/Walk.lean`), whose
`load` gives the block `s * w` of the segment `s` (of the output for the gather kernel, of `scale` for the scatter kernel)
and whose step is `addScaledBlock` at the position (`segmentGatherRowsStep`, `scatterAddScaledRowsStep`).

* `segmentGatherRowsKernel`: the walk from a fresh output of zeros, `none` where a size does not fit a `USize`
  (`SegmentRowsFit`, including `nSegments * w` and `n * w`);
* `scatterAddScaledRowsKernel`: the walk from the data of `dst`, under the hypothesis that the sizes fit. The test is the
  caller's (`RowsDispatch.lean`) and not an `Option` result: a kernel that returns `none` leaves the caller holding `dst`
  for its fallback, so the call keeps a second reference alive and the update copies (see `ScatterKernels.lean`).

What they compute is `RowsKernelsSpec.lean`, and their dispatch on the storages of the offsets and of the index table is
`RowsDispatch.lean`. The statements take the offsets and the values of a ragged tensor apart: `Ragged` is defined in
`Tensor/Indirect.lean`, which imports the dispatch.

## The reads

The entries of the index table are below `n`, so the block of the operand or of the output at `idx[k] * w` is in range.
The kernels take this as the hypothesis `hb` on the store of the table; the dispatch derives it from `map.bounded`
through the link of the store (`toNat_uget_lt_of_entry_lt`). Nothing is checked per element and the bodies never panic.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- `addScaledBlock` from the component `l` on: `out[dst + l'] := out[dst + l'] + a * vals[src + l']` for
`l ≤ l' < w`, each component read and written once, the accumulator on the left. -/
@[specialize] def addScaledBlock.loop (a : R) (vals : Rs) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (l : USize) (out : Rs)
    (hout : ArrayType.size out = m) : { y : Rs // ArrayType.size y = m } :=
  if hl : l < w then
    have hl' := USize.lt_iff_toNat_lt.mp hl
    have e1 : (src + l).toNat = src.toNat + l.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + l).toNat = dst.toNat + l.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + l).toNat < ArrayType.size out := by omega
    have hs : (src + l).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hl
    addScaledBlock.loop a vals src dst w m hsrc hv hdst hm (l + 1)
      (ArrayType.uset out (dst + l)
        (ArrayType.uget out (dst + l) hd + a * ArrayType.uget vals (src + l) hs) hd)
      (by rw [ArrayType.size_uset]; exact hout)
  else
    ⟨out, hout⟩
termination_by w.toNat - l.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hl
  have := USize.lt_iff_toNat_lt.mp hl
  omega

/-- `out` with the `w` entries at `dst` replaced by themselves plus `a` times the `w` entries of `vals`
at `src`, in place: `out + a * vals`, the order of the references. It is `ArrayType.Internal.addBlock`
with the sum the other way round (`a * vals + out`), which `SparseVector.axpy` needs as it is. -/
@[inline] def addScaledBlock (a : R) (vals : Rs) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Rs)
    (hout : ArrayType.size out = m) : { y : Rs // ArrayType.size y = m } :=
  addScaledBlock.loop a vals src dst w m hsrc hv hdst hm 0 out hout

/-- The sizes that the loops of the row-block kernels form as `USize`s fit: the offsets, the values, the number of rows of
the operand, the width of a row, and the numbers of entries of the output and of the operand. -/
def SegmentRowsFit (nSegments n w nValues : Nat) : Prop :=
  nSegments + 1 < USize.size ∧ nValues < USize.size ∧ n < USize.size ∧ w < USize.size ∧
    nSegments * w < USize.size ∧ n * w < USize.size

instance (nSegments n w nValues : Nat) : Decidable (SegmentRowsFit nSegments n w nValues) := by
  unfold SegmentRowsFit; infer_instance

/-- One update of the gather kernel at the position `k` with the table entry `j`, in the segment whose output block
starts at `dst`: `out[dst + l] := out[dst + l] + vals[k] * bs[j * w + l]` for
`l < w`, in place (`addScaledBlock`). `bs` has `nj` rows of `w` entries; `out` has `nO` entries. -/
@[inline] def segmentGatherRowsStep {nValues : Nat} (vals bs : Rs) (w : USize) (nj nO : Nat)
    (hvals : ArrayType.size vals = nValues) (hbs : ArrayType.size bs = nj * w.toNat)
    (hnj : nj * w.toNat < USize.size) (hm : nO < USize.size) (k j : USize) (hk : k.toNat < nValues)
    (hj : j.toNat < nj) (dst : { d : USize // d.toNat + w.toNat ≤ nO })
    (s : { y : Rs // ArrayType.size y = nO }) : { y : Rs // ArrayType.size y = nO } :=
  have hjb := USize.toNat_mul_block j w nj hj hnj
  addScaledBlock (ArrayType.uget vals k (hvals ▸ hk)) bs (j * w) dst.1 w nO (by rw [hbs]; exact hjb.2)
    (by rw [hbs]; exact hnj) dst.2 hm s.1 s.2

/-- One update of the scatter kernel at the position `k` with the table entry `j`, in the segment whose block of `bs`
starts at `src`: `out[j * w + l] := out[j * w + l] + vals[k] * bs[src + l]`
for `l < w`, in place (`addScaledBlock`). `out` has `ni` rows of `w` entries, `nM` in all. -/
@[inline] def scatterAddScaledRowsStep {nValues : Nat} (vals bs : Rs) (w : USize) (ni nM : Nat)
    (hvals : ArrayType.size vals = nValues) (hbs : ArrayType.size bs < USize.size) (hnM : ni * w.toNat = nM)
    (hm : nM < USize.size) (k j : USize) (hk : k.toNat < nValues) (hj : j.toNat < ni)
    (src : { d : USize // d.toNat + w.toNat ≤ ArrayType.size bs })
    (s : { y : Rs // ArrayType.size y = nM }) : { y : Rs // ArrayType.size y = nM } :=
  have hjb := USize.toNat_mul_block j w ni hj (hnM ▸ hm)
  addScaledBlock (ArrayType.uget vals k (hvals ▸ hk)) bs src.1 (j * w) w nM src.2 hbs (hnM ▸ hjb.2) hm
    s.1 s.2

variable [HasDefaultFlatRepr R Rs]

section Gather

variable [Zero R]

/-- The matrix, flat row-major with `w` columns, whose entry `(s, l)` is the sum of `vals[k] * B[idx[k], l]` over the
positions of the segment `s`, in increasing position, from `0`: the segment walk (`segmentWalkStart`) with
`load s := s * w` (the output block of the segment) and the step `segmentGatherRowsStep`, from a fresh output of zeros.
`sp` holds the offsets, `sx` the index table, `hb`: every entry of `sx` is below `n`. `none` where a size does not fit a
`USize`. -/
@[specialize] def segmentGatherRowsKernel {nSegments n w nValues : Nat} (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n)
    (vals : Tensor R (Fin nValues)) (B : Tensor R (Fin (n * w))) :
    Option (Tensor R (Fin (nSegments * w))) :=
  if hfit : SegmentRowsFit nSegments n w nValues then
    have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hw : w.toUSize.toNat = w := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
    have hvals : ArrayType.size vals.data = nValues := by rw [vals.size_data, Nat.mul_one]
    have hbs : ArrayType.size B.data = n * w.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hw]
    have hm : nSegments * w.toUSize.toNat < USize.size := by rw [hw]; exact hfit.2.2.2.2.1
    let out := segmentWalkStart sp sx hx
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
        exact this)
      (fun o ho => (⟨o * w.toUSize, by
          have := (USize.toNat_mul_block o w.toUSize nSegments ho hm).2
          rw [hw] at this ⊢; exact this⟩ : { d : USize // d.toNat + w.toUSize.toNat ≤ nSegments * w }))
      (segmentGatherRowsStep vals.data B.data w.toUSize n (nSegments * w) hvals hbs
        (by rw [hw]; exact hfit.2.2.2.2.2) hfit.2.2.2.2.1)
      nSegments.toUSize nValues.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
      ⟨ArrayType.replicate (nSegments * w) 0, ArrayType.size_replicate _ _⟩
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

end Gather

/-- `dst`, a flat row-major matrix with `w` columns, with `vals[k] * scale[s, l]` added at the entry `(idx[k], l)` for
every segment `s` in order, every position `k` of it in order and every `l < w`: the segment walk (`segmentWalkStart`)
with `load s := s * w` (the block of `scale` of the segment) and the step `scatterAddScaledRowsStep`, from the data of
`dst`. `hfit`: the sizes fit a `USize`. `sp` holds the offsets, `sx` the index table, `hb`: every entry of `sx` is below
`n`. In place when `dst` is exclusive. -/
@[specialize] def scatterAddScaledRowsKernel {nSegments n w nValues : Nat}
    (hfit : SegmentRowsFit nSegments n w nValues) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n)
    (vals : Tensor R (Fin nValues)) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w))) :
    Tensor R (Fin (n * w)) :=
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hw : w.toUSize.toNat = w := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  have hvals : ArrayType.size vals.data = nValues := by rw [vals.size_data, Nat.mul_one]
  have hbs : ArrayType.size scale.data = nSegments * w.toUSize.toNat := by rw [scale.size_data, Nat.mul_one, hw]
  have hnsw : nSegments * w.toUSize.toNat < USize.size := by rw [hw]; exact hfit.2.2.2.2.1
  let out := segmentWalkStart sp sx hx
    (fun k hk => by
      have := hb k hk
      rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
      exact this)
    (fun o ho => (⟨o * w.toUSize, by
        rw [hbs]; exact (USize.toNat_mul_block o w.toUSize nSegments ho hnsw).2⟩ :
      { d : USize // d.toNat + w.toUSize.toNat ≤ ArrayType.size scale.data }))
    (scatterAddScaledRowsStep vals.data scale.data w.toUSize n (n * w) hvals (by rw [hbs]; exact hnsw)
      (by rw [hw]) hfit.2.2.2.2.2)
    nSegments.toUSize nValues.toUSize
    (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
    (⟨dst.data, by rw [dst.size_data, Nat.mul_one]⟩ : { y : Rs // ArrayType.size y = n * w })
  ⟨out.1, by rw [out.2, Nat.mul_one]⟩

end Tensor.Ragged.Internal

end NumLean
