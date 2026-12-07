/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Ragged.DotKernels
public import NumLean.Tensor.Internal.Offsets.Walk

/-!
# The kernel of `Ragged.scatterAddScaled`: a scaled scatter-add, segment by segment

`xs.scatterAddScaled map scale dst` (`Tensor/Indirect.lean`) adds the values of a ragged tensor `xs`, each scaled by the
entry of `scale` of its segment, into `dst` at the entries of the index table of `map`. It is the product of a
compressed matrix with a vector along the other axis (`CscMatrix *ᵥ x`, a row of a CSC matrix; `x *ᵥ CsrMatrix`, a
column of a CSR matrix). The kernel runs from `dst`: for the segments `s` in increasing order, `xo = scale[s]` is read
once, then for the positions `k` of the segment `out[idx[k]] := out[idx[k]] + vals[k] * xo` is written in place (when
`dst` is exclusive). An entry of the result so receives its additions in increasing position, from `dst`, the value on
the left: the order of the fold of `Offsets.foldSegment` over the segments (`DotKernels.lean` has the same order for
the reduction). Two segments that hold the same entry of the table add into the same entry one after the other: the
sequential law of the scatter-add (`Tensor.Internal.getElem_scatterAdd`).

## Structure

The kernel is the segment walk (`Tensor/Internal/Offsets/Walk.lean`) with one step:

* `scatterAddScaledStep`: `out[j] := out[j] + vals[k] * xo` at the position `k` with the table entry `j` (written in
  place when the output is exclusive); the walk reads `scale[s]` once per segment (`load`) and clamps the end of each
  segment to `nValues`;
* `scatterAddScaledKernel`: the walk over `[IndexInteger ι] [IndexInteger κ]` from the data of `dst`, under the
  hypothesis that the sizes fit a `USize` (`SegmentFit`).

The size test is the caller's (`ScatterDispatch.lean`), not an `Option` result of the kernel: a kernel that returns
`none` leaves the caller with `dst`, which it needs for its fallback, so the call would keep a second reference to `dst`
alive and the update would copy. With the test made before the call, `dst` is passed on its last use and is updated in
place when it is exclusive.

What it computes is `ScatterKernelsSpec.lean`, and its dispatch on the storages of the two tables is
`ScatterDispatch.lean`. The statements take the offsets and the values of a ragged tensor apart: `Ragged` is defined in
`Tensor/Indirect.lean`, which imports the dispatch.

## The write at `idx[k]`

`out[idx[k]]` is read and written without a check: the entries of the index table are below the length of the output.
The kernel takes this as the hypothesis `hb` on the store of the table; the dispatch derives it from `map.bounded`
through the link of the store (`toNat_uget_lt_of_entry_lt`). No access is checked per element and the body never
panics.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

variable [HasDefaultFlatRepr R Rs]

/-- One update of the kernel at the position `k` with the table entry `j`, in the segment whose scale is `xo`:
`out[j] := out[j] + vals[k] * xo`, in place, the value on the left. -/
@[inline] def scatterAddScaledStep {n nValues : Nat} (vals : Rs) (hvals : ArrayType.size vals = nValues)
    (k j : USize) (hk : k.toNat < nValues) (hj : j.toNat < n) (xo : R)
    (s : { y : Rs // ArrayType.size y = n }) : { y : Rs // ArrayType.size y = n } :=
  have hj' : j.toNat < ArrayType.size s.1 := by rw [s.2]; exact hj
  ⟨ArrayType.uset s.1 j (ArrayType.uget s.1 j hj' + ArrayType.uget vals k (hvals ▸ hk) * xo) hj',
    by rw [ArrayType.size_uset]; exact s.2⟩

/-- The tensor `dst` with, for every segment `s` of the offsets in order and every position `k` of it in order,
`vals[k] * scale[s]` added at the entry `idx[k]` of the table: the segment walk (`segmentWalkStart`) with
`load s := scale[s]` and the step `scatterAddScaledStep`, from the data of `dst`. `hfit`: the sizes fit a `USize`. `sp`
holds the offsets, `sx` the index table. `hb`: every entry of `sx` is below `n`. In place when `dst` is exclusive. -/
@[specialize] def scatterAddScaledKernel {nSegments nValues n : Nat} (hfit : SegmentFit nSegments n nValues)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n)
    (vals : Tensor R (Fin nValues)) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) :
    Tensor R (Fin n) :=
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hvals : ArrayType.size vals.data = nValues := by rw [vals.size_data, Nat.mul_one]
  have hxs : ArrayType.size scale.data = nSegments := by rw [scale.size_data, Nat.mul_one]
  let out := segmentWalkStart sp sx hx
    (fun k hk => by
      have := hb k hk
      rw [toNat_toUSize _ (by have := hfit.2.2; omega)]
      exact this)
    (fun s hs => ArrayType.uget scale.data s (by rw [hxs]; exact hs))
    (scatterAddScaledStep vals.data hvals)
    nSegments.toUSize nValues.toUSize
    (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
    (⟨dst.data, by rw [dst.size_data, Nat.mul_one]⟩ : { y : Rs // ArrayType.size y = n })
  ⟨out.1, by rw [out.2, Nat.mul_one]⟩

end Tensor.Ragged.Internal

end NumLean
