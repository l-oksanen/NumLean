/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Offsets.SearchSegment
public import NumLean.Tensor.Internal.Offsets.Walk

/-!
# The mirrored-entry fold: each stored value with the entry across the diagonal

The symmetry checks of a square compressed layout compare every stored value `A[(o, j)]` with the
mirrored entry `A[(j, o)]`. The kernel `mirrorFoldKernel` folds a function `f acc v w` over the stored
entries, segment by segment and in stored order, with `v` the stored value at `(o, j)` and `w` the entry
at `(j, o)`: one search for `o` in the segment `j` (`Tensor.Offsets.Internal.searchSegment`), whose
answer `r` is the stored position of the mirrored entry, or the sentinel `nnz` for an entry that is not
stored, which is `0`. No early exit: every stored entry is visited, which a symmetric matrix needs anyway.

The loops are those of the segment walk (`Tensor.Offsets.Internal.segmentWalk`,
`Tensor/Internal/Offsets/Walk.lean`): an outer `USize` loop over the segments with the end of each
segment clamped to `nnz`, and an inner `USize` loop over the stored positions of the segment, whose step is
`mirrorFoldStep`. The kernel is generic over the storages of the pointers and of the indices and returns
`none` where `n + 1` or `nnz` does not fit a `USize`. Its specification is `Internal/Symmetry/KernelsSpec.lean`: the result is
`CompressedLayout.foldStored` of `f acc v (L.get j o)`, exact for every `f`.

## The reads

The values are read at `k < stop ≤ nnz` and at `r < nnz`; the pointers at `j` and `j + 1`, where `j`
is a stored index, which is below `n` by the hypothesis `hb` (the dispatch derives it from `L.pattern.indices.bounded`,
as for `segmentGatherDotKernel`). No read is checked per element and nothing panics.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

variable [HasDefaultFlatRepr R Rs]

/-- One step of the mirrored-entry fold at the stored position `k` with the inner index `j`, in the segment
`o`: `f acc vals[k] w`, `w` being the value of the entry with the segment and the inner index swapped: `vals[r]`
for the position `r` of `o` in the segment `j` (`searchSegment`), `0` if `o` is not stored there (`r` is the
sentinel `nx = nnz`). `sp` holds the pointers (`n + 1` of them, so the pointer after the segment `j < n` can be
read), `sx` the `nx` indices. -/
@[inline] def mirrorFoldStep {Y : Type} {n nnz : Nat} (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (vals : Rs) (hvals : ArrayType.size vals = nnz) (nx : USize) (hnx : nx.toNat = nnz)
    (hnxs : nx.toNat ≤ size sx) (f : Y → R → R → Y) (k j : USize) (hk : k.toNat < nnz)
    (hj : j.toNat < n) (o : USize) (acc : Y) : Y :=
  let r := searchSegment sp sx nx hnxs j (by rw [hp]; omega) o
  let w : R :=
    if hr : r < nx then
      ArrayType.uget vals r (by have := USize.lt_iff_toNat_lt.mp hr; omega)
    else 0
  f acc (ArrayType.uget vals k (by rw [hvals]; exact hk)) w

/-- The fold of `f acc v w` over the stored entries of the square compressed layout with the pointers
in `sp`, the indices in `sx` and the values `vals`, segment by segment and in stored order: `v` is the
stored value at `(o, j)` and `w` the entry at `(j, o)` (the stored value, or `0`). It is the segment walk
(`segmentWalkStart`) with `load o := o` and the step `mirrorFoldStep`, the accumulator being the state. Every
stored entry is visited, with no early exit. `hb`: every index of `sx` is below `n`. `none` where `n + 1` or
`nnz` does not fit a `USize`. -/
@[specialize] def mirrorFoldKernel {Y : Type} {n nnz : Nat} (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n) (vals : Tensor R (Fin nnz))
    (init : Y) (f : Y → R → R → Y) : Option Y :=
  if hfit : n + 1 < USize.size ∧ nnz < USize.size then
    have hno : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    some (segmentWalkStart (nOuter := n) (nInner := n) sp sx hx
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.1; omega)]
        exact this)
      (fun o _ => o)
      (mirrorFoldStep sp hp sx vals.data hvals nnz.toUSize hnx (by rw [hnx, hx]) f)
      n.toUSize nnz.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno)
      (by rw [hnx, hx]) init)
  else
    none

end CompressedLayout.Internal

end NumLean
