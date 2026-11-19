module

public import NumLean.Sparse.Internal.SparseMatrixProduct.Kernels
public import NumLean.Tensor.Internal.Compressed.SegmentLoop

/-!
# The column kernel of the products: a scaled scatter-add, segment by segment

The product that sums over the stored entries of one inner index (`CscMatrix *ᵥ x`, a row of a CSC
matrix; `x *ᵥ CsrMatrix`, a column of a CSR matrix) is a scatter-add: the
output starts at `0` (`ArrayType.replicate`, the storage of `Tensor.replicate 0`), and for the segments
`o` in increasing order, `xo = x[o]` is read once, then for the stored positions `k` of the segment
`out[idx[k]] := out[idx[k]] + vals[k] * xo` is written in place. An output entry so receives its
additions in increasing stored position, from `0`, the stored value on the left: the order of
`CompressedLayout.foldInner`, so at `Float64` the kernel gives the bits of the fold. Two segments
that store the same inner index add into the same output entry one after the other: the sequential law of the COO scatter-add (`CooTensor.Internal.getElem_scatterAddKernel`).

## Structure

The kernel is the segment walk (`Tensor/Internal/Compressed/SegmentLoop.lean`) with one step:

* `scatterProductStep`: `out[j] := out[j] + vals[k] * xo` at the stored position `k` with the inner index `j`
  (written in place when the output is exclusive, which it is: it is fresh); the walk reads `x[o]` once per
  segment (`load`) and clamps the end of each segment to `nnz`;
* `scatterProductKernel`: the walk over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does not fit a
  `USize` (`SegmentProductFit`).

What it computes is `ScatterKernelsSpec.lean`, and its dispatch on the storages of a layout is
`ScatterDispatch.lean`.

## The write at `idx[k]`

`out[idx[k]]` is read and written without a check: the stored indices are below the length of the
output. The kernel takes this as the hypothesis `hb` on the store of the indices; the dispatch derives it
from the `Bounded` field of the pattern through the link of the store (`toNat_uget_lt_of_entry_lt`). No
access is checked per element and the body never panics.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

variable [HasDefaultFlatRepr R Rs]

/-- One update of the scatter kernel at the stored position `k` with the inner index `j`, in the segment whose
scale is `xo`: `out[j] := out[j] + vals[k] * xo`, in place, the stored value on the left. -/
@[inline] def scatterProductStep {nInner nnz : Nat} (vals : Rs) (hvals : ArrayType.size vals = nnz)
    (k j : USize) (hk : k.toNat < nnz) (hj : j.toNat < nInner) (xo : R)
    (s : { y : Rs // ArrayType.size y = nInner }) : { y : Rs // ArrayType.size y = nInner } :=
  have hj' : j.toNat < ArrayType.size s.1 := by rw [s.2]; exact hj
  ⟨ArrayType.uset s.1 j (ArrayType.uget s.1 j hj' + ArrayType.uget vals k (hvals ▸ hk) * xo) hj',
    by rw [ArrayType.size_uset]; exact s.2⟩

/-- The tensor whose entry `n` adds `vals[k] * x[o]` over the stored positions `k` of every segment `o`
with `idx[k] = n`, in increasing stored position, from `0`: the segment walk (`segmentWalkStart`) with
`load o := x[o]` and the step `scatterProductStep`, from a fresh output of zeros. `sp` holds the pointers,
`sx` the indices. `hb`: every index of `sx` is below `nInner`. `none` where a size does not fit a `USize`. -/
@[specialize] def scatterProductKernel {nOuter nInner nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nOuter)) : Option (Tensor R (Fin nInner)) :=
  if hfit : SegmentProductFit nOuter nInner nnz then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have hxs : ArrayType.size x.data = nOuter := by rw [x.size_data, Nat.mul_one]
    let out := segmentWalkStart sp sx hx
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2; omega)]
        exact this)
      (fun o ho => ArrayType.uget x.data o (by rw [hxs]; exact ho))
      (scatterProductStep vals.data hvals)
      nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
      ⟨ArrayType.replicate nInner 0, ArrayType.size_replicate _ _⟩
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

end CompressedLayout.Internal

end NumLean
