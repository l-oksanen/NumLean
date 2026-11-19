module

public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Tensor.Internal.Compressed.SegmentLoop

/-!
# The kernels of the products with a dense matrix

`A *ᵥ B` with `B : Tensor R (J × L)` stored row-major, so `B[j, l]` is at the flat position
`toFin j * nL + toFin l`, is the product of the vector kernels (`Kernels.lean`, `ScatterKernels.lean`)
with the inner loop over the `nL` entries of a row of `B` and of the output. Both start from `0`
(`ArrayType.replicate`, the storage of `Tensor.replicate 0`), and every addition is `out + v * b`, with
the stored value `v` on the left.

* The row kernel (`CsrMatrix *ᵥ B`): for every segment `o`, every stored position `k` of it and every
  `l < nL`, `out[o * nL + l] := out[o * nL + l] + vals[k] * B[idx[k] * nL + l]`. The entry `(o, l)`
  receives its additions in stored order from `0`: the order of `CompressedLayout.foldSegment`.
* The scatter kernel (`CscMatrix *ᵥ B`): for every segment `o`, every stored position `k` of it and
  every `l < nL`, `out[idx[k] * nL + l] := out[idx[k] * nL + l] + vals[k] * B[o * nL + l]`. The entry
  `(n, l)` receives its additions in increasing stored position from `0`: the order of
  `CompressedLayout.foldInner`.

At `Float64` the kernels give the bits of the fold.

## The inner loop

For a stored entry the loop over `l` is an axpy of a row of `B`: `addScaledBlock`, with the scale
`vals[k]` and the order of the references, `out + a * b`. `ArrayType.Internal.addBlock` is the same
loop with the sum the other way round (`a * b + out`), which `SparseVector.axpy` depends on, so it is not
reused: the two differ for a `+` that is not commutative, and at `Float64` in the payload of a NaN that is
added to a NaN. The axpy `tensorAxpy` is called through a `Layout` per stored entry, so each entry
would pay for the layout and the dispatch; the block form is a loop of its own on `USize`. Rewriting these kernels as the row-block
forms of the two kernels above is deferred to the index-storage unification, so they stay.

## Structure

Both kernels are the segment walk (`CompressedPattern.Internal.segmentWalk`,
`Tensor/Internal/Compressed/SegmentLoop.lean`), whose `load` gives the block `o * nL` of the segment `o` (of
the output for the row kernel, of `B` for the scatter kernel) and whose step is `addScaledBlock` at the stored
position (`rowMatrixStep`, `scatterMatrixStep`). The kernels `rowMatrixKernel` and `scatterMatrixKernel` are
over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does not fit a `USize` (`MatrixProductFit`,
including `nOuter * nL` and `nInner * nL`). What they compute is
`MatrixKernelsSpec.lean`, and their dispatch on the storages of a layout is `MatrixDispatch.lean`.

## The reads

The stored indices are below `nInner`, the `Bounded` field of the pattern, so the block of `B` or of the
output at `idx[k] * nL` is in range. The kernels take this as the hypothesis `hb` on the store of the
indices; the dispatch derives it from the `Bounded` field through the link of the store
(`toNat_uget_lt_of_entry_lt`). Nothing is checked per element and the bodies never panic.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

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

/-- The sizes that the loops form as `USize`s fit: the pointers, the stored entries, the width of a row
of `B`, and the numbers of entries of `B` and of the output. -/
def MatrixProductFit (nOuter nInner nL nnz : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nnz < USize.size ∧ nInner < USize.size ∧ nL < USize.size ∧
    nOuter * nL < USize.size ∧ nInner * nL < USize.size

instance (nOuter nInner nL nnz : Nat) : Decidable (MatrixProductFit nOuter nInner nL nnz) := by
  unfold MatrixProductFit; infer_instance

/-- One update of the row kernel with a dense matrix at the stored position `k` with the inner index `j`, in the
segment whose output block starts at `dst`: `out[dst + l] := out[dst + l] + vals[k] * bs[j * nL + l]` for
`l < nL`, in place (`addScaledBlock`). `bs` has `nj` rows of `nL` entries; `out` has `nO` entries. -/
@[inline] def rowMatrixStep {nnz : Nat} (vals bs : Rs) (nL : USize) (nj nO : Nat)
    (hvals : ArrayType.size vals = nnz) (hbs : ArrayType.size bs = nj * nL.toNat)
    (hnj : nj * nL.toNat < USize.size) (hm : nO < USize.size) (k j : USize) (hk : k.toNat < nnz)
    (hj : j.toNat < nj) (dst : { d : USize // d.toNat + nL.toNat ≤ nO })
    (s : { y : Rs // ArrayType.size y = nO }) : { y : Rs // ArrayType.size y = nO } :=
  have hjb := USize.toNat_mul_block j nL nj hj hnj
  addScaledBlock (ArrayType.uget vals k (hvals ▸ hk)) bs (j * nL) dst.1 nL nO (by rw [hbs]; exact hjb.2)
    (by rw [hbs]; exact hnj) dst.2 hm s.1 s.2

/-- One update of the scatter kernel with a dense matrix at the stored position `k` with the inner index `j`, in
the segment whose block of `bs` starts at `src`: `out[j * nL + l] := out[j * nL + l] + vals[k] * bs[src + l]`
for `l < nL`, in place (`addScaledBlock`). `out` has `ni` rows of `nL` entries, `nM` in all. -/
@[inline] def scatterMatrixStep {nnz : Nat} (vals bs : Rs) (nL : USize) (ni nM : Nat)
    (hvals : ArrayType.size vals = nnz) (hbs : ArrayType.size bs < USize.size) (hnM : ni * nL.toNat = nM)
    (hm : nM < USize.size) (k j : USize) (hk : k.toNat < nnz) (hj : j.toNat < ni)
    (src : { d : USize // d.toNat + nL.toNat ≤ ArrayType.size bs })
    (s : { y : Rs // ArrayType.size y = nM }) : { y : Rs // ArrayType.size y = nM } :=
  have hjb := USize.toNat_mul_block j nL ni hj (hnM ▸ hm)
  addScaledBlock (ArrayType.uget vals k (hvals ▸ hk)) bs src.1 (j * nL) nL nM src.2 hbs (hnM ▸ hjb.2) hm
    s.1 s.2

variable [HasDefaultFlatRepr R Rs]

/-- The matrix, flat row-major with `nL` columns, whose entry `(o, l)` is the sum of
`vals[k] * B[idx[k], l]` over the stored positions of the segment `o`, in stored order, from `0`: the segment
walk (`segmentWalkStart`) with `load o := o * nL` (the output block of the segment) and the step
`rowMatrixStep`, from a fresh output of zeros. `sp` holds the pointers, `sx` the indices, `hb`: every index of
`sx` is below `nInner`. `none` where a size does not fit a `USize`. -/
@[specialize] def rowMatrixKernel {nOuter nInner nL nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (B : Tensor R (Fin (nInner * nL))) :
    Option (Tensor R (Fin (nOuter * nL))) :=
  if hfit : MatrixProductFit nOuter nInner nL nnz then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have hbs : ArrayType.size B.data = nInner * nL.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hnL]
    have hm : nOuter * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.1
    let out := segmentWalkStart sp sx hx
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
        exact this)
      (fun o ho => (⟨o * nL.toUSize, by
          have := (USize.toNat_mul_block o nL.toUSize nOuter ho hm).2
          rw [hnL] at this ⊢; exact this⟩ : { d : USize // d.toNat + nL.toUSize.toNat ≤ nOuter * nL }))
      (rowMatrixStep vals.data B.data nL.toUSize nInner (nOuter * nL) hvals hbs
        (by rw [hnL]; exact hfit.2.2.2.2.2) hfit.2.2.2.2.1)
      nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
      ⟨ArrayType.replicate (nOuter * nL) 0, ArrayType.size_replicate _ _⟩
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

/-- The matrix, flat row-major with `nL` columns, whose entry `(n, l)` adds `vals[k] * B[o, l]` over the
stored positions `k` of every segment `o` with `idx[k] = n`, in increasing stored position, from `0`: the
segment walk (`segmentWalkStart`) with `load o := o * nL` (the block of `B` of the segment) and the step
`scatterMatrixStep`, from a fresh output of zeros. `hb`: every index of `sx` is below `nInner`. `none` where a
size does not fit a `USize`. -/
@[specialize] def scatterMatrixKernel {nOuter nInner nL nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (B : Tensor R (Fin (nOuter * nL))) :
    Option (Tensor R (Fin (nInner * nL))) :=
  if hfit : MatrixProductFit nOuter nInner nL nnz then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have hbs : ArrayType.size B.data = nOuter * nL.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hnL]
    have hnoL : nOuter * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.1
    let out := segmentWalkStart sp sx hx
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
        exact this)
      (fun o ho => (⟨o * nL.toUSize, by
          rw [hbs]; exact (USize.toNat_mul_block o nL.toUSize nOuter ho hnoL).2⟩ :
        { d : USize // d.toNat + nL.toUSize.toNat ≤ ArrayType.size B.data }))
      (scatterMatrixStep vals.data B.data nL.toUSize nInner (nInner * nL) hvals (by rw [hbs]; exact hnoL)
        (by rw [hnL]) hfit.2.2.2.2.2)
      nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (Nat.le_of_eq hno) (by rw [hnx, hx])
      ⟨ArrayType.replicate (nInner * nL) 0, ArrayType.size_replicate _ _⟩
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

end CompressedLayout.Internal

end NumLean
