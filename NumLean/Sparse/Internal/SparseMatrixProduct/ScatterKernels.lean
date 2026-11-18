module

public import NumLean.Sparse.Internal.SparseMatrixProduct.Kernels

/-!
# The column kernel of the products: a scaled scatter-add, segment by segment

The product that sums over the stored entries of one inner index (`CscMatrix *ᵥ x`, a row of a CSC
matrix; `x *ᵥ CsrMatrix`, a column of a CSR matrix) is, per rule 3 of the plan (`ai/notes/sparse_first_pass_plan.md`), a scatter-add: the
output starts at `0` (`ArrayType.replicate`, the storage of `Tensor.replicate 0`), and for the segments
`o` in increasing order, `xo = x[o]` is read once, then for the stored positions `k` of the segment
`out[idx[k]] := out[idx[k]] + vals[k] * xo` is written in place. An output entry so receives its
additions in increasing stored position, from `0`, the stored value on the left: the order of
`CompressedLayout.foldInner`, so at `Float64` the kernel gives the bits of the fold. Two segments
that store the same inner index add into the same output entry one after the other, the law of
`CooTensor.Internal.scatterAddLoop`.

## Structure

As the row kernel (`Kernels.lean`):

* `scatterSegmentLoop`: the inner loop over `k < stop`, on `USize`, the output threaded through it
  (written in place when it is exclusive, which it is: it is fresh);
* `scatterProductLoop`: the loop over the segments, the pointers in an `[IndexInteger ι]` store, the end
  of each segment clamped to `nnz` (as `segmentProductLoop`), `x[o]` read once per segment;
* `scatterProductKernel`: over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does not fit a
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

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

/-- `out[idx[k']] := out[idx[k']] + vals[k'] * xo` for `k ≤ k' < stop`, in order, in place; `sx` holds
the indices `idx`. `hb`: every index of `sx` is a position of `out`, which has `m` entries. -/
@[specialize] def scatterSegmentLoop (sx : Store κ) (vals : Rs) (xo : R) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (hv : stop.toNat ≤ ArrayType.size vals) (m : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < m)
    (k : USize) (out : Rs) (hout : ArrayType.size out = m) : { y : Rs // ArrayType.size y = m } :=
  if hk : k < stop then
    have hk' := USize.lt_iff_toNat_lt.mp hk
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le hk' hstop
    let j := toUSize (uget sx k hks)
    have hj : j.toNat < ArrayType.size out := hout ▸ hb k hks
    scatterSegmentLoop sx vals xo stop hstop hv m hb (k + 1)
      (ArrayType.uset out j
        (ArrayType.uget out j hj + ArrayType.uget vals k (Nat.lt_of_lt_of_le hk' hv) * xo) hj)
      (by rw [ArrayType.size_uset]; exact hout)
  else
    ⟨out, hout⟩
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: for every `o ≤ o' < no`,
`scatterSegmentLoop` with the scale `xs[o']` over `cur ≤ k < min pointers[o' + 1] nx`. `sp` holds the
pointers, `sx` the `nx` indices; `vals` has at least `nx` values and `xs` at least `no`. -/
@[specialize] def scatterProductLoop (sp : Store ι) (sx : Store κ) (vals xs : Rs) (no nx : USize)
    (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx) (hnv : nx.toNat ≤ ArrayType.size vals)
    (hxs : no.toNat ≤ ArrayType.size xs) (m : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < m)
    (o cur : USize) (out : Rs) (hout : ArrayType.size out = m) :
    { y : Rs // ArrayType.size y = m } :=
  if ho : o < no then
    have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 : (o + 1).toNat < size sp := by rw [USize.toNat_add_one_of_lt ho]; omega
    let next := toUSize (uget sp (o + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ nx.toNat := by
      dsimp only [stop]
      split
      · exact USize.le_iff_toNat_le.mp (by assumption)
      · exact Nat.le_refl _
    let xo := ArrayType.uget xs o (Nat.lt_of_lt_of_le ho' hxs)
    let r := scatterSegmentLoop sx vals xo stop (Nat.le_trans hstop hnx) (Nat.le_trans hstop hnv) m
      hb cur out hout
    scatterProductLoop sp sx vals xs no nx hno hnx hnv hxs m hb (o + 1) next r.1 r.2
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

variable [HasDefaultFlatRepr R Rs]

/-- The tensor whose entry `n` adds `vals[k] * x[o]` over the stored positions `k` of every segment `o`
with `idx[k] = n`, in increasing stored position, from `0`: `scatterProductLoop` from the start
`pointers[0]` into a fresh output of zeros. `sp` holds the pointers, `sx` the indices. `hb`: every index
of `sx` is below `nInner`. `none` where a size does not fit a `USize`. -/
@[specialize] def scatterProductKernel {nOuter nInner nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nOuter)) : Option (Tensor R (Fin nInner)) :=
  if hfit : SegmentProductFit nOuter nInner nnz then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have hxs : ArrayType.size x.data = nOuter := by rw [x.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := scatterProductLoop sp sx vals.data x.data nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx]) (by rw [hnx, hvals])
      (by rw [hno, hxs]) nInner
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2; omega)]
        exact this)
      0 (toUSize (uget sp 0 h0)) (ArrayType.replicate nInner 0) (ArrayType.size_replicate _ _)
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

end CompressedLayout.Internal

end NumLean
