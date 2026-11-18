module

public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.SparseVector.Kernels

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
would pay for the layout and the dispatch; the block form is a loop of its own on `USize`. The gap entry in
`ai/notes/sparse_merge_gaps.md`, "The products with a dense matrix: the row-block forms of the two kernels above",
is deferred to the index-storage unification, so these kernels stay.

## Structure

As the vector kernels: `rowAxpyLoop` and `scatterAxpyLoop` (over the stored positions of a segment),
`rowMatrixLoop` and `scatterMatrixLoop` (over the segments, with the pointers in an `[IndexInteger ι]`
store, the end of each segment clamped to `nnz`), and the kernels `rowMatrixKernel` and
`scatterMatrixKernel` over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does not fit a
`USize` (`MatrixProductFit`, including `nOuter * nL` and `nInner * nL`). What they compute is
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

open IndexInteger IndexArray.Internal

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

/-- `out[dst + l] := out[dst + l] + vals[k'] * bs[idx[k'] * nL + l]` for `l < nL`, for `k ≤ k' < stop`,
in order, in place; `sx` holds the indices `idx`, which are below `nj`, the number of rows of `bs`. -/
@[specialize] def rowAxpyLoop (sx : Store κ) (vals bs : Rs) (nL dst stop : USize) (nj nOut : Nat)
    (hstop : stop.toNat ≤ size sx) (hv : stop.toNat ≤ ArrayType.size vals)
    (hbs : ArrayType.size bs = nj * nL.toNat) (hnj : nj * nL.toNat < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nj)
    (hdst : dst.toNat + nL.toNat ≤ nOut) (hm : nOut < USize.size)
    (k : USize) (out : Rs) (hout : ArrayType.size out = nOut) : { y : Rs // ArrayType.size y = nOut } :=
  if hk : k < stop then
    have hk' := USize.lt_iff_toNat_lt.mp hk
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le hk' hstop
    let j := toUSize (uget sx k hks)
    have hj := USize.toNat_mul_block j nL nj (hb k hks) hnj
    let r := addScaledBlock (ArrayType.uget vals k (Nat.lt_of_lt_of_le hk' hv)) bs (j * nL) dst nL nOut
      (by rw [hbs]; exact hj.2) (by rw [hbs]; exact hnj) hdst hm out hout
    rowAxpyLoop sx vals bs nL dst stop nj nOut hstop hv hbs hnj hb hdst hm (k + 1) r.1 r.2
  else
    ⟨out, hout⟩
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- `out[idx[k'] * nL + l] := out[idx[k'] * nL + l] + vals[k'] * bs[src + l]` for `l < nL`, for
`k ≤ k' < stop`, in order, in place; `sx` holds the indices `idx`, which are below `ni`, the number of
rows of `out`, which has `nM = ni * nL` entries. -/
@[specialize] def scatterAxpyLoop (sx : Store κ) (vals bs : Rs) (nL src stop : USize) (ni nM : Nat)
    (hstop : stop.toNat ≤ size sx) (hv : stop.toNat ≤ ArrayType.size vals)
    (hsrc : src.toNat + nL.toNat ≤ ArrayType.size bs) (hbs : ArrayType.size bs < USize.size)
    (hnM : ni * nL.toNat = nM) (hm : nM < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ni)
    (k : USize) (out : Rs) (hout : ArrayType.size out = nM) :
    { y : Rs // ArrayType.size y = nM } :=
  if hk : k < stop then
    have hk' := USize.lt_iff_toNat_lt.mp hk
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le hk' hstop
    let j := toUSize (uget sx k hks)
    have hj := USize.toNat_mul_block j nL ni (hb k hks) (hnM ▸ hm)
    let r := addScaledBlock (ArrayType.uget vals k (Nat.lt_of_lt_of_le hk' hv)) bs src (j * nL) nL nM hsrc
      hbs (hnM ▸ hj.2) hm out hout
    scatterAxpyLoop sx vals bs nL src stop ni nM hstop hv hsrc hbs hnM hm hb (k + 1) r.1 r.2
  else
    ⟨out, hout⟩
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: for every `o ≤ o' < no`,
`rowAxpyLoop` into the block `o' * nL` of `out`, which has `nO = no * nL` entries, over
`cur ≤ k < min pointers[o' + 1] nx`. `sp` holds the pointers, `sx` the `nx` indices, which are below
`nj`; `bs` has `nj` rows of `nL` entries. -/
@[specialize] def rowMatrixLoop (sp : Store ι) (sx : Store κ) (vals bs : Rs) (no nx nL : USize)
    (nj nO : Nat) (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx)
    (hnv : nx.toNat ≤ ArrayType.size vals) (hbs : ArrayType.size bs = nj * nL.toNat)
    (hnj : nj * nL.toNat < USize.size) (hnO : no.toNat * nL.toNat = nO) (hm : nO < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nj)
    (o cur : USize) (out : Rs) (hout : ArrayType.size out = nO) :
    { y : Rs // ArrayType.size y = nO } :=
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
    let r := rowAxpyLoop sx vals bs nL (o * nL) stop nj nO
      (Nat.le_trans hstop hnx) (Nat.le_trans hstop hnv) hbs hnj hb
      (hnO ▸ (USize.toNat_mul_block o nL no.toNat ho' (hnO ▸ hm)).2) hm cur out hout
    rowMatrixLoop sp sx vals bs no nx nL nj nO hno hnx hnv hbs hnj hnO hm hb (o + 1) next r.1 r.2
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: for every `o ≤ o' < no`,
`scatterAxpyLoop` with the block `o' * nL` of `bs` over `cur ≤ k < min pointers[o' + 1] nx`. `sp` holds
the pointers, `sx` the `nx` indices, which are below `ni`; `out` has `ni` rows of `nL` entries, `nM` in
all. -/
@[specialize] def scatterMatrixLoop (sp : Store ι) (sx : Store κ) (vals bs : Rs) (no nx nL : USize)
    (ni nM : Nat) (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx)
    (hnv : nx.toNat ≤ ArrayType.size vals) (hbs : ArrayType.size bs = no.toNat * nL.toNat)
    (hnoL : no.toNat * nL.toNat < USize.size) (hnM : ni * nL.toNat = nM) (hm : nM < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ni)
    (o cur : USize) (out : Rs) (hout : ArrayType.size out = nM) :
    { y : Rs // ArrayType.size y = nM } :=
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
    let r := scatterAxpyLoop sx vals bs nL (o * nL) stop ni nM
      (Nat.le_trans hstop hnx) (Nat.le_trans hstop hnv)
      (by rw [hbs]; exact (USize.toNat_mul_block o nL no.toNat ho' hnoL).2) (by rw [hbs]; exact hnoL) hnM hm
      hb cur out hout
    scatterMatrixLoop sp sx vals bs no nx nL ni nM hno hnx hnv hbs hnoL hnM hm hb (o + 1) next
      r.1 r.2
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The sizes that the loops form as `USize`s fit: the pointers, the stored entries, the width of a row
of `B`, and the numbers of entries of `B` and of the output. -/
def MatrixProductFit (nOuter nInner nL nnz : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nnz < USize.size ∧ nInner < USize.size ∧ nL < USize.size ∧
    nOuter * nL < USize.size ∧ nInner * nL < USize.size

instance (nOuter nInner nL nnz : Nat) : Decidable (MatrixProductFit nOuter nInner nL nnz) := by
  unfold MatrixProductFit; infer_instance

variable [HasDefaultFlatRepr R Rs]

/-- The matrix, flat row-major with `nL` columns, whose entry `(o, l)` is the sum of
`vals[k] * B[idx[k], l]` over the stored positions of the segment `o`, in stored order, from `0`:
`rowMatrixLoop` from the start `pointers[0]` into a fresh output of zeros. `sp` holds the pointers, `sx`
the indices, `hb`: every index of `sx` is below `nInner`. `none` where a size does not fit a `USize`. -/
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
    have hbs : ArrayType.size B.data = nInner * nL := by rw [B.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := rowMatrixLoop sp sx vals.data B.data nOuter.toUSize nnz.toUSize nL.toUSize nInner
      (nOuter * nL) (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx])
      (by rw [hnx, hvals]) (by rw [hbs, hnL]) (by rw [hnL]; exact hfit.2.2.2.2.2)
      (by rw [hno, hnL]) hfit.2.2.2.2.1
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
        exact this)
      0 (toUSize (uget sp 0 h0)) (ArrayType.replicate (nOuter * nL) 0) (ArrayType.size_replicate _ _)
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

/-- The matrix, flat row-major with `nL` columns, whose entry `(n, l)` adds `vals[k] * B[o, l]` over the
stored positions `k` of every segment `o` with `idx[k] = n`, in increasing stored position, from `0`:
`scatterMatrixLoop` from the start `pointers[0]` into a fresh output of zeros. `hb`: every index of `sx`
is below `nInner`. `none` where a size does not fit a `USize`. -/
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
    have hbs : ArrayType.size B.data = nOuter * nL := by rw [B.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := scatterMatrixLoop sp sx vals.data B.data nOuter.toUSize nnz.toUSize nL.toUSize nInner
      (nInner * nL) (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx])
      (by rw [hnx, hvals]) (by rw [hbs, hno, hnL]) (by rw [hno, hnL]; exact hfit.2.2.2.2.1)
      (by rw [hnL]) hfit.2.2.2.2.2
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2.1; omega)]
        exact this)
      0 (toUSize (uget sp 0 h0)) (ArrayType.replicate (nInner * nL) 0) (ArrayType.size_replicate _ _)
    some ⟨out.1, by rw [out.2, Nat.mul_one]⟩
  else
    none

end CompressedLayout.Internal

end NumLean
