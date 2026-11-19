module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Tensor.CompressedLemmas

/-!
# The row kernel of the products: gather, multiply and segmented sum in one pass

The product that sums over the stored entries of one segment (`CsrMatrix *ᵥ x`, a row of CSR;
`x *ᵥ CscMatrix`, a column of CSC) is a gather of `x` at the stored indices, a
multiplication by the stored values, and a segmented sum over the pointers. The kernel does the three in
one pass over the pointers: for each segment `o` an accumulator starts at `0`, then
`acc + vals[k] * x[idx[k]]` runs for the stored positions `k` of the segment, and the result is written to
`out[o]`. Neither the gathered vector nor the products are materialised. The loop is bound by memory
traffic (one value, one index and one random read of `x` per stored entry), and writing the gathered
vector and the products out and reading them back would double or triple that traffic, missing the 1.5×
budget against a C CSR loop (`Benchmarks/CBaseline/sparse/spmv.budget`).

The additions are those of the fold (`CompressedLayout.foldSegment`): in stored order, from `0`, the
stored value on the left. At `Float64` the kernel gives the bits of the fold.

## Structure

* `segmentDotLoop`: the inner loop over `k < stop`, a loop of its own on `USize` whose state is the sum, in
  a register;
* `segmentProductLoop`: the loop over the segments, the pointers in an `[IndexInteger ι]` store; the end
  of each segment is clamped to `nnz` (the segment loops of `Tensor/Internal/Compressed/SegmentLoop.lean`), so
  the reads of the values and of the indices are in range whatever the pointers, and `out[o]` is written in
  place into a fresh output;
* `segmentProductKernel`: the kernel over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does
  not fit a `USize`.

This is the one product kernel that does not run the segment walk (`CompressedPattern.Internal.segmentWalk`,
`Tensor/Internal/Compressed/SegmentLoop.lean`). The walk's state is the output, so its step would read and
write `out[o]` at every stored entry (with the exclusivity test of the in-place write, and the sum carried
through memory from one entry to the next); here the sum stays in a register and `out[o]` is written once per
segment. Measured in one session (Phase 5, step s10, two gated runs in `perf/kernels/spmv.jsonl`), the walk
took 23 to 25 % more time than these loops on the 5-point Laplacian (5 entries per row: 1.38 times the C loop
against 1.29 to 1.30) and 10 to 12 % more on 10 random entries per row.

The kernel is generic over `IndexInteger`, so the `Nat` storage runs it at `ι = Nat`: a second
body over `Nat` is not needed there. What it computes is `Internal/SparseMatrixProduct/KernelsSpec.lean`, and its
dispatch on the storages of a layout is `Internal/SparseMatrixProduct/RowDispatch.lean`.

## The read of `x`

`x[idx[k]]` is read without a check: the stored indices are below the length of `x`. The kernel takes
this as the hypothesis `hb` on the store of the indices; the dispatch derives it from the `Bounded` field
of the pattern through the link of the store (`toNat_uget_lt_of_entry_lt`). No read is checked per element
and the body never panics.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

/-- The sum `acc + vals[k'] * xs[idx[k']]` over `k ≤ k' < stop`, added in order; `sx` holds the indices
`idx`. `hb`: every index of `sx` is a position of `xs`. -/
@[specialize] def segmentDotLoop (sx : Store κ) (vals xs : Rs) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (hv : stop.toNat ≤ ArrayType.size vals)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs)
    (k : USize) (acc : R) : R :=
  if hk : k < stop then
    have hk' := USize.lt_iff_toNat_lt.mp hk
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le hk' hstop
    let j := toUSize (uget sx k hks)
    segmentDotLoop sx vals xs stop hstop hv hb (k + 1)
      (acc + ArrayType.uget vals k (Nat.lt_of_lt_of_le hk' hv) * ArrayType.uget xs j (hb k hks))
  else
    acc
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: `out[o']` is the sum
`segmentDotLoop` over `cur ≤ k < min pointers[o' + 1] nx`, from `0`, for every `o ≤ o' < no`. `sp`
holds the pointers, `sx` the `nx` indices; `vals` has at least `nx` values. -/
@[specialize] def segmentProductLoop (sp : Store ι) (sx : Store κ) (vals xs : Rs) (no nx : USize)
    (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx) (hnv : nx.toNat ≤ ArrayType.size vals)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs)
    (o cur : USize) (out : Rs) (hout : ArrayType.size out = no.toNat) :
    { y : Rs // ArrayType.size y = no.toNat } :=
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
    let acc := segmentDotLoop sx vals xs stop (Nat.le_trans hstop hnx) (Nat.le_trans hstop hnv) hb
      cur 0
    segmentProductLoop sp sx vals xs no nx hno hnx hnv hb (o + 1) next
      (ArrayType.uset out o acc (by rw [hout]; exact ho')) (by rw [ArrayType.size_uset]; exact hout)
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The sizes that the loops form as `USize`s fit: the pointers, the stored entries and `x`. -/
def SegmentProductFit (nOuter nInner nnz : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nnz < USize.size ∧ nInner < USize.size

instance (nOuter nInner nnz : Nat) : Decidable (SegmentProductFit nOuter nInner nnz) := by
  unfold SegmentProductFit; infer_instance

variable [HasDefaultFlatRepr R Rs]

/-- The tensor whose entry `o` is the sum of `vals[k] * x[idx[k]]` over the stored positions of the
segment `o`, in stored order, from `0`: `segmentProductLoop` from the start `pointers[0]` into a fresh
output. `sp` holds the pointers, `sx` the indices. `hb`: every index of `sx` is below `nInner`. `none`
where a size does not fit a `USize`. -/
@[specialize] def segmentProductKernel {nOuter nInner nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nInner)) : Option (Tensor R (Fin nOuter)) :=
  if hfit : SegmentProductFit nOuter nInner nnz then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have hxs : ArrayType.size x.data = nInner := by rw [x.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := segmentProductLoop sp sx vals.data x.data nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx]) (by rw [hnx, hvals])
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2; omega), hxs]
        exact this)
      0 (toUSize (uget sp 0 h0)) (ArrayType.replicate nOuter 0)
      (by rw [ArrayType.size_replicate, hno])
    some ⟨out.1, by rw [out.2, hno, Nat.mul_one]⟩
  else
    none

end CompressedLayout.Internal

end NumLean
