/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Tensor.Basic
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The kernel of `Ragged.segmentGatherDot`: gather, multiply and segmented sum in one pass

`xs.segmentGatherDot map x` (`Tensor/Indirect.lean`) is a gather of `x` through the index table of `map`, a
multiplication by the values of the ragged tensor `xs`, and a sum over each segment of its offsets. It is the
product of a compressed matrix with a vector along its segments (a row of CSR, a column of CSC). The kernel does
the three in one pass over the offsets: for each segment `o` an accumulator starts at `0`, then
`acc + vals[k] * x[idx[k]]` runs for the positions `k` of the segment, and the result is written to `out[o]`.
Neither the gathered vector nor the products are materialised. The loop is bound by memory traffic (one value, one
index and one random read of `x` per value), and writing the gathered vector and the products out and reading them
back would double or triple that traffic, missing the 1.5× budget against a C CSR loop
(`Benchmarks/CBaseline/sparse/spmv.budget`).

The additions are those of the fold `Offsets.foldSegment`: in increasing position, from `0`, the value on the left.
At `Float64` the kernel gives the bits of the fold.

## Structure

* `segmentDotLoop`: the inner loop over `k < stop`, a loop of its own on `USize` whose state is the sum, in
  a register;
* `segmentGatherDotLoop`: the loop over the segments, the offsets in an `[IndexInteger ι]` store; the end
  of each segment is clamped to `nValues` (as in the segment walk of `Tensor/Internal/Offsets/Walk.lean`), so
  the reads of the values and of the index table are in range whatever the offsets, and `out[o]` is written in
  place into a fresh output;
* `segmentGatherDotKernel`: the kernel over `[IndexInteger ι] [IndexInteger κ]`, `none` where a size does
  not fit a `USize`.

This kernel does not run the segment walk (`Tensor.Offsets.Internal.segmentWalk`). The walk's state is the
output, so its step would read and write `out[o]` at every value (with the exclusivity test of the in-place write,
and the sum carried through memory from one value to the next); here the sum stays in a register and `out[o]` is
written once per segment. Measured in two gated runs of `scripts/bench_sparse.sh spmv`, the walk took 23 to 25 % more
time than these loops on the 5-point Laplacian (5 entries per row: 1.38 times the C loop against 1.29 to 1.30) and
10 to 12 % more on 10 random entries per row.

The kernel is generic over `IndexInteger`, so the `Nat` storage runs it at `ι = Nat`: a second body over `Nat` is
not needed there. What it computes is `DotKernelsSpec.lean`, and its dispatch on the storages of the two tables is
`DotDispatch.lean`.

## The read of `x`

`x[idx[k]]` is read without a check: the entries of the index table are below the length of `x`. The kernel takes
this as the hypothesis `hb` on the store of the table; the dispatch derives it from `map.bounded` through the link
of the store (`toNat_uget_lt_of_entry_lt`). No read is checked per element and the body never panics.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

/-- The sum `acc + vals[k'] * xs[idx[k']]` over `k ≤ k' < stop`, added in order; `sx` holds the index table
`idx`. `hb`: every entry of `sx` is a position of `xs`. -/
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
`segmentDotLoop` over `cur ≤ k < min offsets[o' + 1] nx`, from `0`, for every `o ≤ o' < no`. `sp`
holds the offsets, `sx` the `nx` entries of the index table; `vals` has at least `nx` values. -/
@[specialize] def segmentGatherDotLoop (sp : Store ι) (sx : Store κ) (vals xs : Rs) (no nx : USize)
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
    segmentGatherDotLoop sp sx vals xs no nx hno hnx hnv hb (o + 1) next
      (ArrayType.uset out o acc (by rw [hout]; exact ho')) (by rw [ArrayType.size_uset]; exact hout)
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The sizes that the loops of the kernels of the ragged tensors form as `USize`s fit: the offsets, the values and the
tensor `x` that the kernel reads (`segmentGatherDotKernel`) or writes (`scatterAddScaledKernel`). -/
def SegmentFit (nSegments n nValues : Nat) : Prop :=
  nSegments + 1 < USize.size ∧ nValues < USize.size ∧ n < USize.size

instance (nSegments n nValues : Nat) : Decidable (SegmentFit nSegments n nValues) := by
  unfold SegmentFit; infer_instance

variable [HasDefaultFlatRepr R Rs]

/-- The tensor whose entry `o` is the sum of `vals[k] * x[idx[k]]` over the positions `k` of the
segment `o`, in increasing position, from `0`: `segmentGatherDotLoop` from the start `offsets[0]` into a fresh
output. `sp` holds the offsets, `sx` the index table `idx`. `hb`: every entry of `sx` is below `n`. `none`
where a size does not fit a `USize`. -/
@[specialize] def segmentGatherDotKernel {nSegments n nValues : Nat} (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n)
    (vals : Tensor R (Fin nValues)) (x : Tensor R (Fin n)) : Option (Tensor R (Fin nSegments)) :=
  if hfit : SegmentFit nSegments n nValues then
    have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
    have hvals : ArrayType.size vals.data = nValues := by rw [vals.size_data, Nat.mul_one]
    have hxs : ArrayType.size x.data = n := by rw [x.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := segmentGatherDotLoop sp sx vals.data x.data nSegments.toUSize nValues.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx]) (by rw [hnx, hvals])
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.2.2; omega), hxs]
        exact this)
      0 (toUSize (uget sp 0 h0)) (ArrayType.replicate nSegments 0)
      (by rw [ArrayType.size_replicate, hno])
    some ⟨out.1, by rw [out.2, hno, Nat.mul_one]⟩
  else
    none

end Tensor.Ragged.Internal

end NumLean
