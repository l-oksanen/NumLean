module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor

/-!
# The expansion kernel of the compressed layout: `positions`

The kernel of `CompressedPattern.positions`. (The counting kernel of the pointers is `Tensor.countOffsets`,
`Tensor/Internal/CountOffsets.lean`.)

## The expansion kernel of `CompressedPattern.positions`

`positions so si bound` of a compressed pattern is `outer k * so + indices[k] * si` at every stored
position `k`, where `outer k` is the segment of `k`. At run time the segment of `k` is not searched:
one loop over the segments `o` and, inside it, over the positions `pointers[o] ≤ k < pointers[o + 1]`
pushes `o * so + indices[k] * si` in the order of `k`.

The kernel is written over the entry types `ι` of the pointers, `κ` of the indices and `μ` of the
output, on the stores. It is safe code: the end of every segment is clamped to `nnz` before the inner
loop, and the size of the output is compared with `nnz` once at the end (`none` otherwise), so every read
is in range whatever the pointers and no `lcProof` is used. The dispatch (the choice of `μ` from `bound`
and the two nested `withStorage` on the pointers and the indices) is `Internal/Compressed/Positions.lean`,
and that the result is the formula on the stores of a pattern is `Internal/Compressed/PositionsSpec.lean`
(`positionsRun_get`, `positionsKernel_eq`, `positionsKernelNat_eq`).

The arithmetic is on `USize` (`positionsKernel`) when `bound ≤ USize.size`, with `so` and `si`
truncated to `USize`, and it is exact (`USize.toNat_affine_toUSize`). A stored value `o * so + indices[k] * si`
is below `bound`. Where `o ≥ 1` this gives `so < bound`, so `so` is exact; where `o = 0` the product is
`0` whatever the truncation (and the same for `si` and `indices[k]`). The two products are at most the
value, so nothing overflows. Above `USize.size` the output is `Nat` and the arithmetic is on `Nat`
(`positionsKernelNat`).

NumLean's `Ragged` has no expansion of its offsets into the segment of each value; `NUMLEAN_GAPS.md`
("The segment of each value of a `Ragged`") says what the merge adds and that this kernel then goes away.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-- The positions `k ≤ k' < stop` of one segment: push `entry b indices[k']`. A loop of its own and
not `IndexInteger.foldRange`, whose range `start...stop` is an object allocated at every call, here once
per segment. -/
@[specialize] def positionsSegment {β : Type} (sx : Store κ) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (entry : β → κ → μ) (b : β) (k : USize) (out : Store μ) :
    Store μ :=
  if hk : k < stop then
    have hk' : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    positionsSegment sx stop hstop entry b (k + 1) (push out (entry b (uget sx k hk')))
  else
    out
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The expansion from the segment `o` on, `cur` being the start of the segment `o`: push
`entry (base o) indices[k]` for the positions `cur ≤ k < min pointers[o + 1] nx` of every segment
`o < no`. `sp` holds the pointers and `sx` the `nx` indices. -/
@[specialize] def positionsLoop {β : Type} (sp : Store ι) (sx : Store κ) (no nx : USize)
    (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx) (base : USize → β) (entry : β → κ → μ)
    (o cur : USize) (out : Store μ) : Store μ :=
  if ho : o < no then
    have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 : (o + 1).toNat < size sp := by rw [USize.toNat_add_one_of_lt ho]; omega
    let next := toUSize (uget sp (o + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ size sx := by
      dsimp only [stop]
      split
      · rename_i h
        exact Nat.le_trans (USize.le_iff_toNat_le.mp h) hnx
      · exact hnx
    positionsLoop sp sx no nx hno hnx base entry (o + 1) next
      (positionsSegment sx stop hstop entry (base o) cur out)
  else
    out
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The sizes that the loops form as `USize`s fit: the pointers and the indices. -/
def PositionsFit (nOuter nnz : Nat) : Prop := nOuter + 1 < USize.size ∧ nnz < USize.size

instance (nOuter nnz : Nat) : Decidable (PositionsFit nOuter nnz) := by
  unfold PositionsFit; infer_instance

/-- `positionsLoop` over all segments, from the start `pointers[0]`, into an empty store of capacity
`nnz`; `none` when a size does not fit a `USize` or the output does not have `nnz` entries. -/
@[inline] def positionsRun {β : Type} {nOuter nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz) (base : USize → β)
    (entry : β → κ → μ) : Option (IndexArray.Storage nnz) :=
  if hfit : PositionsFit nOuter nnz then
    have hno : (nOuter.toUSize).toNat < size sp := by
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans (Nat.lt_succ_self _) hfit.1), hp]
      exact Nat.lt_succ_self _
    have hnx : (nnz.toUSize).toNat ≤ size sx := by
      rw [USize.toNat_toUSize_of_lt _ hfit.2, hx]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    let out := positionsLoop sp sx nOuter.toUSize nnz.toUSize hno hnx base entry 0
      (toUSize (uget sp 0 h0)) (emptyWithCapacity nnz)
    if h : size out = nnz then some (wrap out h) else none
  else
    none

/-- The expansion with the `USize` arithmetic: the entry `o * so + indices[k] * si`, written to `μ`
from the `USize` (`ofNatUSize`). Exact when the values are below `USize.size` (module docstring). -/
@[specialize] def positionsKernel (μ : Type) [IndexInteger μ] {nOuter nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz) (so si : USize) :
    Option (IndexArray.Storage nnz) :=
  positionsRun sp hp sx hx (fun o => o * so) fun b x =>
    let v := b + toUSize x * si
    (ofNatUSize v.toNat v : μ)

/-- The expansion with the `Nat` arithmetic, into `Nat` entries: for bounds above `USize.size`. -/
@[specialize] def positionsKernelNat {nOuter nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz) (so si : Nat) : Option (IndexArray.Storage nnz) :=
  positionsRun sp hp sx hx (fun o => o.toNat * so) fun b x => (b + toNat x * si : Nat)

end CompressedPattern.Internal

end NumLean
