module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.Compressed

/-!
# The expansion kernel of the compressed layout: `positions`

The kernel of `CompressedPattern.Internal.positionsCompiled`. (The counting kernel of the pointers is `Tensor.countOffsets`,
`Tensor/Internal/CountOffsets.lean`.)

## The expansion kernel of `CompressedPattern.Internal.positionsCompiled`

`positions so si bound` of a compressed pattern is `outer k * so + indices[k] * si` at every stored
position `k`, where `outer k` is the segment of `k`. At run time the segment of `k` is not searched:
one loop over the segments `o` and, inside it, over the positions `pointers[o] ≤ k < pointers[o + 1]`
pushes `o * so + indices[k] * si` in the order of `k`. The output then has `k` entries before the push of
position `k`, so `k` is the count that `pushAt` takes, and a push has no `Nat` arithmetic.

The kernel is written over the entry types `ι` of the pointers, `κ` of the indices and `μ` of the
output, on the stores. It is safe code: the loops start at `0` (the first pointer of a pattern), the end
`next` of every segment is tested, `cur ≤ next ≤ nnz`, before the inner loop, which stops the loop where it
fails (never on the pointers of a pattern), and the size of the output is compared with `nnz` once at the end
(`none` otherwise), so every read is in range whatever the pointers and no `lcProof` is used. Unlike the
other segment loops (`SegmentLoop.lean`), which clamp the end of a segment to `nnz`, this test keeps the start
of every segment equal to the number of entries pushed. The dispatch (the choice of `μ` from `bound`
and the two nested `withStorage` on the pointers and the indices) is `Tensor/Internal/Compressed/Positions.lean`,
and that the result is the formula on the stores of a pattern is `Tensor/Internal/Compressed/PositionsSpec.lean`
(`positionsRun_get`, `positionsKernel_eq`, `positionsKernelNat_eq`).

The arithmetic is on `USize` (`positionsKernel`) when `bound ≤ USize.size`, with `so` and `si`
truncated to `USize`, and it is exact (`USize.toNat_affine_toUSize`). A stored value `o * so + indices[k] * si`
is below `bound`. Where `o ≥ 1` this gives `so < bound`, so `so` is exact; where `o = 0` the product is
`0` whatever the truncation (and the same for `si` and `indices[k]`). The two products are at most the
value, so nothing overflows. Above `USize.size` the output is `Nat` and the arithmetic is on `Nat`
(`positionsKernelNat`).

`Ragged` has no expansion of its offsets into the segment of each value; adding it is deferred to the
index-storage unification, and this kernel stays until then.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-- The positions `k ≤ k' < stop` of one segment: push `entry b indices[k']`. `out` has one entry per
position before `k` (`hout`), so `k` is its number of entries and the push is `pushAt` at `k`, with no `Nat`
arithmetic. A loop of its own and not `IndexInteger.foldRange`, because its state carries that size proof,
tied to the counter, which `pushAt` takes and the step of a fold does not see; what it pushes is
`toList_positionsSegment` (`rangeLoop_eq_foldl_dep`). -/
@[specialize] def positionsSegment {β : Type} (sx : Store κ) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (entry : β → κ → μ) (b : β) (k : USize) (out : Store μ)
    (hout : size out = k.toNat) : Store μ :=
  if hk : k < stop then
    have hk' : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    positionsSegment sx stop hstop entry b (k + 1) (pushAt out k hout.symm (entry b (uget sx k hk')))
      (by rw [size_pushAt, hout, USize.toNat_add_one_of_lt hk])
  else
    out
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- **What one segment pushes.** `positionsSegment` from `k` appends to `out` the entries `entry b indices[k']`
of the positions `k ≤ k' < stop`, in order. The loop is the fold of its pushes (`rangeLoop_eq_foldl_dep`: the
size of `out` follows the counter), and the pushes are `toList_foldl_ite_push` at `Q := True`
(`toList_foldl_push`). -/
theorem toList_positionsSegment {β : Type} (sx : Store κ) (stop : USize) (hstop : stop.toNat ≤ size sx)
    (entry : β → κ → μ) (b : β) (k : USize) (out : Store μ) (hout : size out = k.toNat) :
    toList (positionsSegment sx stop hstop entry b k out hout) =
      toList out ++ (List.finRange (stop.toNat - k.toNat)).map fun t =>
        toNat (entry b (uget sx (k.toNat + t.1).toUSize
          (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (toUSize_add_lt k stop rfl t.2)) hstop))) := by
  have e : positionsSegment sx stop hstop entry b k out hout = _ :=
    rangeLoop_eq_foldl_dep stop (fun k (out : Store μ) => size out = k.toNat) id
      (fun k out h => positionsSegment sx stop hstop entry b k out h)
      (fun k hk out => push out (entry b (uget sx k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop))))
      (fun k hk out h => by rw [size_push, h, USize.toNat_add_one_of_lt hk])
      (fun k out h => by
        rw [positionsSegment]
        by_cases hk : k < stop
        · simp only [hk, ↓reduceDIte, pushAt_eq]
        · simp only [hk, ↓reduceDIte, id])
      k rfl out hout
  rw [e]
  exact toList_foldl_push _ out

/-- The expansion from the segment `o` on, `cur` being the start of the segment `o` and the number of
entries of `out` (`hout`): push `entry (base o) indices[k]` for the positions `cur ≤ k < pointers[o + 1]` of
every segment `o < no`. `sp` holds the pointers and `sx` the `nx` indices. The end `next` of a segment is
tested, `cur ≤ next ≤ nx`, and the loop stops where the test fails, which pointers of a pattern never do:
then every read is in range, and the end of a segment is the number of entries pushed so far, the start
and the count of the next segment. -/
@[specialize] def positionsLoop {β : Type} (sp : Store ι) (sx : Store κ) (no nx : USize)
    (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx) (base : USize → β) (entry : β → κ → μ)
    (o cur : USize) (out : Store μ) (hout : size out = cur.toNat) : Store μ :=
  if ho : o < no then
    have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 : (o + 1).toNat < size sp := by rw [USize.toNat_add_one_of_lt ho]; omega
    let next := toUSize (uget sp (o + 1) h1)
    if hseg : cur ≤ next ∧ next ≤ nx then
      have hstop : next.toNat ≤ size sx := Nat.le_trans (USize.le_iff_toNat_le.mp hseg.2) hnx
      positionsLoop sp sx no nx hno hnx base entry (o + 1) next
        (positionsSegment sx next hstop entry (base o) cur out hout)
        (by
          have := USize.le_iff_toNat_le.mp hseg.1
          have hl := congrArg List.length (toList_positionsSegment sx next hstop entry (base o) cur out hout)
          simp only [length_toList, List.length_append, List.length_map, List.length_finRange] at hl
          omega)
    else
      out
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

/-- `positionsLoop` over all segments, from the start `0` (the first pointer of a pattern), into an empty
store of capacity `nnz`; `none` when a size does not fit a `USize` or the output does not have `nnz`
entries. -/
@[inline] def positionsRun {β : Type} {nOuter nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz) (base : USize → β)
    (entry : β → κ → μ) : Option (IndexArray.Storage nnz) :=
  if hfit : PositionsFit nOuter nnz then
    have hno : (nOuter.toUSize).toNat < size sp := by
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans (Nat.lt_succ_self _) hfit.1), hp]
      exact Nat.lt_succ_self _
    have hnx : (nnz.toUSize).toNat ≤ size sx := by
      rw [USize.toNat_toUSize_of_lt _ hfit.2, hx]
    let out := positionsLoop sp sx nOuter.toUSize nnz.toUSize hno hnx base entry 0 0
      (emptyWithCapacity nnz) (by rw [size_emptyWithCapacity, USize.toNat_zero])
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
