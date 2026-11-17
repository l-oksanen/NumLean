module

public import NumLean.Sparse.Internal.Compressed.Fold
public import NumLean.Sparse.Internal.Compressed.SearchSegment
public import NumLean.Sparse.Internal.IndexArray.USize

/-!
# The mirrored-entry fold: each stored value with the entry across the diagonal

The symmetry checks of a square compressed layout compare every stored value `A[(o, j)]` with the
mirrored entry `A[(j, o)]`. The kernel `mirrorFoldKernel` folds a function `f acc v w` over the stored
entries, segment by segment and in stored order, with `v` the stored value at `(o, j)` and `w` the entry
at `(j, o)`: one search for `o` in the segment `j` (`CompressedPattern.Internal.searchSegment`), whose
answer `r` is the stored position of the mirrored entry, or the sentinel `nnz` for an entry that is not
stored, which is `0`. No early exit: every stored entry is visited, which a symmetric matrix needs anyway.

The loops are those of the row kernel of the products (`segmentProductLoop`, `segmentDotLoop`): an outer
`USize` loop over the segments with the end of each segment clamped to `nnz` (`mirrorFoldLoop`), and an
inner `USize` loop over the stored positions of the segment (`mirrorSegmentLoop`). The kernel is generic
over the storages of the pointers and of the indices and returns `none` where `n + 1` or `nnz` does not
fit a `USize`. Its specification is `Internal/SparseMatrixSymmetry/KernelsSpec.lean`: the result is
`CompressedLayout.foldStored` of `f acc v (L.get j o)`, exact for every `f`.

## The reads

The values are read at `k < stop ≤ nnz` and at `r < nnz`; the pointers at `j` and `j + 1`, where `j`
is a stored index, which is below `n` by the hypothesis `hb` (the dispatch derives it from the `Bounded`
field of the pattern, as for `segmentProductKernel`). No read is checked per element and nothing panics.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The fold of `f acc vals[k'] w` over `k ≤ k' < stop` in the segment `o`, `w` being the value of the
entry with the segment and the inner index swapped: `vals[r]` for the position `r` of `o` in the segment
`sx[k']`, `0` if `o` is not stored there. `sp` holds the pointers, `sx` the `nx` indices. `hb`: the
pointer after the segment of every index of `sx` can be read. -/
@[specialize] def mirrorSegmentLoop {Y : Type} (sp : Store ι) (sx : Store κ) (vals : Rs) (nx : USize)
    (hnx : nx.toNat ≤ size sx) (hnv : nx.toNat ≤ ArrayType.size vals)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat + 1 < size sp)
    (f : Y → R → R → Y) (o stop : USize) (hstop : stop.toNat ≤ nx.toNat) (k : USize) (acc : Y) : Y :=
  if hk : k < stop then
    have hk' : k.toNat < nx.toNat := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le hk' hnx
    let j := toUSize (uget sx k hks)
    let r := searchSegment sp sx nx hnx j (hb k hks) o
    let w : R :=
      if hr : r < nx then
        ArrayType.uget vals r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hnv)
      else 0
    mirrorSegmentLoop sp sx vals nx hnx hnv hb f o stop hstop (k + 1)
      (f acc (ArrayType.uget vals k (Nat.lt_of_lt_of_le hk' hnv)) w)
  else
    acc
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: `mirrorSegmentLoop` over
`cur ≤ k < min pointers[o' + 1] nx` for every `o ≤ o' < no`, the accumulator passed along. -/
@[specialize] def mirrorFoldLoop {Y : Type} (sp : Store ι) (sx : Store κ) (vals : Rs) (no nx : USize)
    (hno : no.toNat < size sp) (hnx : nx.toNat ≤ size sx) (hnv : nx.toNat ≤ ArrayType.size vals)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat + 1 < size sp)
    (f : Y → R → R → Y) (o cur : USize) (acc : Y) : Y :=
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
    mirrorFoldLoop sp sx vals no nx hno hnx hnv hb f (o + 1) next
      (mirrorSegmentLoop sp sx vals nx hnx hnv hb f o stop hstop cur acc)
  else
    acc
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

variable [HasDefaultFlatRepr R Rs]

/-- The fold of `f acc v w` over the stored entries of the square compressed layout with the pointers
in `sp`, the indices in `sx` and the values `vals`, segment by segment and in stored order: `v` is the
stored value at `(o, j)` and `w` the entry at `(j, o)` (the stored value, or `0`). Every stored entry is
visited, with no early exit. `hb`: every index of `sx` is below `n`. `none` where `n + 1` or `nnz` does
not fit a `USize`. -/
@[specialize] def mirrorFoldKernel {Y : Type} {n nnz : Nat} (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n) (vals : Tensor R (Fin nnz))
    (init : Y) (f : Y → R → R → Y) : Option Y :=
  if hfit : n + 1 < USize.size ∧ nnz < USize.size then
    have hno : n.toUSize.toNat = n := toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := toNat_toUSize_of_lt _ hfit.2
    have hvals : ArrayType.size vals.data = nnz := by rw [vals.size_data, Nat.mul_one]
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    some (mirrorFoldLoop sp sx vals.data n.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hnx, hx]) (by rw [hnx, hvals])
      (fun k hk => by
        have := hb k hk
        rw [toNat_toUSize _ (by have := hfit.1; omega), hp]
        omega)
      f 0 (toUSize (uget sp 0 h0)) init)
  else
    none

end CompressedLayout.Internal

end NumLean
