module

public import NumLean.Sparse.Internal.CooTensor.Kernels

/-!
# The gather of an index store through a permutation

The conversion between CSR and CSC (`CompressedLayout.Internal.compressByInnerKernel`,
`Internal/Compressed/CompressByInner.lean`) moves the outer index of every stored entry into the order of
the inner index: `out[p] = s[perm[p]]` for the stable sort permutation `perm` (a `LookupMap n n`, sorted
position ↦ source position). NumLean's `Tensor.gather` gathers a `Tensor` through a `LookupMap`, but not
an index store of a narrow or unbounded width (`NUMLEAN_GAPS.md`, "A gather through an index table of any
width"), so `gatherKernel` does it over `[IndexInteger ι]`: the output keeps the entry type of the input, the
entries pushed in order, each source position read through `CooTensor.Internal.sourceAt`, which carries
its bound from the validity of the lookup map. No read needs a fact that the logic does not see.

Its dispatch on the storage of the array is `CompressedLayout.Internal.gatherIndices` (`GatherIndices.lean`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor

variable {ι : Type} [IndexInteger ι] {n : Nat}

/-- The gather from the position `p` on: push `s[perm[p']]` for `p ≤ p' < n` (`nu` is `n` as a
`USize`). -/
@[specialize] def gatherLoop (s : Store ι) (hs : size s = n) (perm : LookupMap n n)
    (hn : n < USize.size) (nu : USize) (hnu : nu.toNat = n) (p : USize) (out : Store ι) : Store ι :=
  if hp : p < nu then
    have hp' : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hp
    let src := CooTensor.Internal.sourceAt perm hn p hp'
    gatherLoop s hs perm hn nu hnu (p + 1) (push out (uget s src.1 (hs ▸ src.2)))
  else
    out
termination_by n - p.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hp
  have := USize.lt_iff_toNat_lt.mp hp
  omega

/-- The entries `s[perm[p]]` for `p < n`, in the entry type of `s`: the gather of an index store through
the lookup map `perm`, pushed in order into a store of capacity `n` (a loop of its own: `ofUFn` at `Nat`
is `Array.ofFn` of a closure). `none` if the output does not have `n` entries, which does not happen. -/
@[specialize] def gatherKernel (s : Store ι) (hs : size s = n) (perm : LookupMap n n)
    (hn : n < USize.size) : Option (IndexArray.Storage n) :=
  let out := gatherLoop s hs perm hn n.toUSize (USize.toNat_toUSize_of_lt n hn) 0 (emptyWithCapacity n)
  if h : size out = n then some (wrap out h) else none

end CompressedLayout.Internal

end NumLean
