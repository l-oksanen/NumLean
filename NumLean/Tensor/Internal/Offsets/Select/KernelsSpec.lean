module

public import NumLean.Tensor.Internal.Offsets.Select.Kernels
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Tensor.Internal.CountOffsetsSpec

/-!
# What the loops of the segmented selection compute: the store-level facts

The facts about `Tensor/Internal/Offsets/Select/Kernels.lean` that mention no layout and no pattern:

* `selectSegmentFillStep`: one step of `selectSegmentFill` at a position `k < stop`, as a function of the buffer of the
  sources, for the fold description of the loop;
* `size_selectPointers`: the pointer pass appends one entry per counter to the first pointer.

What the loops compute for the segments of a compressed layout, and its selection, is
`Sparse/Internal/Submatrix/KernelsSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

open IndexInteger IndexArray.Internal Tensor.Internal

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-- One step of `selectSegmentFill` at the position `k < stop`. -/
def selectSegmentFillStep (sx : Store κ) (ranks : Buffer UInt64) (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (k : USize) (hk : k < stop) (s : Buffer UInt64) : Buffer UInt64 :=
  have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
  have hjn := hj k hks
  have h0 : (toUSize (uget sx k hks)).toNat < ranks.size :=
    Nat.lt_trans (USize.lt_iff_toNat_lt.mp hjn) hni
  have h1 : (toUSize (uget sx k hks) + 1).toNat < ranks.size := by
    have := USize.lt_iff_toNat_lt.mp hjn
    rw [USize.toNat_add_one_of_lt hjn]; omega
  if ranks.uget (toUSize (uget sx k hks)) h0 < ranks.uget (toUSize (uget sx k hks) + 1) h1 then
    s.push k.toUInt64
  else s

/-- The pointer pass appends one entry per counter to the first pointer. -/
theorem size_selectPointers (counts : Buffer UInt64) (m : USize) (hm : m.toNat ≤ counts.size) (cap : Nat) :
    size (selectPointers μ counts m hm cap) = m.toNat + 1 := by
  have := congrArg List.length (toList_prefixLoop (μ := μ) counts m hm 0
    (push (emptyWithCapacity (ι := μ) cap) (ofNatUSize 0 0)) (by rw [size_push, size_emptyWithCapacity]; rfl))
  simp only [length_toList, List.length_append, List.length_map, List.length_range, size_push,
    size_emptyWithCapacity] at this
  rw [selectPointers, this]
  omega

end Tensor.Offsets.Internal

end NumLean
