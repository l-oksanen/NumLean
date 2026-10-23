module

public import Init.Data.Vector.Basic

/-!
# Loop shapes of the `unsafe` tensor kernels

`loopShape` and `loopStrides` present an index group of any rank `r` as `max r 1` axes of `USize`
extents and strides (a rank-0 group is one axis of extent `1`); `loopCount` is the product of the
extents. `loopContiguous shape strides` tests whether the strides are those of a row-major walk of
the shape: then the layout visits consecutive flat offsets, and `copySlice` of two such layouts is
one `ArrayType.copyRange` instead of the element loop
(`NumLean/Data/ArrayType/Impl/TensorType.lean`).
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- Loop extents of one index group for the recursive `unsafe` kernels behind
`@[implemented_by]` (the generic `ArrayType` loops of `NumLean/Data/ArrayType/Impl/`).

Those kernels loop over the axes `0 … r-1` of a group, which visits nothing for `r = 0`.  A rank-0
group has exactly one index (`for_all i in 0...h()` runs once), so it is presented as one axis of
extent `1` (with stride `0`, see `loopStrides`). -/
def loopShape {r : Nat} (shape : Vector USize r) : Vector USize (max r 1) :=
  if h : r = 0 then ⟨#[1], by simp [h]⟩ else ⟨shape.toArray, by simp; omega⟩

/-- Strides matching `loopShape`: a rank-0 group gets the single stride `0`. -/
def loopStrides {r : Nat} (strides : Vector USize r) : Vector USize (max r 1) :=
  if h : r = 0 then ⟨#[0], by simp [h]⟩ else ⟨strides.toArray, by simp; omega⟩

/-- The product of the extents: the number of indices of the loop shape. -/
def loopCount {r : Nat} (shape : Vector USize r) : USize :=
  shape.toArray.foldl (· * ·) 1

/-- `loopContiguousFrom shape strides d expected`: the axes `0 … d - 1` are contiguous, given that
the axes after them have `expected` elements in all. Walking from the last axis, an axis of
extent `1` is skipped (any stride), any other axis needs its stride to be `expected`, and
multiplies `expected` by its extent. -/
def loopContiguousFrom {r : Nat} (shape strides : Vector USize r) : Nat → USize → Bool
  | 0, _ => true
  | d + 1, expected =>
    if shape[d]! == 1 then loopContiguousFrom shape strides d expected
    else strides[d]! == expected && loopContiguousFrom shape strides d (expected * shape[d]!)

/-- `true` iff, walking the axes from the last one, every axis whose extent is not `1` has a stride
equal to the product of the extents after it. Then the layout with these strides visits
`off, off + 1, …, off + numel - 1` in row-major order of the shape (for `loopShape` and
`loopStrides` of a rank-0 group, the extent is `1`, so rank 0 is contiguous). -/
def loopContiguous {r : Nat} (shape strides : Vector USize r) : Bool :=
  loopContiguousFrom shape strides r 1

end Tensor
end NumLean
