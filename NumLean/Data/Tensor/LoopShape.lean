module

public import Init.Data.Vector.Basic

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

end Tensor
end NumLean
