module

public import Init.Data.Vector.Basic

/-!
# Loop shapes as vectors

`loopShape` and `loopStrides` present an index group of any rank `r` as `max r 1` axes of `USize`
extents and strides (a rank-0 group is one axis of extent `1`). The tensor kernels do not use them:
they recurse on the profile (`Tensor.walk1`/`walk2`, `Tensor.layoutCount`,
`Tensor.layoutContiguous` in `NumLean/Data/Tensor/LayoutWalk.lean`) and build no vector. What is
left are the consumers that need the axes by index: `ArrayType.layoutGatherImpl` (its per-block
offset split) and the descriptor arrays of native and OpenCL kernels.
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- Loop extents of one index group as `max r 1` axes of a vector (`ArrayType.layoutGatherImpl`, the
descriptor arrays of native kernels).

A rank-0 group has exactly one index (`for_all i in 0...h()` runs once), so it is presented as one
axis of extent `1` (with stride `0`, see `loopStrides`). -/
def loopShape {r : Nat} (shape : Vector USize r) : Vector USize (max r 1) :=
  if h : r = 0 then ⟨#[1], by simp [h]⟩ else ⟨shape.toArray, by simp; omega⟩

/-- Strides matching `loopShape`: a rank-0 group gets the single stride `0`. -/
def loopStrides {r : Nat} (strides : Vector USize r) : Vector USize (max r 1) :=
  if h : r = 0 then ⟨#[0], by simp [h]⟩ else ⟨strides.toArray, by simp; omega⟩

end Tensor
end NumLean
