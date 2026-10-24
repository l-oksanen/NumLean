module

public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import NumLean.Interfaces.Algebra.Axpy
public import NumLean.Interfaces.ArrayType
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.TensorType

@[expose] public section

namespace NumLean

/-- The real scalar `R` with its tensor storage `Rs`: the unsized `ArrayType` storage, which is also
the default storage of `R` (`HasDefaultFlatRepr R Rs`, a parent so that `TensorType Rs` and
`Tensor R I` can be stated), and the data-moving and algebraic tensor operations on it. -/
class RealModelOps (R : Type) (Rs : outParam Type) extends
  ROps R,
  -- lawful data structure operations
  ArrayType Rs R,
  HasDefaultFlatRepr R Rs,
  TensorType Rs,
  TensorRingOps Rs R,
  Axpy R R


class LawfulRealModelOps (R : Type) {Rs : outParam Type}
    [RealModelOps R Rs] [ToReal R] : Prop extends
    LawfulROps R,
    LawfulTensorRingOps Rs R

class LawfulRealModel (R : semiOutParam Type) {Rs : outParam Type} [RealModelOps R Rs]
    [ToReal R] : Prop extends LawfulRealModelOps R
