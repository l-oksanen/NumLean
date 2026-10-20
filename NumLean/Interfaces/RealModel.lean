module

public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import NumLean.Interfaces.Algebra.Axpy
public import NumLean.Interfaces.ArrayType
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.TensorType
public import NumLean.Data.Tensor.Ops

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


class LawfulDataRealModelOps (R : Type) {Rs : outParam Type} [RealModelOps R Rs] extends
    LawfulDataROps R

class LawfulRealModelOps (R : Type) {Rs : outParam Type}
    [RealModelOps R Rs] [LawfulDataRealModelOps R] : Prop extends
    LawfulROps R,
    LawfulTensorRingOps Rs R

class LawfulRealModel (R : semiOutParam Type) {Rs : outParam Type} [RealModelOps R Rs] extends
    LawfulDataRealModelOps R, LawfulRealModelOps R

-- if you introduce RealModelOps, we attach Rs to R as the default storage: the parent
-- `RealModelOps.toHasDefaultFlatRepr` is an instance.

variable {R Rs} [RealModelOps R Rs] [LawfulRealModel R]

-- todo: move NatCast and IntCast to some *Ops
example : AddGroupOps (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
@[reducible]
def hhihi : AddGroup (Tensor R (Fin 10 × Fin 10)) := by infer_instance

example : SMul R (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
noncomputable
example : NormedAddCommGroup (Tensor R (Fin 10)) := by infer_instance
open scoped Bridge in
noncomputable
example : NormedSpace R (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
noncomputable
example {R Rs} [RealModelOps R Rs] [LawfulRealModel R] : NormedAddCommGroup R := by infer_instance
