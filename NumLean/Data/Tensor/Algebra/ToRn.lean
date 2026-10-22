module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Interfaces.ToReal
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The exact real image `toRn` of a tensor

`toRn x : EuclideanSpace ℝ (Fin (nI * nX))` is the flat data of `x` read through `toReal`. It needs
only `ToReal`, so finite-precision bounds (`Data/Tensor/Algebra/Rounding.lean`) state their exact
reference value with it. In the exact model it is an isometric linear bijection (`norm_toRn`,
`toRn_add`, `toRn_smul`, `toRnIsometryEquiv` in `Data/Tensor/Algebra/Lawful.lean`).
-/

namespace NumLean.Tensor

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

/-- An index below `nI * nX` is in bounds of the storage of a tensor. -/
theorem lt_size_data (x : Tensor X I) {k : Nat} (hk : k < nI * nX) : k < ArrayType.size x.data :=
  x.size_data ▸ hk

variable [ToReal K]

/-- The flat coordinates of a tensor, mapped to `ℝ` by `toReal`. -/
noncomputable def toRn (x : Tensor X I) : EuclideanSpace ℝ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => toReal (ArrayType.get x.data k.1 (x.lt_size_data k.2))

@[simp]
theorem toRn_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    toRn x k = toReal (ArrayType.get x.data k.1 (x.lt_size_data k.2)) := rfl

end NumLean.Tensor
