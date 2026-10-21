module

public import NumLean.Mathlib.AdjointSpace.Basic
public import NumLean.Data.Tensor.Algebra.Lawful

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [HasFlatRepr X Ks nX] [IndexType I nI] [RCLike K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- `requiv (rnorm x) = ‖x‖₂` for tensors. `AdjointSpace K (Tensor X I)` comes from
`instInnerProductSpaceRCLike` through the generic instance
`NumLean.instAdjointSpaceOfInnerProductSpace`. -/
theorem requiv_rnorm_eq_norm₂ (x : Tensor X I) :
    LawfulDataRNorm.requiv (E := Tensor X I) (RNorm.rnorm x) = norm₂ K x :=
  (norm₂_eq_norm (𝕜 := K) x).symm

end NumLean.Tensor
