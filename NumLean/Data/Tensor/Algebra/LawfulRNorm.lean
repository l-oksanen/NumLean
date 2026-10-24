module

public import NumLean.Interfaces.Algebra.RNorm.Lawful
public import NumLean.Data.Tensor.Algebra.AdjointSpace

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {nX nI} [HasDefaultFlatRepr X Ks]

section RCLike

variable {K : Type} [RCLike K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- At every `RCLike` storage scalar the NumLean norm of a tensor is its Mathlib norm (`toReal` is
the identity on `ℝ`). -/
theorem rnorm_eq_norm (x : Tensor X I) : RNorm.rnorm x = ‖x‖ := rfl

/-- Tensors over an `RCLike` storage scalar `K` (`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`,
`ℂ^[I]`): `rnorm` is the Mathlib norm.

The arguments `Module ℝ (Tensor X I)` and `IsScalarTower ℝ K (Tensor X I)` are there because a
generic `RCLike K` gives no `SMul ℝ (Tensor X I)`; the real scalars act through them. At `ℝ` they
are the tensor's own `Module ℝ`, at `ℂ` they are Mathlib's `Module.complexToReal` with its scalar
tower. -/
instance instLawfulRNorm [Module ℝ (Tensor X I)] [IsScalarTower ℝ K (Tensor X I)] :
    LawfulRNorm (Tensor X I) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm]; exact norm_add_le u v
  rnorm_smul c v := by
    simp only [rnorm_eq_norm]
    rw [← algebraMap_smul K c v, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal]
  continuous_rnorm := by
    have : (RNorm.rnorm : Tensor X I → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm
    rw [this]; exact continuous_norm

/-- `rnorm` is the Hilbert norm of the tensor inner product. -/
instance instLawfulRNormInner : LawfulRNormInner K (Tensor X I) where
  rnorm_eq_norm₂ v := by
    exact toReal_rnorm_eq_norm₂ v

end RCLike

end NumLean.Tensor
