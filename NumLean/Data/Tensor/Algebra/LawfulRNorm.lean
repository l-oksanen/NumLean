module

public import NumLean.Interfaces.Algebra.RNorm.Lawful
public import NumLean.Data.Tensor.Algebra.AdjointSpace

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {nX nI} [HasDefaultFlatRepr X Ks]

section Real

variable [ArrayType Ks ℝ] [HasDefaultFlatRepr ℝ Ks] [HasFlatRepr X Ks nX] [IndexType I nI]
  [TensorRingOps Ks ℝ] [LawfulTensorRingOps Ks ℝ]

/-- At the real storage scalar the NumLean norm of a tensor is its Mathlib norm (`toReal` is the
identity). -/
theorem rnorm_eq_norm_real (x : Tensor X I) : RNorm.rnorm x = ‖x‖ := rfl

/-- Tensors over the real storage scalar `ℝ` (`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`):
`rnorm` is the Mathlib norm. -/
instance instLawfulRNormReal : LawfulRNorm (Tensor X I) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm_real]; exact norm_add_le u v
  rnorm_smul c v := by simp only [rnorm_eq_norm_real]; rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := by
    have : (RNorm.rnorm : Tensor X I → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_real
    rw [this]; exact continuous_norm

end Real

section Complex

variable [ArrayType Ks ℂ] [HasDefaultFlatRepr ℂ Ks] [HasFlatRepr X Ks nX] [IndexType I nI]
  [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ]

/-- At the complex storage scalar `ℂ` the NumLean norm of a tensor is its Mathlib norm
(`toReal` is the identity on `ℝ`). -/
theorem rnorm_eq_norm_complex (x : Tensor X I) : RNorm.rnorm x = ‖x‖ := rfl

/-- Tensors over the complex storage scalar `ℂ` (`ℂ^[I]`), as a real vector space: `rnorm` is the
Mathlib norm. -/
instance instLawfulRNormComplex : LawfulRNorm (Tensor X I) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm_complex]; exact norm_add_le u v
  rnorm_smul c v := by simp only [rnorm_eq_norm_complex]; rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := by
    have : (RNorm.rnorm : Tensor X I → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_complex
    rw [this]; exact continuous_norm

end Complex

section Inner

variable {K : Type} [RCLike K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- `rnorm` is the Hilbert norm of the tensor inner product. -/
instance instLawfulRNormInner : LawfulRNormInner K (Tensor X I) where
  rnorm_eq_norm₂ v := by
    exact toReal_rnorm_eq_norm₂ v

end Inner

end NumLean.Tensor
