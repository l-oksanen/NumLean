module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor

/-!
# `Tensor.matrixEquiv` and the transpose

NumLean has `SmallTensor.matrixEquiv_transpose` but no `Tensor.matrixEquiv_transpose`
(`NUMLEAN_GAPS.md`).
-/

@[expose] public section

namespace NumLean

universe v w

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w}
  {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] [CommRing R] [Star R] [TensorRingOps Rs R]
  [LawfulTensorRingOps Rs R]

/-- The matrix of the transpose of a matrix tensor is the transpose of its matrix. -/
theorem Tensor.matrixEquiv_transpose (A : Tensor R (I × J)) :
    Tensor.matrixEquiv A.transpose = (Tensor.matrixEquiv A).transpose := by
  ext j i
  simp [Tensor.getElem_transpose]

end NumLean
