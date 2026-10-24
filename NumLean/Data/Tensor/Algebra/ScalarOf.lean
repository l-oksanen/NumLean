module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Algebra.RCLike.Basic

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

/-- The real scalar of a tensor is the real scalar of its storage scalar. Nested tensors
`Tensor (Complex64^[2]) (Fin 3)` read the same storage scalar. -/
instance instRealScalarOf {R : Type} [RealScalarOf K R] : RealScalarOf (Tensor X I) R := ⟨⟩

/-- The complex scalar of a tensor is the complex scalar of its storage scalar. -/
instance instComplexScalarOf {C : Type} [ComplexScalarOf K C] : ComplexScalarOf (Tensor X I) C :=
  ⟨⟩

end NumLean.Tensor
