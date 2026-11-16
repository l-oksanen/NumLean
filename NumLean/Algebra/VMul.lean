module

/-!
# Matrix and vector products

Tier 1. The class `VMul` and the scoped notation `*ᵥ`.
-/

@[expose] public section

namespace NumLean

/-- `A *ᵥ B`: the matrix-vector (`A *ᵥ v`), vector-matrix (`u *ᵥ A`) and matrix-matrix product.
The instances are in `Tensor/Algebra/Products.lean` and, for views,
`Tensor/Algebra/ViewProducts.lean`.
`X^[I, J, K]` is right-associated (`X^[I, [J, K]]`), so `T *ᵥ B` with `T : R^[I, J, K]` and
`B : R^[J, K]` reads `T` as a matrix over `I × (J × K)` and gives `R^[I]`. -/
class VMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  vmul : α → β → γ

scoped infixr:73 " *ᵥ " => VMul.vmul

end NumLean
