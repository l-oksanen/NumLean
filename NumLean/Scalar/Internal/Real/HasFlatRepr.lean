module

public import NumLean.Interfaces.HasFlatRepr

@[expose] public section

namespace NumLean

/-- Tensors of reals are stored in `Array ℝ`, the specification storage. -/
instance : HasDefaultFlatRepr ℝ (Array ℝ) where

/-- Tensors of complex numbers use `Array ℂ`, the specification storage. -/
instance instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ) where

end NumLean
