module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Interfaces.HasFlatRepr

@[expose] public section

open NumLean

/-- Tensors of reals are stored in `Array ℝ`, the specification storage. -/
instance : HasDefaultFlatRepr ℝ (Array ℝ) where
