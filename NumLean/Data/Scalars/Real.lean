module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Interfaces.HasFlatRepr

@[expose] public section

open NumLean

instance : HasDefaultFlatRepr ℝ (Vector ℝ) where
