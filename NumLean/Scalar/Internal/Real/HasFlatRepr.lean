module

public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.HasFlatRepr.Instances
public import NumLean.Storage.Internal.HasFlatReprProd
public import NumLean.Storage.Internal.OfFlatFn
public import NumLean.Storage.Internal.HasFlatReprDeriving

/-! `HasDefaultFlatRepr ℝ (Array ℝ)` and `ℂ`. Internal to `Scalar/Real.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of reals are stored in `Array ℝ`, the specification storage. -/
instance : HasDefaultFlatRepr ℝ (Array ℝ) where

/-- Tensors of complex numbers use `Array ℂ`, the specification storage. -/
instance instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ) where

end NumLean
