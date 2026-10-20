module

public import NumLean.Data.Buffer
public import NumLean.Interfaces.HasFlatRepr.Basic

@[expose] public section

namespace NumLean

/-- Tensors of `UInt8` are stored in packed `Buffer UInt8`. -/
instance : HasDefaultFlatRepr UInt8 (Buffer UInt8) where

end NumLean
