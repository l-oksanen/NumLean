module

public import NumLean.Data.Buffer
public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.HasFlatRepr.Basic
public import NumLean.Interfaces.Algebra.Ring.Basic

@[expose] public section

namespace NumLean

instance : NatCast UInt8 where
  natCast n := UInt8.ofNat n

instance : OfNat UInt8 n where
  ofNat := UInt8.ofNat n

instance : Interfaces.Algebra.SemiringOps UInt8 where
  nsmul n x := UInt8.ofNat (n * x.toNat)
  npow n x := UInt8.ofNat (x.toNat ^ n)

/-- Tensors of `UInt8` are stored in packed `Buffer UInt8`. -/
instance : HasDefaultFlatRepr UInt8 (Buffer UInt8) where

/-- Tensors of `UInt16` are stored in packed `Buffer UInt16`. -/
instance : HasDefaultFlatRepr UInt16 (Buffer UInt16) where
/-- Tensors of `UInt32` are stored in packed `Buffer UInt32`. -/
instance : HasDefaultFlatRepr UInt32 (Buffer UInt32) where
/-- Tensors of `UInt64` are stored in packed `Buffer UInt64`. -/
instance : HasDefaultFlatRepr UInt64 (Buffer UInt64) where
/-- Tensors of `Int8` are stored in packed `Buffer Int8`. -/
instance : HasDefaultFlatRepr Int8 (Buffer Int8) where
/-- Tensors of `Int16` are stored in packed `Buffer Int16`. -/
instance : HasDefaultFlatRepr Int16 (Buffer Int16) where
/-- Tensors of `Int32` are stored in packed `Buffer Int32`. -/
instance : HasDefaultFlatRepr Int32 (Buffer Int32) where
/-- Tensors of `Int64` are stored in packed `Buffer Int64`. -/
instance : HasDefaultFlatRepr Int64 (Buffer Int64) where

end NumLean
