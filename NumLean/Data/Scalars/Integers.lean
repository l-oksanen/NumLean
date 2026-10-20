module

public import NumLean.Data.Buffer
public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.HasFlatRepr.Basic

@[expose] public section

namespace NumLean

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

example : Tensor Int32 (Fin 3) := Tensor.ofFn fun i : Fin 3 => (Int32.ofInt i.val)

example (x : Tensor Int32 (Fin 3)) : Int32 := x[(1 : Fin 3)]

example : Tensor UInt64 (Fin 3) := Tensor.ofFn fun i : Fin 3 => (i.val.toUInt64)

example (x : Tensor UInt64 (Fin 3)) : UInt64 := x[(2 : Fin 3)]

end NumLean
