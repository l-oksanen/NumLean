module

public import Init.Data.Float.Float32
public import Init.Data.Float.Model.Float32

/-! The `NumLean.Float32` helpers (`unpack`, `pack`, `signBit`, `copySign`) on core's `Float32`. Internal to `Scalar/Float32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean.Float32

/-- The unpacked form of a `Float32` in core's model: the `unpack` of the `IEEEBinary Float32`
instance and the argument unpacking of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def unpack (x : _root_.Float32) : Float.Model.UnpackedFloat := x.toModel.unpack

/-- Pack an unpacked float into a `Float32`; the `pack` of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def pack (f : Float.Model.UnpackedFloat) : _root_.Float32 :=
  _root_.Float32.ofModel (_root_.Float32.Model.pack f)

/-- The sign bit of `x` is set (negative numbers, `-0`, negative NaNs). -/
@[inline] def signBit (x : _root_.Float32) : Bool := x.toBits >>> 31 == 1

/-- `|t|` with the sign of `s` (C `copysign`). -/
@[inline] def copySign (t s : _root_.Float32) : _root_.Float32 :=
  if signBit s then -t.abs else t.abs

end NumLean.Float32
