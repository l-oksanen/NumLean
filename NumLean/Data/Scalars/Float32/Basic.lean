module

public import Init.Data.Float.Float32
public import Init.Data.Float.Model.Float32

@[expose] public section

namespace NumLean.Float32

/-- The unpacked form of a `Float32` in core's model: the `unpack` of the `IEEEBinary Float32`
instance and the argument unpacking of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def unpack (x : _root_.Float32) : Float.Model.UnpackedFloat := x.toModel.unpack

/-- Pack an unpacked float into a `Float32`; the `pack` of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def pack (f : Float.Model.UnpackedFloat) : _root_.Float32 :=
  _root_.Float32.ofModel (_root_.Float32.Model.pack f)

end NumLean.Float32
