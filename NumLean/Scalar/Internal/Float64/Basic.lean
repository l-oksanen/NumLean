module

public import Init.Data.Float
public import Init.Data.Float.Model.Float
public import NumLean.Scalar.Internal.FastLiterals

/-! The type `Float64` (`abbrev Float64 := Float`). Internal to `Scalar/Float64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

abbrev Float64 := Float

namespace Float64

/-- The unpacked form of a `Float64` in core's model: the `unpack` of the `IEEEBinary Float64`
instance and the argument unpacking of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def unpack (x : Float64) : Float.Model.UnpackedFloat := x.toModel.unpack

/-- Pack an unpacked float into a `Float64`; the `pack` of `IEEEBinary.ofUnpacked₁`. -/
@[inline] def pack (f : Float.Model.UnpackedFloat) : Float64 := Float.ofModel (Float.Model.pack f)

/-- The sign bit of `x` is set (negative numbers, `-0`, negative NaNs). -/
@[inline] def signBit (x : Float64) : Bool := x.toBits >>> 63 == 1

/-- `|t|` with the sign of `s` (C `copysign`). -/
@[inline] def copySign (t s : Float64) : Float64 := if signBit s then -t.abs else t.abs

end Float64

end NumLean
