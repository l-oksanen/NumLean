module

public import Init.Data.Float.Model.Unpacked.Basic
@[expose] public section

/-!
# Model operations on a packed float type

`IEEEBinary.ofUnpacked₁ unpack pack f x` applies the model function `f` to the unpacked argument
and packs the result; `ofUnpacked₃` is the same for three arguments (`fma`). The per-type exact
operations (`exactFloor`, `exactCeil`, `exactRound`, `floorInt`, `exactFma`) are one-line uses of
these two, with the type's own `unpack` and `pack` (`NumLean.Float64.unpack`/`pack`,
`NumLean.Float32.unpack`/`pack`).

The helpers take `unpack` and `pack` as arguments and not an `[IEEEBinary F]` instance: the `ROps`
instances of `Float64` and `Float32` use these definitions, and `IEEEBinary F` requires `ROps F`.
The `IEEEBinary` instances use the same `unpack`, so their fields are `rfl`.

The helpers are `@[inline]`, so a use is compiled as the application it unfolds to; `pack` may
return any type (`floorInt` packs with `id`).
-/

namespace NumLean.IEEEBinary

open Float.Model (UnpackedFloat)

/-- Apply the model function `f` to the unpacked `x` and pack the result. -/
@[inline] def ofUnpacked₁ {F α β : Type} (unpack : F → UnpackedFloat) (pack : α → β)
    (f : UnpackedFloat → α) (x : F) : β :=
  pack (f (unpack x))

/-- Apply the model function `f` to the unpacked `a`, `b`, `c` and pack the result. -/
@[inline] def ofUnpacked₃ {F α β : Type} (unpack : F → UnpackedFloat) (pack : α → β)
    (f : UnpackedFloat → UnpackedFloat → UnpackedFloat → α) (a b c : F) : β :=
  pack (f (unpack a) (unpack b) (unpack c))

end NumLean.IEEEBinary
