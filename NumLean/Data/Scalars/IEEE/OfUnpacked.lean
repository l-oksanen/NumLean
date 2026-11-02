module

public import Init.Data.Float.Model.Unpacked.Basic
@[expose] public section

/-!
# Model operations on a packed float type

`IEEEBinary.ofUnpacked₁ unpack pack f x` applies the model function `f` to the unpacked argument
and packs the result. The per-type exact operations (`exactFloor`, `exactCeil`, `exactRound`,
`floorInt`) are one-line uses of it, with the type's own `unpack` and `pack` (`NumLean.Float64.unpack`/`pack`,
`NumLean.Float32.unpack`/`pack`).

The helper takes `unpack` and `pack` as arguments and not an `[IEEEBinary F]` instance: the `ROps`
instances of `Float64` and `Float32` use these definitions, and `IEEEBinary F` requires `ROps F`.
The `IEEEBinary` instances use the same `unpack`, so their fields are `rfl`.

The helper is `@[inline]`, so a use is compiled as the application it unfolds to; `pack` may
return any type (`floorInt` packs with `id`).
-/

namespace NumLean.IEEEBinary

open Float.Model (UnpackedFloat)

/-- Apply the model function `f` to the unpacked `x` and pack the result. -/
@[inline] def ofUnpacked₁ {F α β : Type} (unpack : F → UnpackedFloat) (pack : α → β)
    (f : UnpackedFloat → α) (x : F) : β :=
  pack (f (unpack x))

end NumLean.IEEEBinary
