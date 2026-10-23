module

public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float
public import NumLean.Data.Scalars.FmaNative
public import NumLean.Data.Scalars.Float64.Basic
public import NumLean.Data.Scalars.IEEE.Fma

/-!
# Fused multiply-add on `Float`

`NumLean.Float.exactFma a b c` is `a * b + c` rounded once to nearest even. Its logical body is the
model function `Float.Model.UnpackedFloat.fma` (`NumLean/Data/Scalars/IEEE/Fma.lean`); the compiled
code is the C library's `fma`, bound by `@[extern]` in
`FmaNative.lean`. This is trusted run-time code: the C standard
requires `fma` to be correctly rounded, which is what the body says; `Tests/Fma.lean` compares the
two on hard cases (exact ties, cancellation, subnormal results, overflow) at run time. It is the
field `IEEEBinary.fma` of the `Float` instance (`Float64/Rounding.lean`), where the laws are proved
once for every IEEE binary type (`IEEEBinary.fma_error_le`, `isNearestFloat_fma`, …).
-/

@[expose] public section

namespace NumLean.Float

/-- `a * b + c` rounded once (IEEE `fusedMultiplyAdd`): the model function
`Float.Model.UnpackedFloat.fma`.

Trusted run-time code: the compiled code is C `fma`, correctly rounded by the C standard, so it
agrees with the body. NaN payloads are identified by core's model. -/
@[implemented_by NumLean.Native.fma]
def exactFma (a b c : _root_.Float) : _root_.Float :=
  _root_.Float.ofModel
    (_root_.Float.Model.pack (_root_.Float.Model.UnpackedFloat.fma .binary64
      a.toModel.unpack b.toModel.unpack c.toModel.unpack))

end NumLean.Float
