module

public import Init.Data.Float.Float32
public import NumLean.Data.Scalars.FmaNative
public import NumLean.Data.Scalars.FastLiterals
public import NumLean.Data.Scalars.Float32.Basic
public import NumLean.Data.Scalars.IEEE.Fma
public import NumLean.Data.Scalars.IEEE.OfUnpacked

/-!
# Fused multiply-add on `Float32`

`NumLean.Float32.exactFma a b c` is `a * b + c` rounded once to nearest even, as for `Float64`
(`Float64/Fma.lean`): the logical body is the model function `Float.Model.UnpackedFloat.fma` in
`Format.binary32`; the compiled code is the C library's `fmaf`,
bound by `@[extern]` in `FmaNative.lean`.
-/

@[expose] public section

namespace NumLean.Float32

/-- `a * b + c` rounded once (IEEE `fusedMultiplyAdd`): the model function
`Float.Model.UnpackedFloat.fma` in `Format.binary32`.

Trusted run-time code: the compiled code is C `fmaf`, correctly rounded by the C standard, so it
agrees with the body. NaN payloads are identified by core's model. -/
@[implemented_by NumLean.Native.fmaf]
def exactFma (a b c : _root_.Float32) : _root_.Float32 :=
  IEEEBinary.ofUnpacked₃ unpack pack (Float.Model.UnpackedFloat.fma .binary32) a b c

end NumLean.Float32
