module

public import Init.Data.Float.Float
public import Init.Data.Float.Float32

/-! Raw bindings to the C library's fused multiply-add, in `c/float_fma.c`.

`fma a b c` is `a * b + c` rounded once (C `fma`); `fmaf` is the same on `Float32` (C `fmaf`).
The logical meaning is given by `NumLean.Float.exactFma` and `NumLean.Float32.exactFma`
(`Float64/Fma.lean`, `Float32/Fma.lean`), whose bodies are the model function
`Float.Model.UnpackedFloat.fma` and which use these as their compiled code.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import modules of the `NumLean` library) and the externs are available to the
interpreter. -/

@[expose] public section

namespace NumLean.Native

/-- `a * b + c` rounded once to nearest even: C `fma`. -/
@[extern "numlean_float_fma"]
opaque fma (a b c : Float) : Float

/-- `a * b + c` rounded once to nearest even: C `fmaf`. -/
@[extern "numlean_float32_fma"]
opaque fmaf (a b c : Float32) : Float32

end NumLean.Native
