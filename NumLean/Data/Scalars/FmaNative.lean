module

public import Init.Data.Float.Float
public import Init.Data.Float.Float32

/-! Raw bindings to the C library's fused multiply-add: `fma` and `fmaf`, bound directly by
`@[extern]` (as core binds `sqrt` for `Float.sqrt`), with no NumLean C file.

`fma a b c` is `a * b + c` rounded once (C `fma`); `fmaf` is the same on `Float32` (C `fmaf`).
The logical meaning is given by `NumLean.Float64.exactFma` and `NumLean.Float32.exactFma`
(`Float64/Fma.lean`, `Float32/Fma.lean`), whose bodies are the model function
`Float.Model.UnpackedFloat.fma` and which use these as their compiled code.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import modules of the `NumLean` library). Precompiling is what makes the externs
available to the interpreter: `#eval`/`#guard` (e.g. `Tests/Fma.lean`) call the compiled boxed
wrapper of an extern, which exists only in a precompiled module. -/

@[expose] public section

namespace NumLean.Native

/-- `a * b + c` rounded once to nearest even: C `fma`. -/
@[extern "fma"]
opaque fma (a b c : Float) : Float

/-- `a * b + c` rounded once to nearest even: C `fmaf`. -/
@[extern "fmaf"]
opaque fmaf (a b c : Float32) : Float32

end NumLean.Native
