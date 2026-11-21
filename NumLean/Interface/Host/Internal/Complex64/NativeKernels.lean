module

public import Init.Data.ByteArray.Basic

/-! # Raw bindings to the native real action on `Complex64` storage (`c/complex64_tensor_ops.c`)

The arrays are the `ByteArray` payloads of `Buffer Complex64`: interleaved `re, im` doubles, 16
bytes per element.  The kernels read them in place (borrowed `@&` inputs) assuming only 8-byte
alignment, and update the output argument in place when it is exclusive and copy it otherwise.
The byte size of an array is never used as an element count, since a `Buffer` may carry trailing
bytes: `realScal`, `realAxpy` and `realDot` take the number `n` of complex elements.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import modules of the `NumLean` library) and the externs are available to the
interpreter. -/

@[expose] public section

namespace NumLean
namespace Complex64.Native

/-- `a * xs[k]` for the first `2n` doubles `k` of the interleaved `re, im` bytes (`n` complex
elements): the real action of `a` on a `Buffer Complex64`.  Reuses `xs` when it is exclusive. -/
@[extern "numlean_complex64_real_scal"]
opaque realScal (a : Float) (n : USize) (xs : ByteArray) : ByteArray

/-- `ys[k] + a * xs[k]` for the first `2n` doubles `k` of the interleaved arrays (`n` complex
elements), without fused multiply-add.  Reuses `ys` when it is exclusive. -/
@[extern "numlean_complex64_real_axpy"]
opaque realAxpy (a : Float) (n : USize) (xs : @& ByteArray) (ys : ByteArray) : ByteArray

/-- `∑ₖ xs[k] * ys[k]` over the first `2n` doubles of the interleaved arrays (`n` complex
elements), with four independent accumulators: lane `j`
sums the products with `k ≡ j (mod 4)` in index order from `0`, and the result is
`(l₀ + l₁) + (l₂ + l₃)`. -/
@[extern "numlean_complex64_real_dot"]
opaque realDot (n : USize) (xs ys : @& ByteArray) : Float

end Complex64.Native
end NumLean
