module

public import Init.Data.ByteArray.Basic

/-! Raw bindings to the native `Complex64` kernels in `c/complex64_tensor_ops.c`.

The arrays are the `ByteArray` payloads of `Buffer Complex64`: interleaved `re, im` doubles, 16
bytes per element.  The kernels read them in place (borrowed `@&` inputs) assuming only 8-byte
alignment, and update the output argument in place when it is exclusive and copy it otherwise.
Offsets and strides are in complex elements, with one stride array per logical index group.
The byte size of an array is never used as an element count, since a `Buffer` may carry trailing
bytes: `realScal`, `realAxpy` and `realDot` take the number `n` of complex elements.  The kernels follow the
evaluation order of the `Vector` specifications
(`Interface/Spec/TensorAlgebra.lean`) that are the logical bodies of the `Complex64` operations.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import modules of the `NumLean` library) and the externs are available to the
interpreter.  For the same reason `dot` returns `RawComplex64`, which has the runtime
representation of `NumLean.Complex64` (constructor `0` with two scalar `Float` fields); the
wrapper in `Interface/Host/Internal/Complex64/NativeTensorAlgebra.lean` rebuilds the `Complex64` from its two fields. -/

@[expose] public section

namespace NumLean
namespace Complex64.Native

/-- Same runtime representation as `NumLean.Complex64`. -/
structure RawComplex64 where
  re : Float
  im : Float
deriving Inhabited

/-- `∑ i, conj x[xOff + i·xStrides] * y[yOff + i·yStrides]` over the row-major multi-index `i`
(sesquilinear: the first argument is conjugated).

`desc = [r, shape (r), xOff, xStrides (r), yOff, yStrides (r)]`. -/
@[extern "numlean_complex64_tensor_dot"]
opaque dot (desc : @& Array Nat) (xs ys : @& ByteArray) : RawComplex64

/-- `y[rows] := alpha * op(A)[rows, cols] · x[cols] + beta * y[rows]`, where `op(A)` is `A`, or
`A` with every entry conjugated when `conjA` is set. With `hasBeta = false` the update is
`alpha * op(A)[rows, cols] · x[cols]`, `y` is not read and `betaRe`, `betaIm` are ignored.

`desc = [ra, rc, rows (ra), cols (rc), aOff, aRowStrides (ra), aColStrides (rc), xOff,
xStrides (rc), yOff, yStrides (ra)]`. -/
@[extern "numlean_complex64_tensor_gemv"]
opaque gemv (conjA hasBeta : Bool) (alphaRe alphaIm betaRe betaIm : Float) (desc : @& Array Nat)
    (A x : @& ByteArray) (y : ByteArray) : ByteArray

/-- For every batch index `b` of `bs`:
`C[b, is, js] := alpha * op(A)[b, is, ks] · op(B)[b, ks, js] + beta * C[b, is, js]`, where
`op(X)` is `X`, or `X` with every entry conjugated when its flag (`conjA`, `conjB`) is set. With
`hasBeta = false` the update is `alpha * op(A)[b, is, ks] · op(B)[b, ks, js]`, `C` is not read and
`betaRe`, `betaIm` are ignored. The batch is the outermost loop.

`desc = [rb, ri, rj, rk, bs (rb), is (ri), js (rj), ks (rk), aOff, aBStrides (rb), aIStrides (ri),
aKStrides (rk), bOff, bBStrides (rb), bKStrides (rk), bJStrides (rj), cOff, cBStrides (rb),
cIStrides (ri), cJStrides (rj)]`: each layout's offset and strides in the order of its source
`bs × (is × ks)`, `bs × (ks × js)`, `bs × (is × js)`, as `Layout.pushTo` writes them. -/
@[extern "numlean_complex64_tensor_gemm"]
opaque gemm (conjA conjB hasBeta : Bool) (alphaRe alphaIm betaRe betaIm : Float)
    (desc : @& Array Nat) (A B : @& ByteArray) (C : ByteArray) : ByteArray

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
