module

public import Init.Data.FloatArray.Basic

/-! Raw bindings to the native `Complex64` kernels in `c/complex64_tensor_ops.c`.

The arrays are the interleaved `re, im` storage of `Complex64Vector`; offsets and strides are in
complex elements, with one stride array per logical index group.  The kernels follow the
evaluation order of the Lean reference implementations in `Complex64/TensorAlgebra.lean`.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import modules of the `NumLean` library) and the externs are available to the
interpreter.  For the same reason `dot` returns `RawComplex64`, which has the runtime
representation of `NumLean.Complex64` (constructor `0` with two scalar `Float` fields); the
wrapper in `Complex64/Impl/TensorAlgebra.lean` rebuilds the `Complex64` from its two fields. -/

@[expose] public section

namespace NumLean
namespace Complex64Vector.Native

/-- Same runtime representation as `NumLean.Complex64`. -/
structure RawComplex64 where
  re : Float
  im : Float
deriving Inhabited

/-- `∑ i, conj x[xOff + i·xStrides] * y[yOff + i·yStrides]` over the row-major multi-index `i`
(sesquilinear: the first argument is conjugated).

`desc = [r, shape (r), xOff, xStrides (r), yOff, yStrides (r)]`. -/
@[extern "numlean_complex64_tensor_dot"]
opaque dot (desc : @& Array Nat) (xs ys : @& FloatArray) : RawComplex64

/-- `y[rows] := alpha * A[rows, cols] · x[cols] + beta * y[rows]`.

`desc = [ra, rc, rows (ra), cols (rc), aOff, aRowStrides (ra), aColStrides (rc), xOff,
xStrides (rc), yOff, yStrides (ra)]`. -/
@[extern "numlean_complex64_tensor_gemv"]
opaque gemv (alphaRe alphaIm betaRe betaIm : Float) (desc : @& Array Nat)
    (A x : @& FloatArray) (y : FloatArray) : FloatArray

/-- `C[is, js] := alpha * A[is, ks] · B[ks, js] + beta * C[is, js]`.

`desc = [ri, rj, rk, is (ri), js (rj), ks (rk), aOff, aIStrides (ri), aKStrides (rk), bOff,
bKStrides (rk), bJStrides (rj), cOff, cIStrides (ri), cJStrides (rj)]`. -/
@[extern "numlean_complex64_tensor_gemm"]
opaque gemm (alphaRe alphaIm betaRe betaIm : Float) (desc : @& Array Nat)
    (A B : @& FloatArray) (C : FloatArray) : FloatArray

/-- `a * xs[k]` for every `k` of the interleaved `re, im` array (`2n` floats): the real action of
`a` on a `Complex64Vector`.  Reuses `xs` when it is exclusive. -/
@[extern "numlean_complex64_real_scal"]
opaque realScal (a : Float) (xs : FloatArray) : FloatArray

/-- `ys[k] + a * xs[k]` for every `k` of the interleaved arrays, without fused multiply-add.
Reuses `ys` when it is exclusive. -/
@[extern "numlean_complex64_real_axpy"]
opaque realAxpy (a : Float) (xs : @& FloatArray) (ys : FloatArray) : FloatArray

/-- `∑ₖ xs[k] * ys[k]` over the interleaved arrays, with four independent accumulators: lane `j`
sums the products with `k ≡ j (mod 4)` in index order from `0`, and the result is
`(l₀ + l₁) + (l₂ + l₃)`. -/
@[extern "numlean_complex64_real_dot"]
opaque realDot (xs ys : @& FloatArray) : Float

end Complex64Vector.Native
end NumLean
