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
wrapper in `Complex64/Impl/TensorAlgebra.lean` reinterprets it with `unsafeCast`. -/

@[expose] public section

namespace NumLean
namespace Complex64Vector.Native

/-- Same runtime representation as `NumLean.Complex64`. -/
structure RawComplex64 where
  re : Float
  im : Float
deriving Inhabited

/-- `∑ i, x[xOff + i·xStrides] * y[yOff + i·yStrides]` over the row-major multi-index `i`. -/
@[extern "numlean_complex64_tensor_dot"]
opaque dot (shape : @& Array USize)
    (xs : @& FloatArray) (xOff : USize) (xStrides : @& Array USize)
    (ys : @& FloatArray) (yOff : USize) (yStrides : @& Array USize) : RawComplex64

/-- `y[rows] := alpha * A[rows, cols] · x[cols] + beta * y[rows]`. -/
@[extern "numlean_complex64_tensor_gemv"]
opaque gemv (alphaRe alphaIm betaRe betaIm : Float)
    (rows cols : @& Array USize)
    (A : @& FloatArray) (aOff : USize) (aRowStrides aColStrides : @& Array USize)
    (x : @& FloatArray) (xOff : USize) (xStrides : @& Array USize)
    (y : FloatArray) (yOff : USize) (yStrides : @& Array USize) : FloatArray

/-- `C[is, js] := alpha * A[is, ks] · B[ks, js] + beta * C[is, js]`. -/
@[extern "numlean_complex64_tensor_gemm"]
opaque gemm (alphaRe alphaIm betaRe betaIm : Float)
    (is js ks : @& Array USize)
    (A : @& FloatArray) (aOff : USize) (aIStrides aKStrides : @& Array USize)
    (B : @& FloatArray) (bOff : USize) (bKStrides bJStrides : @& Array USize)
    (C : FloatArray) (cOff : USize) (cIStrides cJStrides : @& Array USize) : FloatArray

end Complex64Vector.Native
end NumLean
