module

public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.Complex64
public import NumLean.Interface.Host.Internal.Complex64.NativeTensorAlgebra

/-! # `TensorRingOps` on `Buffer Complex64` with the native kernels

The generic `ArrayType` instance (`instTensorRingOpsOfArrayType`, low priority) with `tensorDot`,
`tensorGemv`, `tensorGemm`, `tensorGemvNew` and `tensorGemmNew` replaced by the C kernels of `c/complex64_tensor_ops.c`: their
logical bodies are the generic ones, their run-time bodies the native wrappers of
`Interface/Host/Internal/Complex64/NativeTensorAlgebra.lean`. `TensorType` and `TensorScatterAddOps` are the generic
instances. Float64-backed storage has no exact lawful instance, only the rounding-error laws
(`LawfulRoundingComplexTensorRingOps`). -/

@[expose] public section

namespace NumLean
namespace Complex64

open Tensor

/-- Sesquilinear dot `∑ star xᵢ * yᵢ` (the first argument is conjugated), run natively. -/
@[implemented_by tensorDotNative]
def tensorDot {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m)) : Complex64 :=
  ArrayType.tensorDot xs xmap ys ymap

/-- `y[ymap i] := alpha * ∑ⱼ op(A)[amap (i, j)] * x[xmap j] + beta * y[ymap i]` (`op` conjugates
when `conjA`; `beta = none` overwrites `y` without reading it), run natively. -/
@[implemented_by tensorGemvNative]
def tensorGemv {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Complex64 (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) : Tensor Complex64 (Fin yn) :=
  ArrayType.tensorGemv conjA alpha beta A amap x xmap y ymap hymap

/-- For every batch index `b`, `C[cmap (b, i, j)] := alpha * ∑ₖ op(A)[amap (b, i, k)] *
op(B)[bmap (b, k, j)] + beta * C[cmap (b, i, j)]` (`op` conjugates when `conjA`/`conjB`;
`beta = none` overwrites `C` without reading it), run natively. -/
@[implemented_by tensorGemmNative]
def tensorGemm {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor Complex64 (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) : Tensor Complex64 (Fin cn) :=
  ArrayType.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap

/-- `alpha * op(A) x` into a fresh dense row-major output over `rows`, run natively on a privately
allocated uninitialised buffer (`hasBeta = false`: every entry is stored, none is read). -/
@[implemented_by tensorGemvNewNative]
def tensorGemvNew {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor Complex64 (Fin rows.numel) :=
  ArrayType.tensorGemvNew conjA alpha A amap x xmap

/-- For every batch index `b`, `alpha * op(A[b]) op(B[b])` into a fresh dense row-major output over
`(b, i, j)`, run natively on a privately allocated uninitialised buffer (`hasBeta = false`: every
entry is stored, none is read). -/
@[implemented_by tensorGemmNewNative]
def tensorGemmNew {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor Complex64 (Fin (bs.prod (is.prod js)).numel) :=
  ArrayType.tensorGemmNew conjA conjB alpha A amap B bmap

end Complex64

/-- The construction of the instance `TensorRingOps (Buffer Complex64) Complex64` (declared in
`Interface/Host/Complex64/TensorAlgebra.lean`). -/
@[instance_reducible]
def Internal.instTensorRingOpsBufferComplex64  : TensorRingOps (Buffer Complex64) Complex64 where
  tensorSum := ArrayType.tensorSum
  tensorAxpy := ArrayType.tensorAxpy
  tensorAxpySelf := ArrayType.tensorAxpySelf
  tensorScal := ArrayType.tensorScal
  tensorDot := Complex64.tensorDot
  tensorMul := ArrayType.tensorMul
  tensorGemv := Complex64.tensorGemv
  tensorGer := ArrayType.tensorGer
  tensorGemm := Complex64.tensorGemm
  tensorGemvNew := Complex64.tensorGemvNew
  tensorGemmNew := Complex64.tensorGemmNew

attribute [local instance] Internal.instTensorRingOpsBufferComplex64

end NumLean
