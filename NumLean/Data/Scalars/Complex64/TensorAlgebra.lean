module

public import NumLean.Data.Scalars.Complex64.HasFlatRepr
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Complex64.Impl.TensorAlgebra

/-! # `TensorRingOps` on `Buffer Complex64` with the native kernels

The generic `ArrayType` instance (`instTensorRingOpsOfArrayType`, low priority) with `tensorDot`,
`tensorGemv` and `tensorGemm` replaced by the C kernels of `c/complex64_tensor_ops.c`: their
logical bodies are the generic ones, their run-time bodies the native wrappers of
`Complex64/Impl/TensorAlgebra.lean`. `TensorType` and `TensorScatterAddOps` are the generic
instances. Float-backed storage has no exact lawful instance, only the rounding-error laws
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

/-- `y[ymap i] := alpha * ∑ⱼ A[amap (i, j)] * x[xmap j] + beta * y[ymap i]`, run natively. -/
@[implemented_by tensorGemvNative]
def tensorGemv {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Complex64 (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) : Tensor Complex64 (Fin yn) :=
  ArrayType.tensorGemv alpha beta A amap x xmap y ymap hymap

/-- `C[cmap (i, j)] := alpha * ∑ₖ A[amap (i, k)] * B[bmap (k, j)] + beta * C[cmap (i, j)]`, run
natively. -/
@[implemented_by tensorGemmNative]
def tensorGemm {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor Complex64 (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) : Tensor Complex64 (Fin cn) :=
  ArrayType.tensorGemm alpha beta A amap B bmap C cmap hcmap

end Complex64

/-- The tensor algebra of `Complex64` tensors: the generic loops, with the native `dot`, `gemv`
and `gemm`. Default priority, so it is chosen over the low-priority generic instance. -/
instance instTensorRingOpsBufferComplex64 : TensorRingOps (Buffer Complex64) Complex64 where
  tensorSum := ArrayType.tensorSum
  tensorAxpy := ArrayType.tensorAxpy
  tensorAxpySelf := ArrayType.tensorAxpySelf
  tensorScal := ArrayType.tensorScal
  tensorDot := Complex64.tensorDot
  tensorMul := ArrayType.tensorMul
  tensorGemv := Complex64.tensorGemv
  tensorGer := ArrayType.tensorGer
  tensorGemm := Complex64.tensorGemm

/- The native-backed instance is the one found at `Buffer Complex64`, and its `tensorDot` is the
native `Complex64.tensorDot`. -/
example : (inferInstance : TensorRingOps (Buffer Complex64) Complex64) =
    instTensorRingOpsBufferComplex64 := by
  with_reducible rfl

open Tensor in
example {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m)) :
    @TensorRingOps.tensorDot (Buffer Complex64) Complex64 _ _ _ _ inferInstance r m n shape
      xs xmap ys ymap = Complex64.tensorDot xs xmap ys ymap := by
  with_reducible_and_instances rfl

end NumLean
