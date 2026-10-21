module

public import NumLean.Data.Scalars.Complex64.HasFlatRepr
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Complex64.NativeKernels
public import NumLean.Data.ArrayType.Impl.TensorType

/-! # Native `Complex64` tensor kernels on `Buffer Complex64`

`dot`, `gemv` and `gemm` dispatch to the C kernels in `c/complex64_tensor_ops.c` (bound in
`Complex64.NativeKernels`). The data is passed as the buffers' `ByteArray`s
(`Buffer.unsafeToByteArray`, no copy) and the results are rebuilt with `Buffer.ofByteArray`; the
kernels keep the sizes, which the size proofs take on trust (`lcProof`). They accept the same
layouts as the generic loops (arbitrary ranks of every index group, offsets, arbitrary strides
including `0`) and evaluate in the order of the `Vector` specifications. -/

@[expose] public section

namespace NumLean
namespace Complex64

open Tensor

/-- Append the entries of an index tuple (shape or offset) in row-major axis order. -/
def pushIndex : {p : Rank} → Array Nat → HTuple Nat p → Array Nat
  | _, acc, .unit => acc
  | _, acc, .leaf n => acc.push n
  | _, acc, .prod x y => pushIndex (pushIndex acc x) y

/-- Append the strides of a layout into one-dimensional storage, in row-major axis order. -/
def pushStrides : {p : Rank} → Array Nat → HTuple (HTuple Nat .leaf) p → Array Nat
  | _, acc, .unit => acc
  | _, acc, .leaf s => acc.push s.toScalar
  | _, acc, .prod x y => pushStrides (pushStrides acc x) y

/-- Run-time body of `tensorDot`, attached with `@[implemented_by]`: it passes the `ByteArray`s
of the buffers (`Buffer.unsafeToByteArray`, no copy) to the C kernel `Native.dot` with a
descriptor of the shapes, offsets and strides. Trusts that the kernel keeps the size and
layout of the storage and reads only 16-byte `Complex64` elements inside the layouts, which
are in bounds by their types. The result is a scalar. The kernel only computes on the
decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray` does not
reach the logic. -/
unsafe def tensorDotNative {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m)) : Complex64 :=
  let desc := Array.emptyWithCapacity (3 + 3 * r.size) |>.push r.size
  let desc := pushIndex desc shape
  let desc := pushStrides (pushIndex desc xmap.offset) xmap.stride
  let desc := pushStrides (pushIndex desc ymap.offset) ymap.stride
  let z := Native.dot desc (Buffer.unsafeToByteArray xs.data) (Buffer.unsafeToByteArray ys.data)
  ⟨z.re, z.im⟩

/-- Run-time body of `tensorGemv`, attached with `@[implemented_by]`: it passes the `ByteArray`s
of the buffers (`Buffer.unsafeToByteArray`, no copy) to the C kernel `Native.gemv` with a
descriptor of the shapes, offsets and strides. Trusts that the kernel keeps the size and
layout of the storage and reads only 16-byte `Complex64` elements inside the layouts, which
are in bounds by their types. The result bytes are wrapped by `tensorOfData`
(`Buffer.ofByteArray`), which trusts that the size of `y` is kept. The kernel only computes
on the decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray`
does not reach the logic. -/
unsafe def tensorGemvNative {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Complex64 (Fin yn)) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Tensor Complex64 (Fin yn) :=
  let desc := Array.emptyWithCapacity (5 + 3 * (ra.size + rc.size)) |>.push ra.size |>.push rc.size
  let desc := pushIndex (pushIndex desc rows) cols
  let desc := pushStrides (pushIndex desc amap.offset) amap.stride
  let desc := pushStrides (pushIndex desc xmap.offset) xmap.stride
  let desc := pushStrides (pushIndex desc ymap.offset) ymap.stride
  ArrayType.tensorOfData (Buffer.ofByteArray (Native.gemv alpha.re alpha.im beta.re beta.im desc
    (Buffer.unsafeToByteArray A.data) (Buffer.unsafeToByteArray x.data)
    (Buffer.unsafeToByteArray y.data)))

/-- Run-time body of `tensorGemm`, attached with `@[implemented_by]`: it passes the `ByteArray`s
of the buffers (`Buffer.unsafeToByteArray`, no copy) to the C kernel `Native.gemm` with a
descriptor of the shapes, offsets and strides. Trusts that the kernel keeps the size and
layout of the storage and reads only 16-byte `Complex64` elements inside the layouts, which
are in bounds by their types. The result bytes are wrapped by `tensorOfData`
(`Buffer.ofByteArray`), which trusts that the size of `C` is kept. The kernel only computes
on the decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray`
does not reach the logic. -/
unsafe def tensorGemmNative {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor Complex64 (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Tensor Complex64 (Fin cn) :=
  let desc := Array.emptyWithCapacity (6 + 3 * (ri.size + rj.size + rk.size))
    |>.push ri.size |>.push rj.size |>.push rk.size
  let desc := pushIndex (pushIndex (pushIndex desc is) js) ks
  let desc := pushStrides (pushIndex desc amap.offset) amap.stride
  let desc := pushStrides (pushIndex desc bmap.offset) bmap.stride
  let desc := pushStrides (pushIndex desc cmap.offset) cmap.stride
  ArrayType.tensorOfData (Buffer.ofByteArray (Native.gemm alpha.re alpha.im beta.re beta.im desc
    (Buffer.unsafeToByteArray A.data) (Buffer.unsafeToByteArray B.data)
    (Buffer.unsafeToByteArray C.data)))

end Complex64
end NumLean
