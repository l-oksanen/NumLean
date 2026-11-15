module

public import NumLean.Scalar.Internal.Complex64.HasFlatRepr
public import NumLean.Scalar.Internal.Complex64.Algebra
public import NumLean.Interface.Host.Internal.Complex64.NativeKernels
public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Storage.Internal.Native

/-! # Native `Complex64` tensor kernels on `Buffer Complex64`

`dot`, `gemv` and `gemm`, and the fresh-output `gemvNew` and `gemmNew` (on a privately allocated
uninitialised buffer, `hasBeta := false`), dispatch to the C kernels in `c/complex64_tensor_ops.c` (bound in
`Complex64.NativeKernels`). The data is passed as the buffers' `ByteArray`s
(`Buffer.unsafeToByteArray`, no copy) and the results are rebuilt with `Buffer.ofByteArray`; the
kernels keep the sizes, which the size proofs take on trust (`lcProof`). They accept the same
layouts as the generic loops (arbitrary ranks of every index group, offsets, arbitrary strides
including `0`, a batch group for `gemm`), take the conjugation flags and `beta : Option Complex64`
(`none`: the destination is not read), and evaluate in the order of the `Vector` specifications. `gemv` and `gemvNew` share the descriptor
and the kernel call in `gemvNativeOn`, `gemm` and `gemmNew` in `gemmNativeOn`; the wrappers differ in
the destination and in `beta`. -/

@[expose] public section

namespace NumLean
namespace Complex64

open Tensor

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
  let desc := shape.pushTo desc
  let desc := xmap.pushTo desc
  let desc := ymap.pushTo desc
  let z := Native.dot desc (Buffer.unsafeToByteArray xs.data) (Buffer.unsafeToByteArray ys.data)
  ⟨z.re, z.im⟩

/-- The call of the C kernel `Native.gemv` shared by `tensorGemvNative` and `tensorGemvNewNative`,
on the destination bytes `yBytes` with the layout `ymap`: the descriptor (the ranks, the shapes of
`rows` and `cols`, then the layouts `amap`, `xmap`, `ymap`, `Layout.pushTo`) and the flags. `conjA`
is passed as is; `beta` becomes `hasBeta := beta.isSome` and the parts of `β` (`0` for `none`, which
the kernel ignores and does not read `y`). The result bytes are wrapped by `Buffer.ofByteArray`. The
kernel only computes on the decoded `re`/`im` values, so the NaN-payload caveat of
`Buffer.unsafeToByteArray` does not reach the logic. -/
unsafe def gemvNativeOn {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (yBytes : ByteArray) (ymap : Layout rows h(yn)) : Buffer Complex64 :=
  let desc := Array.emptyWithCapacity (5 + 3 * (ra.size + rc.size)) |>.push ra.size |>.push rc.size
  let desc := cols.pushTo (rows.pushTo desc)
  let desc := amap.pushTo desc
  let desc := xmap.pushTo desc
  let desc := ymap.pushTo desc
  let β := beta.getD ⟨0, 0⟩
  Buffer.ofByteArray (Native.gemv conjA beta.isSome alpha.re alpha.im β.re β.im desc
    (Buffer.unsafeToByteArray A.data) (Buffer.unsafeToByteArray x.data) yBytes)

/-- Run-time body of `tensorGemv`, attached with `@[implemented_by]`: `gemvNativeOn` on the bytes of
`y` (`Buffer.unsafeToByteArray`, no copy) with its layout `ymap`. Trusts that the kernel keeps the
size and layout of the storage and reads only 16-byte `Complex64` elements inside the layouts, which
are in bounds by their types. The result bytes are wrapped by `tensorOfData`, which trusts that the
size of `y` is kept. -/
unsafe def tensorGemvNative {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Complex64 (Fin yn)) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Tensor Complex64 (Fin yn) :=
  ArrayType.tensorOfData
    (gemvNativeOn conjA alpha beta A amap x xmap (Buffer.unsafeToByteArray y.data) ymap)

/-- The call of the C kernel `Native.gemm` shared by `tensorGemmNative` and `tensorGemmNewNative`,
on the destination bytes `cBytes` with the layout `cmap`: the descriptor (the ranks, the shapes `bs`,
`is`, `js`, `ks`, then the layouts `amap`, `bmap`, `cmap`, `Layout.pushTo`: offset, then the strides
in the order of the source, batch first) and the flags. `conjA`, `conjB` are passed as is; `beta`
becomes `hasBeta := beta.isSome` and the parts of `β` (`0` for `none`, which the kernel ignores and
does not read `C`). The result bytes are wrapped by `Buffer.ofByteArray`. The kernel only computes on
the decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray` does not reach
the logic. -/
unsafe def gemmNativeOn {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (cBytes : ByteArray) (cmap : Layout (.prod bs (.prod is js)) h(cn)) : Buffer Complex64 :=
  let desc := Array.emptyWithCapacity (7 + 4 * rb.size + 3 * (ri.size + rj.size + rk.size))
    |>.push rb.size |>.push ri.size |>.push rj.size |>.push rk.size
  let desc := ks.pushTo (js.pushTo (is.pushTo (bs.pushTo desc)))
  let desc := amap.pushTo desc
  let desc := bmap.pushTo desc
  let desc := cmap.pushTo desc
  let β := beta.getD ⟨0, 0⟩
  Buffer.ofByteArray (Native.gemm conjA conjB beta.isSome alpha.re alpha.im β.re β.im desc
    (Buffer.unsafeToByteArray A.data) (Buffer.unsafeToByteArray B.data) cBytes)

/-- Run-time body of `tensorGemm`, attached with `@[implemented_by]`: `gemmNativeOn` on the bytes of
`C` (`Buffer.unsafeToByteArray`, no copy) with its layout `cmap`. Trusts that the kernel keeps the
size and layout of the storage and reads only 16-byte `Complex64` elements inside the layouts, which
are in bounds by their types. The result bytes are wrapped by `tensorOfData`, which trusts that the
size of `C` is kept. -/
unsafe def tensorGemmNative {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64) (beta : Option Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor Complex64 (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (_hcmap : cmap.Injective) : Tensor Complex64 (Fin cn) :=
  ArrayType.tensorOfData
    (gemmNativeOn conjA conjB alpha beta A amap B bmap (Buffer.unsafeToByteArray C.data) cmap)

/-- Run-time body of `tensorGemvNew`, attached with `@[implemented_by]`: `gemvNativeOn` with
`beta = none` (`hasBeta := false`, the parts of `β` are `0`) on a privately allocated output of
`rows.numel` elements, `Bytes.allocUninit (rows.numel * 16)`, with the output layout
`rowMajorMap rows`. The result bytes are wrapped by `tensorOfData`.

Trusts, besides what `tensorGemvNative` trusts: with `hasBeta = 0` the kernel stores every entry of
the output layout (`ax_store`) and reads none (`update_store` does not read `y`), and the row-major
layout of `rows` covers all `rows.numel` elements, so no uninitialised byte is ever read and every
byte is written. An empty output is zero bytes. The fresh array is exclusive, so
`lean_sarray_ensure_exclusive` in the kernel does not copy. -/
unsafe def tensorGemvNewNative {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor Complex64 (Fin rows.numel) :=
  ArrayType.tensorOfData (gemvNativeOn conjA alpha none A amap x xmap
    (Bytes.allocUninit (rows.numel * 16)) (FinHTupleMap.rowMajorMap rows))

/-- Run-time body of `tensorGemmNew`, attached with `@[implemented_by]`: `gemmNativeOn` with
`beta = none` (`hasBeta := false`, the parts of `β` are `0`) on a privately allocated output of
`(bs.prod (is.prod js)).numel` elements, `Bytes.allocUninit (n * 16)`, with the output layout
`rowMajorMap (bs.prod (is.prod js))`. The result bytes are wrapped by `tensorOfData`.

Trusts, besides what `tensorGemmNative` trusts: with `hasBeta = 0` the kernel stores every entry of
the output layout (`ax_store`) and reads none (`update_store` does not read `C`), and the row-major
layout covers all `n` elements, so no uninitialised byte is ever read and every byte is written. An
empty output is zero bytes. The fresh array is exclusive, so `lean_sarray_ensure_exclusive` in the
kernel does not copy. -/
unsafe def tensorGemmNewNative {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor Complex64 (Fin (bs.prod (is.prod js)).numel) :=
  ArrayType.tensorOfData (gemmNativeOn conjA conjB alpha none A amap B bmap
    (Bytes.allocUninit ((bs.prod (is.prod js)).numel * 16))
    (FinHTupleMap.rowMajorMap (bs.prod (is.prod js))))

end Complex64
end NumLean
