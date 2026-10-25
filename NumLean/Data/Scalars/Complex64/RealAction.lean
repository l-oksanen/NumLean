module

public import NumLean.Data.Scalars.Complex64.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Tensor.Algebra.Ops

@[expose] public section

/-! # The real action on `Complex64` tensors

`SMul Float64`, `Axpy Float64` and `Inner Float64` on every tensor stored in `Buffer Complex64`, generic
in the element type `X` and the index type `I` (rule 2). Logically they are `Buffer` loops over the
`nI * nX` complex elements (`mapInPlace`, `zipWithInPlace`, a fold); at run time they are the native
kernels `Native.realScal/realAxpy/realDot` over the interleaved `re, im` data, called inline with
the element count taken from the byte size of the storage (`elemCount`).

These operations have no rounding law yet (the rounding laws of `Complex64` are
`LawfulRoundingRCOps` in `Complex64/Rounding.lean` for the scalar and
`LawfulRoundingComplexTensorRingOps` in `Complex64/TensorRounding.lean` for the tensor ring
operations); the agreement with the route through the complex scalar is checked on finite data in
`Tests/RealOnComplexEval.lean`. -/

namespace NumLean.Tensor

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- `d` as a tensor, trusting that it holds `nI * nX` elements (the native kernels keep the size).
A separate function, so the size proof does not mention `unsafe` code.
The caller must supply `nI * nX` complex elements: the native kernels keep the size, which is
trusted through `lcProof`. -/
@[inline] unsafe def ofBytesUnchecked (bs : ByteArray) : Tensor X I :=
  { data := Buffer.ofByteArray bs, size_data := lcProof }

/-- The number of complex elements of the bytes `bs` of a tensor's storage: `bs.size / 16`, which
is `Buffer.size` (trailing bytes are dropped by the division), i.e. `nI * nX`. Computed in `USize`
(a load and a shift), so a call does no `Nat` arithmetic.
Sound because the byte size is below `USize.size`, so the quotient is exact; it equals `nI * nX`
for the storage of a tensor. -/
@[inline] unsafe def elemCount (bs : ByteArray) : USize :=
  bs.usize / ByteRepr.nUSize (X := Complex64)

/-- Run-time body of `realScal`, attached with `@[implemented_by]`: the native kernel
`Complex64.Native.realScal` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`,
no copy), with the element count `elemCount` of the byte size. Trusts that the kernel keeps
the size and layout, so the result is `ofBytesUnchecked`. The kernel only computes on the
decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray` does not
reach the logic. -/
@[inline] unsafe def realScalNative (a : Float64) (x : Tensor X I) : Tensor X I :=
  let bs := Buffer.unsafeToByteArray x.data
  ofBytesUnchecked (Complex64.Native.realScal a (elemCount bs) bs)

/-- Run-time body of `realAxpy`, attached with `@[implemented_by]`: the native kernel
`Complex64.Native.realAxpy` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`,
no copy), with the element count `elemCount` of the byte size. Trusts that the kernel keeps
the size and layout of `y`, so the result is `ofBytesUnchecked`. The kernel only computes on
the decoded `re`/`im` values, so the NaN-payload caveat of `Buffer.unsafeToByteArray` does
not reach the logic. -/
@[inline] unsafe def realAxpyNative (a : Float64) (x y : Tensor X I) : Tensor X I :=
  let bs := Buffer.unsafeToByteArray y.data
  ofBytesUnchecked (Complex64.Native.realAxpy a (elemCount bs) (Buffer.unsafeToByteArray x.data) bs)

/-- Run-time body of `realDot`, attached with `@[implemented_by]`: the native kernel
`Complex64.Native.realDot` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`, no
copy), with the element count `elemCount` of the byte size. The result is a `Float64`. The
kernel only computes on the decoded `re`/`im` values, so the NaN-payload caveat of
`Buffer.unsafeToByteArray` does not reach the logic. -/
@[inline] unsafe def realDotNative (x y : Tensor X I) : Float64 :=
  let bs := Buffer.unsafeToByteArray x.data
  Complex64.Native.realDot (elemCount bs) bs (Buffer.unsafeToByteArray y.data)

/-- The storage of a tensor holds `nI * nX` complex elements. -/
theorem size_data_complex64 (x : Tensor X I) : x.data.size = nI * nX := x.size_data

/-- `a` times both components of every complex element. -/
@[implemented_by realScalNative]
def realScal (a : Float64) (x : Tensor X I) : Tensor X I :=
  { data := Buffer.mapInPlace (fun z : Complex64 => ⟨a * z.re, a * z.im⟩) x.data
    size_data := (Buffer.size_mapInPlace ..).trans x.size_data_complex64 }

/-- `y + a • x` componentwise, written at the bytes of `y`. -/
@[implemented_by realAxpyNative]
def realAxpy (a : Float64) (x y : Tensor X I) : Tensor X I :=
  { data := Buffer.zipWithInPlace (fun (v w : Complex64) => ⟨v.re + a * w.re, v.im + a * w.im⟩)
      y.data x.data (x.size_data_complex64.trans y.size_data_complex64.symm)
    size_data := (Buffer.size_zipWithInPlace ..).trans y.size_data_complex64 }

/-- `∑ₖ re xₖ * re yₖ + im xₖ * im yₖ` over the interleaved components `re₀, im₀, re₁, …`, summed
in the four lanes of the native kernel: lane `j` takes the components `k ≡ j (mod 4)` in index
order, and the result is `(l₀ + l₁) + (l₂ + l₃)`. Element `i` puts its `re` product in lane `0`
(`i` even) or `2` (`i` odd) and its `im` product in lane `1` or `3`. -/
@[implemented_by realDotNative]
def realDot (x y : Tensor X I) : Float64 :=
  let lanes := Fin.foldl (nI * nX) (fun (l : Float64 × Float64 × Float64 × Float64) k =>
      let a := x.data.get k.1 (by rw [x.size_data_complex64]; exact k.2)
      let b := y.data.get k.1 (by rw [y.size_data_complex64]; exact k.2)
      if k.1 % 2 = 0 then (l.1 + a.re * b.re, l.2.1 + a.im * b.im, l.2.2.1, l.2.2.2)
      else (l.1, l.2.1, l.2.2.1 + a.re * b.re, l.2.2.2 + a.im * b.im))
    (0.0, 0.0, 0.0, 0.0)
  (lanes.1 + lanes.2.1) + (lanes.2.2.1 + lanes.2.2.2)

/-- `r • x` scales every real component of the interleaved data by `r`. -/
instance instSMulFloatComplex64 : SMul Float64 (Tensor X I) :=
  ⟨realScal⟩

/-- `axpy a x y = y + a • x`; like `Tensor.instAxpy` it mutates `y` when it can. -/
instance instAxpyFloatComplex64 : Axpy Float64 (Tensor X I) :=
  ⟨realAxpy⟩

/-- The real part of the sesquilinear complex `dot`: `∑ re x * re y + im x * im y`. -/
instance instInnerFloatComplex64 : Inner Float64 (Tensor X I) :=
  ⟨realDot⟩

end NumLean.Tensor
