module

public import NumLean.Scalar.Internal.Complex64.HasFlatRepr
public import NumLean.Scalar.Internal.Complex64.Algebra
public import NumLean.Interface.Host.Internal.Complex64.NativeKernels
public import NumLean.Tensor.Internal.RealAction

/-! # The native real action on `Complex64` tensors

The generic real action of `Tensor/Internal/RealAction.lean` (`Tensor.realScal`, `realAxpy`,
`realInner`) at `Buffer Complex64`, run by the native kernels `Native.realScal/realAxpy/realDot`
over the interleaved `re, im` data. `Complex64.realScal`, `realAxpy` and `realInner` have the
generic definitions as logical bodies and the kernels as `@[implemented_by]` bodies, called inline
with the element count taken from the byte size of the storage (`elemCount`). The instances
`Tensor.instSMulRealComplex64`, `instAxpyRealComplex64` and `instInnerRealComplex64` (default
priority) are chosen over the low-priority generic ones, to which they are definitionally equal. -/

@[expose] public section

namespace NumLean
namespace Complex64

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
`Native.realScal` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`, no copy), with
the element count `elemCount` of the byte size. Trusts that the kernel keeps the size and layout,
so the result is `ofBytesUnchecked`. The kernel only computes on the decoded `re`/`im` values, so
the NaN-payload caveat of `Buffer.unsafeToByteArray` does not reach the logic. -/
@[inline] unsafe def realScalNative (a : Float64) (x : Tensor X I) : Tensor X I :=
  let bs := Buffer.unsafeToByteArray x.data
  ofBytesUnchecked (Native.realScal a (elemCount bs) bs)

/-- Run-time body of `realAxpy`, attached with `@[implemented_by]`: the native kernel
`Native.realAxpy` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`, no copy), with
the element count `elemCount` of the byte size. Trusts that the kernel keeps the size and layout
of `y`, so the result is `ofBytesUnchecked`. The kernel only computes on the decoded `re`/`im`
values, so the NaN-payload caveat of `Buffer.unsafeToByteArray` does not reach the logic. -/
@[inline] unsafe def realAxpyNative (a : Float64) (x y : Tensor X I) : Tensor X I :=
  let bs := Buffer.unsafeToByteArray y.data
  ofBytesUnchecked (Native.realAxpy a (elemCount bs) (Buffer.unsafeToByteArray x.data) bs)

/-- Run-time body of `realInner`, attached with `@[implemented_by]`: the native kernel
`Native.realDot` on the interleaved `re, im` bytes (`Buffer.unsafeToByteArray`, no copy), with the
element count `elemCount` of the byte size. The kernel sums in the four lanes of the logical body.
The result is a `Float64`. The kernel only computes on the decoded `re`/`im` values, so the
NaN-payload caveat of `Buffer.unsafeToByteArray` does not reach the logic. -/
@[inline] unsafe def realInnerNative (x y : Tensor X I) : Float64 :=
  let bs := Buffer.unsafeToByteArray x.data
  Native.realDot (elemCount bs) bs (Buffer.unsafeToByteArray y.data)

/-- `Tensor.realScal` at `Buffer Complex64`, run natively. -/
@[implemented_by realScalNative]
def realScal (a : Float64) (x : Tensor X I) : Tensor X I :=
  Tensor.realScal a x

/-- `Tensor.realAxpy` at `Buffer Complex64`, run natively. -/
@[implemented_by realAxpyNative]
def realAxpy (a : Float64) (x y : Tensor X I) : Tensor X I :=
  Tensor.realAxpy a x y

/-- `Tensor.realInner` at `Buffer Complex64`, run natively. -/
@[implemented_by realInnerNative]
def realInner (x y : Tensor X I) : Float64 :=
  Tensor.realInner x y

end Complex64

namespace Tensor

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- `Tensor.instSMulReal` at `Buffer Complex64`, run natively. -/
instance instSMulRealComplex64 : SMul Float64 (Tensor X I) :=
  ⟨Complex64.realScal⟩

/-- `Tensor.instAxpyReal` at `Buffer Complex64`, run natively; it mutates `y` when it can. -/
instance instAxpyRealComplex64 : Axpy Float64 (Tensor X I) :=
  ⟨Complex64.realAxpy⟩

/-- `Tensor.instInnerReal` at `Buffer Complex64`, run natively. -/
instance instInnerRealComplex64 : Inner Float64 (Tensor X I) :=
  ⟨Complex64.realInner⟩

end Tensor

end NumLean
