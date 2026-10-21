module

public import NumLean.Data.Scalars.Complex32.HasFlatRepr
public import NumLean.Data.Scalars.Complex32.Algebra
public import NumLean.Data.Tensor.Algebra.Ops

@[expose] public section

/-! # The real action on `Complex32` tensors

`SMul Float32`, `Axpy Float32` and `Inner Float32` on every tensor stored in `Buffer Complex32`,
generic in the element type `X` and the index type `I` (rule 2). They are `Buffer` loops over the
`nI * nX` complex elements, with no C kernel: `Buffer.mapInPlace` for the scaling,
`Buffer.zipWithInPlace` for the axpy (both in place when the destination is exclusive), and a
`USize` count-up fold over `Buffer.uget` for the inner product. The scalar is a run-time argument
of the loops.

NumLean states no laws about floating-point arithmetic (design rule 9), so there are none here;
the agreement with the route through the complex scalar is checked on finite data in
`Tests/RealOnComplexEval.lean`. -/

namespace NumLean.Tensor

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex32)] [HasFlatRepr X (Buffer Complex32) nX] [IndexType I nI]

/-- The storage of a tensor holds `nI * nX` complex elements. -/
theorem size_data_complex32 (x : Tensor X I) : x.data.size = nI * nX := x.size_data

/-- `a` times both components of every complex element. -/
def realScal32 (a : Float32) (x : Tensor X I) : Tensor X I :=
  { data := Buffer.mapInPlace (fun z : Complex32 => ⟨a * z.re, a * z.im⟩) x.data
    size_data := (Buffer.size_mapInPlace ..).trans x.size_data_complex32 }

/-- `y + a • x` componentwise, written at the bytes of `y`. -/
def realAxpy32 (a : Float32) (x y : Tensor X I) : Tensor X I :=
  { data := Buffer.zipWithInPlace (fun (v w : Complex32) => ⟨v.re + a * w.re, v.im + a * w.im⟩)
      y.data x.data (x.size_data_complex32.trans y.size_data_complex32.symm)
    size_data := (Buffer.size_zipWithInPlace ..).trans y.size_data_complex32 }

/-- The partial sums of `realDot32`: `acc + ∑ₖ<n re xₖ * re yₖ + im xₖ * im yₖ`, added one element
at a time in index order. The counter is a `USize` and elements are read with `Buffer.uget`; the
bound `i.toNat < n` holds because the arrays are smaller than `USize.size` at run time. -/
@[specialize] unsafe def realDot32Loop (x y : Buffer Complex32) (n i : USize) (acc : Float32) :
    Float32 :=
  if i < n then
    let a := x.uget i lcProof
    let b := y.uget i lcProof
    realDot32Loop x y n (i + 1) (acc + (a.re * b.re + a.im * b.im))
  else acc

/-- Run-time body of `realDot32`, attached with `@[implemented_by]`: `realDot32Loop` over the
`nI * nX` complex elements with a `USize` counter. Sound because arrays have fewer than
`USize.size` elements, so `(nI * nX).toUSize` does not wrap, and the loop reads below it
(the `lcProof` bounds of `Buffer.uget`). -/
unsafe def realDot32Impl (x y : Tensor X I) : Float32 :=
  realDot32Loop x.data y.data (nI * nX).toUSize 0 0

/-- `∑ₖ re xₖ * re yₖ + im xₖ * im yₖ`, accumulated element by element in index order from `0`. -/
@[implemented_by realDot32Impl]
def realDot32 (x y : Tensor X I) : Float32 :=
  Fin.foldl (nI * nX) (fun acc k =>
    let a := x.data.get k.1 (by rw [x.size_data_complex32]; exact k.2)
    let b := y.data.get k.1 (by rw [y.size_data_complex32]; exact k.2)
    acc + (a.re * b.re + a.im * b.im)) 0

/-- `r • x` scales every real component of the interleaved data by `r`. -/
instance instSMulFloat32Complex32Tensor : SMul Float32 (Tensor X I) :=
  ⟨realScal32⟩

/-- `axpy a x y = y + a • x`; like `Tensor.instAxpy` it mutates `y` when it can. -/
instance instAxpyFloat32Complex32Tensor : Axpy Float32 (Tensor X I) :=
  ⟨realAxpy32⟩

/-- The real part of the sesquilinear complex `dot`: `∑ re x * re y + im x * im y`. -/
instance instInnerFloat32Complex32Tensor : Inner Float32 (Tensor X I) :=
  ⟨realDot32⟩

end NumLean.Tensor

namespace NumLean

open Tensor

-- the whole stack on `Complex32^[3]`
example (x y : Tensor Complex32 (Fin 3)) (z : Complex32) (a : Float32) : Tensor Complex32 (Fin 3) :=
  (x + y) + z • x + a • y + Axpy.axpy a x y

example (x y : Tensor Complex32 (Fin 3)) : Float32 := inner Float32 x y

end NumLean
