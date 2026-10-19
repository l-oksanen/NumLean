module

public import NumLean.Data.Scalars.Complex64.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Tensor.Algebra.Ops

@[expose] public section

/-! # The real action on `Complex64` tensors

`SMul Float`, `Axpy Float` and `Inner Float` on every tensor whose storage is `Complex64Vector`,
generic in the element type `X` and the index type `I` (rule 2).  They run the native kernels
`Complex64Vector.realScal/realAxpy/realDot` over the interleaved `re, im` data.

NumLean states no laws about floating-point arithmetic (design rule 9), so there are none here; the
agreement with the route through the complex scalar is checked on finite data in
`Tests/RealOnComplexEval.lean`. -/

namespace NumLean.Tensor

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X Complex64Vector] [HasFlatRepr X Complex64Vector nX] [IndexType I nI]

/-- `r • x` scales every real component of the interleaved data by `r`. -/
instance instSMulFloatComplex64 : SMul Float (Tensor X I) :=
  ⟨fun r x => { data := Complex64Vector.realScal r x.data }⟩

/-- `axpy a x y = y + a • x`; like `Tensor.instAxpy` it mutates `y` when it can. -/
instance instAxpyFloatComplex64 : Axpy Float (Tensor X I) :=
  ⟨fun a x y => { data := Complex64Vector.realAxpy a x.data y.data }⟩

/-- The real part of the sesquilinear complex `dot`: `∑ re x * re y + im x * im y`. -/
instance instInnerFloatComplex64 : Inner Float (Tensor X I) :=
  ⟨fun x y => Complex64Vector.realDot x.data y.data⟩

end NumLean.Tensor
