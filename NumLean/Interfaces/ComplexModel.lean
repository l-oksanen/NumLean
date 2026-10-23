module

public import NumLean.Interfaces.RealModel
public import NumLean.Data.Tensor.Notation

@[expose] public section

namespace NumLean

/-- The complex-like scalar `K` over the real scalar `R` with its tensor storage `Ks`: the
complex counterpart of `RealModelOps R Rs`. It bundles the scalar operations `RCOps R K`, the
unsized `ArrayType` storage `Ks` of `K`, which is also the default storage of `K`
(`HasDefaultFlatRepr K Ks`, so that `K^[m, n]` can be stated), and the data-moving and algebraic
tensor operations on it, including `Axpy K K`.

The real scalar's model `RealModelOps R Rs` is an instance argument and not a parent, so `R`'s
arithmetic (`FieldOps R`, the argument of `RCOps R K`) has the single path
`RealModelOps.toROps → ROps.toFieldOps`. `R` is an `outParam` as in `RCOps`, so that a call site
that only knows `K` infers `R`; `Rs` is implicit, as it is determined by `R`. -/
class ComplexModelOps (R : outParam Type) {Rs : outParam Type} [RealModelOps R Rs]
    (K : Type) (Ks : outParam Type) extends
  RCOps R K,
  -- lawful data structure operations
  ArrayType Ks K,
  HasDefaultFlatRepr K Ks,
  TensorType Ks,
  TensorRingOps Ks K,
  Axpy K K

/-- The laws of `ComplexModelOps` that floats break, mirroring `LawfulRealModelOps`. -/
class LawfulComplexModelOps {R : outParam Type} {Rs : outParam Type} [RealModelOps R Rs]
    (K : Type) {Ks : outParam Type} [ComplexModelOps R K Ks] [ToReal R] : Prop extends
    LawfulRCOps K,
    LawfulTensorRingOps Ks K

section Examples

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]

example (m n : Nat) : Type := K^[m, n]

example (n : Nat) : Axpy K (K^[n]) := inferInstance

end Examples

end NumLean
