module

public import NumLean.Algebra.Module
public import NumLean.Algebra.Normed
public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Scalar.Bridge.RCLike
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Internal.Array
public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.TensorType
public import NumLean.Scalar.ROps

/-!
# Scalar model bundles

Tier 1. `RealModelOps R Rs` bundles a real scalar `R` with its tensor storage `Rs`: the scalar
operations `ROps`, the unsized `ArrayType` storage, the tensor ring and kernel operations and
`Axpy`. `ComplexModelOps R K Ks` is the complex counterpart over the real model: `RCOps R K`, the
storage `Ks` of `K`, the tensor operations and the complex kernels. `LawfulRealModelOps` and
`LawfulComplexModelOps` carry the laws that floats break.
The instances are listed in `Scalar/{Float64,Float32,Complex64,Complex32,Real}.lean`.
-/

@[expose] public section

namespace NumLean

/-- The real scalar `R` with its tensor storage `Rs`: the unsized `ArrayType` storage, which is also
the default storage of `R` (`HasDefaultFlatRepr R Rs`, a parent so that `TensorType Rs` and
`Tensor R I` can be stated), and the data-moving and algebraic tensor operations on it. -/
class RealModelOps (R : Type) (Rs : outParam Type) extends
  ROps R,
  -- lawful data structure operations
  ArrayType Rs R,
  HasDefaultFlatRepr R Rs,
  TensorType Rs,
  TensorRingOps Rs R,
  TensorKernelOps Rs R,
  Axpy R R


class LawfulRealModelOps (R : Type) {Rs : outParam Type}
    [RealModelOps R Rs] [ToReal R] : Prop extends
    LawfulROps R,
    LawfulTensorRingOps Rs R,
    LawfulTensorKernelOps Rs R

/-- The complex-like scalar `K` over the real scalar `R` with its tensor storage `Ks`: the
complex counterpart of `RealModelOps R Rs`. It bundles the scalar operations `RCOps R K`, the
unsized `ArrayType` storage `Ks` of `K`, which is also the default storage of `K`
(`HasDefaultFlatRepr K Ks`, so that `K^[m, n]` can be stated), and the data-moving and algebraic
tensor operations on it, including `Axpy K K` and the element-wise kernels `ComplexTensorKernelOps`
(complex maps, and reductions with a real result).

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
  ComplexTensorKernelOps Ks K,
  Axpy K K where
  /-- The real embedding of a storage: element `i` is `make xs[i] 0` (imaginary parts zero). One
  pass, no fill. -/
  ofRealData (xs : Rs) : Ks :=
    ArrayType.ofFn (ArrayType.size xs) fun i => RCOps.make (ArrayType.get xs i.1 i.2) 0
  /-- The real parts of a storage: element `i` is `re zs[i]`. One pass, no fill. -/
  reData (zs : Ks) : Rs :=
    ArrayType.ofFn (ArrayType.size zs) fun i => RCOps.re (ArrayType.get zs i.1 i.2)
  /-- The imaginary parts of a storage: element `i` is `im zs[i]`. One pass, no fill. -/
  imData (zs : Ks) : Rs :=
    ArrayType.ofFn (ArrayType.size zs) fun i => RCOps.im (ArrayType.get zs i.1 i.2)
  size_ofRealData (xs : Rs) : ArrayType.size (ofRealData xs) = ArrayType.size xs := by
    intros; simp
  get_ofRealData (xs : Rs) (i : Nat) (h : i < ArrayType.size (ofRealData xs)) :
      ArrayType.get (ofRealData xs) i h =
        RCOps.make (ArrayType.get xs i (size_ofRealData xs ▸ h)) 0 := by
    intros; simp
  size_reData (zs : Ks) : ArrayType.size (reData zs) = ArrayType.size zs := by
    intros; simp
  get_reData (zs : Ks) (i : Nat) (h : i < ArrayType.size (reData zs)) :
      ArrayType.get (reData zs) i h = RCOps.re (ArrayType.get zs i (size_reData zs ▸ h)) := by
    intros; simp
  size_imData (zs : Ks) : ArrayType.size (imData zs) = ArrayType.size zs := by
    intros; simp
  get_imData (zs : Ks) (i : Nat) (h : i < ArrayType.size (imData zs)) :
      ArrayType.get (imData zs) i h = RCOps.im (ArrayType.get zs i (size_imData zs ▸ h)) := by
    intros; simp

attribute [simp] ComplexModelOps.size_ofRealData ComplexModelOps.get_ofRealData
  ComplexModelOps.size_reData ComplexModelOps.get_reData ComplexModelOps.size_imData
  ComplexModelOps.get_imData

/-- The laws of `ComplexModelOps` that floats break, mirroring `LawfulRealModelOps`. -/
class LawfulComplexModelOps {R : outParam Type} {Rs : outParam Type} [RealModelOps R Rs]
    (K : Type) {Ks : outParam Type} [ComplexModelOps R K Ks] [ToReal R] : Prop extends
    LawfulRCOps K,
    LawfulTensorRingOps Ks K,
    LawfulComplexTensorKernelOps Ks K

end NumLean
