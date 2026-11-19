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
public import NumLean.Scalar.Float64Storage
public import NumLean.Scalar.Float64
public import NumLean.Interface.Host.Internal.BufferTensorKernel
public import NumLean.Scalar.Float32Storage
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Real
public import NumLean.Scalar.RealStorage
public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.Complex64.TensorAlgebra
public import NumLean.Scalar.Complex64Storage
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex32Storage
public import NumLean.Scalar.Complex32

/-!
# Scalar model bundles

Tier 1. `RealModelOps R Rs` bundles a real scalar `R` with its tensor storage `Rs`: the scalar
operations `ROps`, the unsized `ArrayType` storage, the tensor ring and kernel operations and
`Axpy`. `ComplexModelOps R K Ks` is the complex counterpart over the real model: `RCOps R K`, the
storage `Ks` of `K`, the tensor operations and the complex kernels. `LawfulRealModelOps` and
`LawfulComplexModelOps` carry the laws that floats break.
The instances for `Float64`, `Float32`, `ℝ` (real) and `Complex64`, `Complex32`, `ℂ` (complex) are declared
at the end of this file; the default storages they use are in `Scalar/XStorage.lean`.

The model bundles fill their fields from existing instances and never write an operation again:
`RealModelOps.toAxpy := inferInstance` (so `Axpy R R` holds for every `[RealModelOps R Rs]`), and the `smul`
field of `RCOps` takes the `SMul` instance of the scalar.

Code that stores complex scalars in tensors (a Hessenberg matrix `K^[k + 1, k]`, the Givens rotations of
GMRES) takes the complex model next to the real one,
`{R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]`, after which `K^[m, n]` needs no
further storage binders. `ComplexModelOps` extends `RCOps R K`, `ArrayType Ks K`,
`HasDefaultFlatRepr K Ks`, `TensorType Ks`, `TensorRingOps Ks K`, `ComplexTensorKernelOps Ks K` and
`Axpy K K`. `RealModelOps R Rs` is an instance argument and not a parent, so there is no diamond and
`FieldOps R` has a single path; `R`, `Rs` and `Ks` are `outParam`s, so a call site that knows `K` infers
them. Instances: `Complex64` (storage `Buffer Complex64`), `Complex32` (`Buffer Complex32`) and `ℂ`
(`Array ℂ`, `instComplexModelOpsComplex`); `LawfulComplexModelOps` mirrors `LawfulRealModelOps` and has an
instance at `ℂ`. Tests: `Tests/Scalar/ComplexModel.lean`; `Tests/Scalar/ComplexModelDiamonds.lean` checks
the parent projections against the standalone instances and elaborates the generic signatures under a low
instance-search heartbeat limit.

There is **no real-case instance** `ComplexModelOps R R Rs`. It slows down and reroutes the existing
real-scalar instance search (the new parent projections are tried before `RealModelOps.toX`), for a feature
the model-per-scalar split does not need. So code generic in `K` needs a separate `[RealModelOps R Rs]`
version for a real `K`.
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

/-! ## The instances -/

/-! ### Float64 -/

namespace NumLean

instance : RealModelOps Float64 (Buffer Float64) where
  toAxpy := inferInstance

end NumLean

/-! ### Float32 -/

namespace NumLean

instance : RealModelOps Float32 (Buffer Float32) where
  toAxpy := inferInstance

end NumLean

/-! ### Real -/

namespace NumLean

/-- `ℝ` as a NumLean real model, with `Array ℝ` as the storage. All fields inferred (the generic
`TensorType` and `TensorRingOps` instances of `ArrayType`), `axpy` from `instAxpyReal`. -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Array ℝ) where
  toAxpy := inferInstance

noncomputable instance instLawfulRealModelOpsReal : LawfulRealModelOps ℝ := {}

/-- `ℂ` over `ℝ`, with `Array ℂ` as the storage. All fields inferred, `axpy` from `Axpy ℂ ℂ`. -/
noncomputable instance instComplexModelOpsComplex : ComplexModelOps ℝ ℂ (Array ℂ) where
  toAxpy := inferInstance

noncomputable instance instLawfulComplexModelOpsComplex : LawfulComplexModelOps ℂ := {}

end NumLean

/-! ### Complex64 -/

namespace NumLean

/-- `Complex64` over `Float64`, stored in `Buffer Complex64`. All fields are the standalone instances;
`TensorRingOps` is the one with the native `dot`/`gemv`/`gemm`
(`instTensorRingOpsBufferComplex64`). -/
instance : ComplexModelOps Float64 Complex64 (Buffer Complex64) where

end NumLean

/-! ### Complex32 -/

namespace NumLean

/-- `Complex32` over `Float32`, stored in `Buffer Complex32`. All fields are the standalone
instances. -/
instance : ComplexModelOps Float32 Complex32 (Buffer Complex32) where

end NumLean
