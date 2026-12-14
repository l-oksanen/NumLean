/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Module
public import NumLean.Algebra.Normed
public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Scalar.Bridge.RCLike
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array
public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.TensorType
public import NumLean.SmallTensor.Scalars
public import NumLean.Scalar.ROps
public import NumLean.Scalar.Float64.Storage
public import NumLean.Scalar.Float64
public import NumLean.Interface.Host.BufferTensorKernel
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Interface.Host.TensorKernel
public import NumLean.Interface.Host.TensorType
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Host.Float
public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Platform
public import NumLean.Storage.HostScalar

/-!
# Scalar model bundles

Tier 1. `RealModelOps R Rs` bundles a real scalar `R` with its tensor storage `Rs`: the scalar
operations `ROps`, the unsized `ArrayType` storage, the tensor ring operations, the element-wise kernels
`TensorKernelOps` and `Axpy`.
`ComplexModelOps R K Ks` is the complex counterpart over the real model: `RCOps R K`, the storage
`Ks` of `K` and the tensor operations. `LawfulRealModelOps` and `LawfulComplexModelOps` carry the
laws that floats break.

**The element-wise kernels of a real scalar are in the model** (`TensorKernelOps Rs R`, a parent;
`LawfulTensorKernelOps Rs R` a parent of `LawfulRealModelOps`). Code generic in the scalar,
`{R Rs : Type} [RealModelOps R Rs]`, maps, zips and reduces with no binder of its own, and at the host scalars
it reaches compiled code: the instances at `Buffer Float32` and `Buffer Float64` (`Kernel/Host/MapAuto.lean`)
run the kernel of the tree by the JIT (`Kernel/Host/Jit/Map.lean`). **The certificate of a host scalar is in the model
too** (`HasHostScalar R Rs`, a parent, `Storage/HostScalar.lean`): from it the host's `KernelOps` of generic code
(`Kernel/Host/Jit/KernelOps.lean`) runs every kernel launch (`Tensor.ofFnK`, `ElemKernel.run`) by compiled code.
The kernel launches of a declaration generic in the scalar (not its `Tensor.map`) are also compiled with the package
at the scalars of `@[jit_precompile Float32, Float64]` (`Kernel/Host/Jit/Precompile.lean`). The instances:
`Array K` (`Interface/Host/TensorKernel.lean`, at `ℝ`), `Buffer Float32`, `Buffer Float64`. **The complex
kernels are not in the complex model** (`ComplexTensorKernelOps`): code that wants them takes
`[ComplexTensorKernelOps Ks K]` as an instance argument of its own (`docs/design/host-jit.md` says what the JIT does
not serve yet for them).
The instances for `ℝ` (real) and `ℂ` (complex) are declared at the end of this file; the instances for
`Float64`, `Float32` (real) and `Complex64`, `Complex32` (complex) are in `Kernel/Host/Model.lean`, which is
above the kernel language in the import order, because their tensor algebra is the dispatch between the generic
loops and the compiled kernels (`Kernel/Host/Auto.lean`, `Kernel/Host/Complex/Auto.lean`). The default storages
they use are in `Scalar/X/Storage.lean`.

The model bundles fill their fields from existing instances and never write an operation again:
`RealModelOps.toAxpy := inferInstance` (so `Axpy R R` holds for every `[RealModelOps R Rs]`), and the `smul`
field of `RCOps` takes the `SMul` instance of the scalar.

Code that stores complex scalars in tensors (a Hessenberg matrix `K^[k + 1, k]`, the Givens rotations of
GMRES) takes the complex model next to the real one,
`{R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]`, after which `K^[m, n]` needs no
further storage binders. `ComplexModelOps` extends `RCOps R K`, `ArrayType Ks K`,
`HasDefaultFlatRepr K Ks`, `TensorType Ks`, `TensorRingOps Ks K` and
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
`Tensor R I` can be stated), and the data-moving, algebraic and element-wise tensor operations on it.
The platform of `R` (`HasPlatform R`, `Scalar/Platform.lean`) is a parent, so that code generic in the
model selects by platform with `Platform.select R` and no binder of its own. -/
class RealModelOps (R : Type) (Rs : outParam Type) extends
  HasPlatform R,
  ROps R,
  -- lawful data structure operations
  ArrayType Rs R,
  HasDefaultFlatRepr R Rs,
  HasHostScalar R Rs,
  TensorType Rs,
  TensorRingOps Rs R,
  TensorKernelOps Rs R,
  Axpy R R where
  /-- The family of the small tensors of `R` (`SmallTensorOps R SmallRep`): what the kernels of the kernel language
  take as values (`Tensor.ofFnK`, `ElemKernel.run`, `KernelOps R`), so that code generic in the scalar launches them
  with no binder beyond the model. -/
  SmallRep : {r : Tensor.Rank} → Tensor.Shape r → Type
  /-- The small tensors of `R`: the scalar's own instance (`instSmallTensorOpsFloat64`, `instSmallTensorOpsReal`). -/
  toSmallTensorOps : SmallTensorOps R SmallRep

-- the small tensors of a model, at low priority: at a concrete scalar its own instance is found first, and it is
-- the same one (`Tests/Algebra/VectorSpaceDiamonds.lean`)
attribute [instance_reducible, instance low] RealModelOps.toSmallTensorOps

class LawfulRealModelOps (R : Type) {Rs : outParam Type}
    [RealModelOps R Rs] [ToReal R] : Prop extends
    LawfulROps R,
    LawfulTensorRingOps Rs R,
    LawfulTensorKernelOps Rs R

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
    LawfulTensorRingOps Ks K

end NumLean

/-! ## The instances -/

/-! ### Real -/

namespace NumLean

/-- `ℝ` as a NumLean real model, with `Array ℝ` as the storage. All fields inferred (the generic
`TensorType` and `TensorRingOps` instances of `ArrayType`), `axpy` from `instAxpyReal`. -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Array ℝ) where
  toAxpy := inferInstance
  SmallRep := fun s => FinHTuple s → ℝ
  toSmallTensorOps := SmallTensor.instSmallTensorOpsReal

noncomputable instance instLawfulRealModelOpsReal : LawfulRealModelOps ℝ := {}

/-- `ℂ` over `ℝ`, with `Array ℂ` as the storage. All fields inferred, `axpy` from `Axpy ℂ ℂ`. -/
noncomputable instance instComplexModelOpsComplex : ComplexModelOps ℝ ℂ (Array ℂ) where
  toAxpy := inferInstance

noncomputable instance instLawfulComplexModelOpsComplex : LawfulComplexModelOps ℂ := {}

end NumLean
