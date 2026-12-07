/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.CsimpSwaps
public import NumLean.Kernel.Host.MapAuto
public import NumLean.Scalar.Model

/-!
# The scalar models of the float scalars

The instances of `RealModelOps` and `ComplexModelOps` (`Scalar/Model.lean`) for the machine scalars:

* `RealModelOps Float64 (Buffer Float64)` and `RealModelOps Float32 (Buffer Float32)`;
* `ComplexModelOps Float64 Complex64 (Buffer Complex64)` and `ComplexModelOps Float32 Complex32 (Buffer Complex32)`.

Every field is the standalone instance. **The tensor algebra of `Float64` and `Float32`** (the parent
`TensorRingOps`) is `KernelLang.Host.tensorRingOpsAuto64` and `tensorRingOpsAuto32` (`Kernel/Host/Auto.lean`,
where the two are made instances): NumLean's generic loops for small operands and for the layouts that the
compiled kernels serve badly, the compiled kernels otherwise (under the interpreter of Lean too, `#eval`). On
floats the tensor algebra promises the rounding laws only (`LawfulRoundingTensorRingOps`, the instances in
`Rounding/Instances.lean`), not the bits of a result. This is why the file is above the kernel language in the
import order (`import NumLean.Scalar` does not build the kernel language; a module that needs the models of the
float scalars imports this file).

**The tensor algebra of `Complex64` and `Complex32`** is, for the logic, the generic instance under a name
(`Interface/Host/Float.lean`), and its code is the dispatch of the host (`Kernel/Host/CsimpSwaps.lean`, imported here so
that the model instances below are compiled with it).

`Tests/Scalar/FloatTensorRingOpsDiamonds.lean` checks that the parent of the model, the instance and the
structure of the rounding instance are one structure. There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- `Float64` stored in `Buffer Float64`. The tensor algebra is the instance of `Kernel/Host/Auto.lean`. -/
instance : RealModelOps Float64 (Buffer Float64) where
  toAxpy := inferInstance
  SmallRep := @SmallTensor.Float64.Rep
  toSmallTensorOps := SmallTensor.instSmallTensorOpsFloat64

/-- `Float32` stored in `Buffer Float32`. The tensor algebra is the instance of `Kernel/Host/Auto.lean`. -/
instance : RealModelOps Float32 (Buffer Float32) where
  toAxpy := inferInstance
  SmallRep := @SmallTensor.Float32.Rep
  toSmallTensorOps := SmallTensor.instSmallTensorOpsFloat32

/-- `Complex64` over `Float64`, stored in `Buffer Complex64`. All fields are the standalone instances. -/
instance : ComplexModelOps Float64 Complex64 (Buffer Complex64) where

/-- `Complex32` over `Float32`, stored in `Buffer Complex32`. All fields are the standalone instances. -/
instance : ComplexModelOps Float32 Complex32 (Buffer Complex32) where

end NumLean
