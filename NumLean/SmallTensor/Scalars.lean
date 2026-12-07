/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Basic
public import NumLean.SmallTensor.Internal.Packed
public import NumLean.SmallTensor.Internal.Scalars.Float64
public import NumLean.SmallTensor.Internal.Scalars.Float32
public import NumLean.Scalar.AdaptiveFloat.Ops
public import Mathlib.Basic.Real.Basic

/-!
# The scalars of `SmallTensor`

The `SmallTensorOps` instance of every scalar that small tensors are available for. Each scalar has
its own family of representations (`Rs` is an `outParam` of `R`), so there is no generic instance:

* `instSmallTensorOpsFloat64`, `instSmallTensorOpsFloat32`: at the covered shapes
  (`Internal/Generate.lean`, `coveredShapes`) a generated structure with one unboxed field per
  component, so at a literal multi-index `get` is one field read and `ofFn` one constructor; a
  packed `Buffer` elsewhere. The families are generated in `Internal/Scalars/Float64.lean` and
  `Float32.lean`.
* `instSmallTensorOpsReal`: the model, the function `FinHTuple s → ℝ`; every law is definitional.
* `instSmallTensorOpsRat`: exact rational arithmetic on `Array ℚ` (`ℚ` has no `ByteRepr`). It is
  slow, the exact reference for tests and cold paths: `det`, `perm`, `dot` and `cross` run the same
  code as at the floats, and `toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`
  (`SmallTensor/LinAlgLemmas.lean`) compare the result with the specification at `ℝ`.
  `IEEEBinary.toRat` is the exact rational value of any float.
* `instSmallTensorOpsInt`: the integers on `Array ℤ`, for the integer vectors of the kernel language.
* `instSmallTensorOpsAdaptiveFloat`: exact arithmetic in `AdaptiveFloat F`, an `Array` of packed
  values (the entries have variable size); `DetLemmas` proves its determinant exact.
-/

@[expose] public section

namespace NumLean

namespace SmallTensor

/-- Small tensors of `Float64`: the generated structures at the covered shapes, a packed `Buffer`
elsewhere. -/
instance instSmallTensorOpsFloat64 : SmallTensorOps Float64 @SmallTensor.Float64.Rep :=
  SmallTensor.Float64.ops

/-- Small tensors of `Float32`: the generated structures at the covered shapes, a packed `Buffer`
elsewhere. -/
instance instSmallTensorOpsFloat32 : SmallTensorOps Float32 @SmallTensor.Float32.Rep :=
  SmallTensor.Float32.ops

/-- The model: a small tensor of `ℝ` is the function of its components. -/
noncomputable instance instSmallTensorOpsReal : SmallTensorOps ℝ (fun s => FinHTuple s → ℝ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

/-- The exact rational family: `Array ℚ` storage. -/
instance instSmallTensorOpsRat : SmallTensorOps ℚ (fun s => SmallTensor.Packed (Array ℚ) s.numel) :=
  SmallTensor.packedOps (Array ℚ)

/-- Small tensors of integers (the mathematical integers): `Array ℤ` storage. The values of the type `int[n]`
of the kernel language (`Kernel/IR/Basic.lean`, `Ty.iarr`). -/
instance instSmallTensorOpsInt : SmallTensorOps ℤ (fun s => SmallTensor.Packed (Array ℤ) s.numel) :=
  SmallTensor.packedOps (Array ℤ)

/-- Tensors of `AdaptiveFloat F`: an `Array` of packed values. -/
instance instSmallTensorOpsAdaptiveFloat {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] :
    SmallTensorOps (AdaptiveFloat F) (fun s => SmallTensor.Packed (Array (AdaptiveFloat F)) s.numel) :=
  SmallTensor.packedOps (Array (AdaptiveFloat F))

end SmallTensor

end NumLean
