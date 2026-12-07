/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Scalar.Real.Storage

/-!
# The generic `TensorRingOps`

* `instTensorRingOpsOfArrayType`: the generic `TensorRingOps Ks K` (`[RingOps K] [Star K]`), by NumLean's loops
  (`Internal/StridedTensorAlgebra.lean`). A definition, **not an instance**: a scalar that uses the loops declares
  its instance with it, and tests and benchmarks of the loops name it.
* `instTensorRingOpsReal`, `instTensorRingOpsComplex`: the instances of `ℝ` and `ℂ` on `Array` storage, the
  generic loops.

So a storage and a scalar have **one** instance of `TensorRingOps`, the same in every module, and no priority
chooses between two: `Buffer Float32`, `Buffer Float64` have the dispatch of `Kernel/Host/Auto.lean`,
`Buffer Complex32`, `Buffer Complex64` the instances of `Interface/Host/Float.lean`. A module that asks for the
class where no instance is declared (a float, below `Kernel/Host/Auto.lean`) gets an error, not another structure.

The exact `LawfulTensorRingOps` instance (at `Array` storage only) is in `Internal/TensorAlgebra.lean`. There are
no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The tensor algebra operations on every storage of scalars, by NumLean's loops. Not an instance. -/
@[instance_reducible] def instTensorRingOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] : TensorRingOps Ks K :=
  NumLean.Internal.instTensorRingOpsOfArrayType

/-- The tensor algebra of `ℝ` on `Array ℝ`: the generic loops. -/
noncomputable instance instTensorRingOpsReal : TensorRingOps (Array ℝ) ℝ := instTensorRingOpsOfArrayType

/-- The tensor algebra of `ℂ` on `Array ℂ`: the generic loops. -/
noncomputable instance instTensorRingOpsComplex : TensorRingOps (Array ℂ) ℂ := instTensorRingOpsOfArrayType

end NumLean
