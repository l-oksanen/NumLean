/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Array
public import NumLean.Scalar.Real
public import NumLean.Storage.HostScalar
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.HasFlatRepr.Instances
public import NumLean.Storage.Internal.OfFlatFn
public import NumLean.Storage.Internal.HasFlatReprDeriving

/-!
# `ℝ` and `ℂ` on host storage

The default storage of tensors of `ℝ` and `ℂ`: `Array ℝ` and `Array ℂ`
(`HasDefaultFlatRepr`), whose `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances (natively accelerated where noted). The model instance `RealModelOps ℝ (Array ℝ)` and `ComplexModelOps ℝ ℂ (Array ℂ)`
is declared in `Kernel/Host/Model.lean`: it needs the tensor algebra and the backend, which need this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr ℝ (Array ℝ)` and `ℂ`. -/

namespace NumLean

/-- Tensors of reals are stored in `Array ℝ`, the specification storage. -/
instance : HasDefaultFlatRepr ℝ (Array ℝ) where

/-- Tensors of complex numbers use `Array ℂ`, the specification storage. -/
instance instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ) where

/-- `ℝ` is no host scalar: no C computes with it. The instance gives `ℝ` the host's `KernelOps` (`Kernel/Host/Jit/KernelOps.lean`), logically
the interpreter, before its model is declared. -/
instance instHasHostScalarReal : HasHostScalar ℝ (Array ℝ) where

end NumLean
