/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Algorithms
public import NumLean.Rounding.AlgorithmsLemmas
public import NumLean.Rounding.ComplexInterface
public import NumLean.Rounding.ElementaryFn
public import NumLean.Rounding.ElementaryFnLemmas
public import NumLean.Rounding.ErrorFree
public import NumLean.Rounding.ErrorFreeLemmas
public import NumLean.Rounding.Fused
public import NumLean.Rounding.FusedLemmas
public import NumLean.Rounding.Instances
public import NumLean.Rounding.Interface
public import NumLean.Rounding.Internal.ComplexHost
public import NumLean.Rounding.Internal.ComplexLoopBounds
public import NumLean.Rounding.Internal.ComplexScalarBounds
public import NumLean.Rounding.Internal.Float32
public import NumLean.Rounding.Internal.Float64
public import NumLean.Rounding.Internal.Fused
public import NumLean.Rounding.Internal.Host
public import NumLean.Rounding.Internal.IEEE
public import NumLean.Rounding.Internal.Instances
public import NumLean.Rounding.Internal.LinearInterp
public import NumLean.Rounding.Internal.LogSumExp
public import NumLean.Rounding.Internal.Norm
public import NumLean.Rounding.Internal.Products
public import NumLean.Rounding.Scalar
public import NumLean.Rounding.ScalarInstances
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Rounding.SmallTensorLemmas
public import NumLean.Rounding.Tensor
public import NumLean.Rounding.TensorLemmas

/-!
# Rounding: error bounds of the float scalars

What can be proved about floating-point arithmetic, over `ℝ`.

* `Scalar.lean`, `ScalarLemmas.lean`: the rounding laws of real and complex scalars
  (`LawfulRoundingROps`, `unitRoundoff`, the error of one operation).
* `Instances.lean`: the rounding instances of `Float64`, `Float32`, `Complex64` and `Complex32` with the
  headline values.
* `Interface.lean`, `ComplexInterface.lean`: error bounds of the kernels of `TensorRingOps`.
* `Tensor.lean`, `TensorLemmas.lean`, `SmallTensorLemmas.lean`: the bounds of the tensor kernels and
  the rounding lemmas of `Tensor` and `SmallTensor` operations.
* `Algorithms.lean`, `AlgorithmsLemmas.lean`: the bounds of the algorithms of `NumLean/Algorithms/`.
* `ElementaryFn.lean`, `ElementaryFnLemmas.lean`: elementary functions and their accuracy assumption.
* `Fused.lean`, `FusedLemmas.lean`: the folds that add every product by one fused multiply-add
  (`Rounding.fmaSum`, `Rounding.fmaLoop`) and their bounds, for the kernels of `NumLean/Kernel/`.
* `ErrorFree.lean`, `ErrorFreeLemmas.lean`: `Fast2Sum`, `TwoSum`, `TwoProduct`, FMA, magic-number
  rounding.

`Internal/` has the IEEE layer (`Internal/IEEE.lean`: the proofs about core's `Float.Model` and the
class `IEEEBinary`), the per-type facts of `Float64` and `Float32`, and the loop and kernel proofs
behind the bounds.
-/

@[expose] public section
