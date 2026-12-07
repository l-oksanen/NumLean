/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Basic
public import NumLean.SmallTensor.BasicLemmas
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.ConvertLemmas
public import NumLean.SmallTensor.Equiv
public import NumLean.SmallTensor.Internal.AdaptiveFloatDet
public import NumLean.SmallTensor.Internal.Generate
public import NumLean.SmallTensor.Internal.HasFlatRepr
public import NumLean.SmallTensor.Internal.HasFlatReprLemmas
public import NumLean.SmallTensor.Internal.Packed
public import NumLean.SmallTensor.Internal.Ragged.BlockDispatch
public import NumLean.SmallTensor.Internal.Ragged.BlockKernels
public import NumLean.SmallTensor.Internal.Ragged.BlockKernelsSpec
public import NumLean.SmallTensor.Internal.Ragged.BlockScatterDispatch
public import NumLean.SmallTensor.Internal.Ragged.BlockScatterKernels
public import NumLean.SmallTensor.Internal.Ragged.BlockScatterKernelsSpec
public import NumLean.SmallTensor.Internal.Scalars.Float32
public import NumLean.SmallTensor.Internal.Scalars.Float64
public import NumLean.SmallTensor.Internal.Sum
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Module
public import NumLean.SmallTensor.Notation
public import NumLean.SmallTensor.Operations
public import NumLean.SmallTensor.OperationsLemmas
public import NumLean.SmallTensor.Ragged
public import NumLean.SmallTensor.RaggedLemmas
public import NumLean.SmallTensor.RealSpec
public import NumLean.SmallTensor.Scalars

/-!
# `SmallTensor`: small tensors of static shape

`SmallTensor R s`, written `R^⟦m, n⟧` (`SmallTensor R h(m, n)`, the counterpart of `Tensor`'s
`R^[m, n]`), is a tensor of scalars `R` and a static shape `s` that lives in registers: at a covered
shape, a structure with one unboxed field per component, and a packed buffer elsewhere.

The files to read hold the functions and the instances; every theorem is in the namespace
`SmallTensor.Lemmas` (so `x.` completion offers the functions only), in the `…Lemmas` file next to them.

* `Basic.lean`: the class `SmallTensorOps`, the type, `get`, `ofFn`, `const`, the multi-indices and the
  `GetElem` instances; `Notation.lean`: the `⊞` builder. Lemmas: `BasicLemmas.lean`.
* `Scalars.lean`: the `SmallTensorOps` instance of every scalar (`Float64`, `Float32`, `ℝ`, `ℚ`,
  `AdaptiveFloat F`).
* `Operations.lean`: the componentwise operations, `min`/`max`/`abs`, `map`, `toReal`, and the flat
  storage (`HasFlatRepr`). Lemmas: `OperationsLemmas.lean`.
* `LinAlg.lean`: contractions, `det` and `inv`, `perm`, `cross`, written once for every scalar family;
  `Equiv.lean`: the entry-coordinate equivalences. Lemmas (both): `LinAlgLemmas.lean`, which also holds
  the exact laws at `ℝ`/`ℚ` and the exact `AdaptiveFloat` determinant.
* `Convert.lean`: the conversions to and from `Tensor`. Lemmas: `ConvertLemmas.lean`.
* `Ragged.lean`: the block products of ragged tensors of small matrices, `Tensor.Ragged.segmentGatherBlockMatVec`
  and `scatterAddBlockMatVec` (the BSR product and its scatter form), here because `Tensor/` cannot import `SmallTensor/`. Lemmas: `RaggedLemmas.lean`, in
  `Tensor.Lemmas.Ragged`.
* `Module.lean`: the instances `AddCommGroup` and `Module R`. `RealSpec.lean`: the model at `ℝ`.
* `Internal/`: the generated per-shape structures (`Generate`, `Scalars/`), the packed fallback
  (`Packed`), unrolled sums (`Sum`), the flat storage construction (`HasFlatRepr`), the exact
  `AdaptiveFloat` determinant proof (`AdaptiveFloatDet`) and the block kernels of the ragged products
  (`Ragged/`).
-/
