/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.CopyAuto

/-!
# `TensorType` of the host: it is the generic instance

`Host.Lemmas.tensorTypeAuto32_eq`, `tensorTypeAuto64_eq`: the data movement of `Float32` and `Float64` of the host
is the instance of the scalar (the generic `TensorType`), whatever the threshold of the tuning table: `copySlice`
by the dispatch is NumLean's loop (`Host.Lemmas.copySliceAuto_eq`). The `@[csimp]` theorems of
`Kernel/Host/CsimpSwaps.lean` rest on them.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- The data movement of `Float32` of the host is the instance of `Float32` (the generic instance). -/
theorem Lemmas.tensorTypeAuto32_eq : tensorTypeAuto32 = instTensorTypeBufferFloat32 := by
  unfold tensorTypeAuto32 tensorTypeAuto
  show _ = Internal.instTensorTypeKs
  unfold Internal.instTensorTypeKs
  congr
  funext r m n shape src srcMap dst dstMap hdst
  exact Lemmas.copySliceAuto_eq _ _ src srcMap dst dstMap hdst

/-- The data movement of `Float64` of the host is the instance of `Float64` (the generic instance). -/
theorem Lemmas.tensorTypeAuto64_eq : tensorTypeAuto64 = instTensorTypeBufferFloat64 := by
  unfold tensorTypeAuto64 tensorTypeAuto
  show _ = Internal.instTensorTypeKs
  unfold Internal.instTensorTypeKs
  congr
  funext r m n shape src srcMap dst dstMap hdst
  exact Lemmas.copySliceAuto_eq _ _ src srcMap dst dstMap hdst

end NumLean.KernelLang.Host
