/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.TensorScatter

/-!
# The generic `TensorScatterAddOps`

The generic `TensorScatterAddOps Ks K`, at `low` priority. The lawful instance is at `Array` only
(`Internal/TensorScatter.lean`), because the float accumulation order is observable.
-/

@[expose] public section

namespace NumLean

/-- Ordered scatter-add on every storage of scalars. Low priority: storage-specific instances
take precedence. -/
instance (priority := low) instTensorScatterAddOpsOfArrayType {Ks : Type} {K : Type} [Add K]
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] : TensorScatterAddOps Ks K :=
  NumLean.Internal.instTensorScatterAddOpsOfArrayType

end NumLean

