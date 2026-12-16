/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.TensorRingOps
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Precompiled

/-!
# `TensorRingOps` of a complex scalar on the host, every method a launch

The tensor algebra interface of NumLean (`NumLean/Interface/TensorAlgebra.lean`) for `Complex32` and `Complex64` through the
`KernelOps` of the host (`Host/Jit/KernelOps.lean`): `Cx.tensorRingOpsStrips` (`Complex/TensorRingOps.lean`), **every method an
operation of `Complex/Ops.lean`, `Complex/Ops/Products.lean` and `Complex/Ops/Strips.lean`**. Their kernels are compiled with the
library (`Host/Precompiled.lean`).

* `Host.Cx.tensorRingOps32 : TensorRingOps (Buffer Complex32) Complex32`, with the strips of `32` and of `16` entries of a row;
* `Host.Cx.tensorRingOps64 : TensorRingOps (Buffer Complex64) Complex64`, with the strips of `16`;
* both with the strips of `8` rows for the matrix-vector product. The widths are four vectors of 512 bits.

They are **definitions, not instances**: `Complex64` and `Complex32` have their `TensorRingOps`, and which one a
program uses is chosen per call (`Host/Complex/Auto.lean`). To use one locally:
`attribute [local instance] Host.Cx.tensorRingOps64`.

The theorems are in `Host/Complex/RingLemmas.lean`: each is NumLean's generic instance (the same bits), hence it has every law of
`LawfulTensorRingOps` and the rounding laws `LawfulRoundingComplexTensorRingOps`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx

open NumLean.Tensor

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The tensor algebra interface of `Complex32` on `Buffer Complex32`, by launches on the host.** Not an instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Complex32) Complex32 :=
  KernelLang.Cx.tensorRingOpsStrips (R := Float32) [.s32, .s16] [.s8]

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The tensor algebra interface of `Complex64` on `Buffer Complex64`, by launches on the host.** Not an instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Complex64) Complex64 :=
  KernelLang.Cx.tensorRingOpsStrips (R := Float64) [.s16] [.s8]

end NumLean.KernelLang.Host.Cx
