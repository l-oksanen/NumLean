/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.ScatterAdd

/-!
# The ordered scatter-add through NumLean's layouts as one launch: what it computes

The theorems about `scatterAdd` (`Ops/ScatterAdd.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/ScatterAdd.lean`; the one to use:

* `toVector_scatterAdd`: **the `Vector` of the launch is `Vector.tensorScatterAdd`** (the reference of
  `TensorScatterAddOps`, `NumLean/Interface/Spec/TensorScatter.lean`), in every model: every destination
  receives its contributions in the order of the indices, bit for bit on floats.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

variable [KernelOps R]

/-- **The ordered scatter-add as one launch is the reference**: the `Vector` of `scatterAdd` is
`Vector.tensorScatterAdd`, in every model. -/
theorem toVector_scatterAdd {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (h : ScatterAdd.ok (Layout.axes2 srcMap dstMap) = true) :
    (scatterAdd src srcMap dst dstMap h).toVector = Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap :=
  Internal.toVector_scatterAdd src srcMap dst dstMap h

end

end NumLean.KernelLang.Ops.Lemmas
