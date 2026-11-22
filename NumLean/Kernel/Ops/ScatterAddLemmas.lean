module

public import NumLean.Kernel.Ops.Internal.ScatterAdd

/-!
# The ordered scatter-add through NumLean's layouts as one launch: what it computes

The theorems about `scatterAddRed` (`Ops/ScatterAdd.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/ScatterAdd.lean`; the one to use:

* `toVector_scatterAddRed`: **the `Vector` of the launch is `Vector.tensorScatterAdd`** (the reference of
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

/-- **The ordered scatter-add as one launch is the reference**: the `Vector` of `scatterAddRed` is
`Vector.tensorScatterAdd`, in every model. -/
theorem toVector_scatterAddRed {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (h : ScatterAdd.ok (Layout.axes2 srcMap dstMap) = true) :
    (scatterAddRed src srcMap dst dstMap h).toVector = Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap :=
  Internal.toVector_scatterAddRed src srcMap dst dstMap h

end

end NumLean.KernelLang.Ops.Lemmas
