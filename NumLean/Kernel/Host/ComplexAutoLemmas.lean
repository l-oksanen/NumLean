module

public import NumLean.Kernel.Host.ComplexAuto
public import NumLean.Kernel.Host.ComplexRingLemmas

/-!
# `TensorRingOps` of a complex scalar on the host, by size: the laws

In the namespace `Host.Cx.Lemmas`:

* `choose_self`: **a choice between a structure and itself is that structure**, whatever the cutoffs
  (`Host.Cx.choose c A A = A`);
* `tensorRingOpsAuto32_eq_generic`, `tensorRingOpsAuto64_eq_generic`: **the two structures by size are NumLean's
  generic instance**: the dispatch changes no bit, because both of its branches are the generic instance
  (`Host.Cx.Lemmas.tensorRingOps32_eq_generic`, `tensorRingOps64_eq_generic`: the compiled kernels are lawful);
  `tensorRingOpsAuto64_eq_native`: it is the present instance of `Complex64`;
* `lawfulTensorRingOpsAuto32`, `lawfulTensorRingOpsAuto64`: every law of `LawfulTensorRingOps`;
* `lawfulRoundingComplexTensorRingOpsAuto32`, `lawfulRoundingComplexTensorRingOpsAuto64`: the rounding laws
  `LawfulRoundingComplexTensorRingOps`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx.Lemmas

open NumLean.Tensor

/-- **A choice between a structure and itself is that structure**, whatever the cutoffs. -/
theorem choose_self {Ks K : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] (c : Cutoffs)
    (A : TensorRingOps Ks K) : choose c A A = A := by
  refine TensorRingOps.Internal.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact ite_self _
  · funext r m n shape a xs xmap ys ymap hymap
    exact ite_self _
  · funext r n shape a data srcMap dstMap hdst h
    exact ite_self _
  · funext r n shape a xs xmap hxmap
    exact ite_self _
  · funext r m n shape xs xmap ys ymap
    exact ite_self _
  · funext r m n shape xs xmap ys ymap hymap
    exact ite_self _
  · funext an xn yn ra rc rows cols conjA alpha beta M amap x xmap y ymap hymap
    exact ite_self _
  · funext an xn yn rr rc rows cols alpha x xmap y ymap M amap hamap
    exact ite_self _
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta M amap N bmap C cmap hcmap
    exact ite_self _
  · funext an xn ra rc rows cols conjA alpha M amap x xmap
    exact ite_self _
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha M amap N bmap
    exact ite_self _

/-- **`Host.Cx.tensorRingOpsAuto32` is NumLean's generic instance** at `Complex32` (the present instance of
`Complex32`): the dispatch by size changes no bit. -/
theorem tensorRingOpsAuto32_eq_generic :
    tensorRingOpsAuto32 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) := by
  unfold tensorRingOpsAuto32
  rw [tensorRingOps32_eq_generic]
  exact choose_self _ _

/-- **`Host.Cx.tensorRingOpsAuto64` is NumLean's generic instance** at `Complex64`: the dispatch by size changes
no bit. -/
theorem tensorRingOpsAuto64_eq_generic :
    tensorRingOpsAuto64 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) := by
  unfold tensorRingOpsAuto64
  rw [tensorRingOps64_eq_native]
  exact choose_self _ _

/-- **`Host.Cx.tensorRingOpsAuto64` is the present instance of `Complex64`.** -/
theorem tensorRingOpsAuto64_eq_native : tensorRingOpsAuto64 = instTensorRingOpsBufferComplex64 :=
  tensorRingOpsAuto64_eq_generic

/-- **Every law of `LawfulTensorRingOps` for the structure by size on `Complex32`.** -/
theorem lawfulTensorRingOpsAuto32 :
    @LawfulTensorRingOps (Buffer Complex32) Complex32 _ _ _ _ tensorRingOpsAuto32 :=
  tensorRingOpsAuto32_eq_generic ▸ TensorRingOps.Internal.lawfulOfArrayType

/-- **Every law of `LawfulTensorRingOps` for the structure by size on `Complex64`.** -/
theorem lawfulTensorRingOpsAuto64 :
    @LawfulTensorRingOps (Buffer Complex64) Complex64 _ _ _ _ tensorRingOpsAuto64 :=
  tensorRingOpsAuto64_eq_generic ▸ TensorRingOps.Internal.lawfulOfArrayType

/-- **The rounding laws of the structure by size on `Complex32`.** -/
theorem lawfulRoundingComplexTensorRingOpsAuto32 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _ tensorRingOpsAuto32 :=
  tensorRingOpsAuto32_eq_generic ▸ ArrayType.lawfulRoundingComplexTensorRingOps

/-- **The rounding laws of the structure by size on `Complex64`.** -/
theorem lawfulRoundingComplexTensorRingOpsAuto64 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _ tensorRingOpsAuto64 :=
  tensorRingOpsAuto64_eq_generic ▸ ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean.KernelLang.Host.Cx.Lemmas
