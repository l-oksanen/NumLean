module

public import NumLean.Interface.Host.Complex64.TensorAlgebra
public import NumLean.Kernel.Host.ComplexOpsLemmas
public import NumLean.Kernel.Host.ComplexRing
public import NumLean.Kernel.Host.Internal.ComplexRing
public import NumLean.Rounding.Instances
public import NumLean.Rounding.Internal.ComplexHost

/-!
# `TensorRingOps` of a complex scalar from the compiled kernels: the laws

In the namespace `Host.Cx.Lemmas`:

* `tensorRingOps_eq`: **the structure of the compiled kernels is `Cx.tensorRingOps`**,
  `Host.Cx.tensorRingOps L = Cx.tensorRingOps`, for any codes and through any instance of `KernelOps R` (field
  by field, from the theorems of `Host/ComplexOpsLemmas.lean`); `tensorRingOps32_eq`, `tensorRingOps64_eq`: the
  two structures of the host;
* `lawfulTensorRingOps`: **every law of `LawfulTensorRingOps`** for `Host.Cx.tensorRingOps L`, for every complex
  scalar that computes on pairs (`ComplexPairArith`), floats included: each method computes its `Vector`
  specification, bit for bit. `lawfulTensorRingOps32`, `lawfulTensorRingOps64`: at `Complex32` and `Complex64`;
* `tensorRingOps_eq_generic`: hence it **is NumLean's generic instance** `instTensorRingOpsOfArrayType` (two
  lawful structures are equal: `TensorRingOps.Internal.eq_of_lawful`, `Host/Internal/ComplexRing.lean`);
  `tensorRingOps32_eq_generic`, `tensorRingOps64_eq_generic`, and `tensorRingOps64_eq_native`: it is the present
  instance of `Complex64`, whose native kernels have the generic loops as their logical definitions;
* `lawfulRoundingComplexTensorRingOps`: **the rounding laws `LawfulRoundingComplexTensorRingOps`** for
  `Host.Cx.tensorRingOps L`, from the proof for the generic instance
  (`ArrayType.lawfulRoundingComplexTensorRingOps`, `Rounding/Internal/ComplexHost.lean`) along that equality;
  `lawfulRoundingComplexTensorRingOps32`, `lawfulRoundingComplexTensorRingOps64`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx.Lemmas

open NumLean.Tensor

section

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

/-- **The tensor algebra of a complex scalar by compiled kernels is `Cx.tensorRingOps`**, for any codes and
through any instance of `KernelOps R`. -/
theorem tensorRingOps_eq [ops : KernelOps R] (L : CxCodes R) :
    (tensorRingOps L : TensorRingOps Ks K) = KernelLang.Cx.tensorRingOps (R := R) := by
  simp only [tensorRingOps, KernelLang.Cx.tensorRingOps, Ops.Lemmas.csumR_eq, Ops.Lemmas.caxpyR_eq,
    Ops.Lemmas.caxpySelfR_eq, Ops.Lemmas.cscalR_eq, Ops.Lemmas.cdotR_eq, Ops.Lemmas.cmulR_eq, Ops.Lemmas.cgemvR_eq,
    Ops.Lemmas.cgerR_eq, Ops.Lemmas.cgemmR_eq, Ops.Lemmas.cgemvNewR_eq, Ops.Lemmas.cgemmNewR_eq]

/-- **The tensor algebra of a complex scalar by compiled kernels satisfies every law of `LawfulTensorRingOps`**:
each method computes its `Vector` specification, for every complex scalar that computes on pairs, floats
included. -/
theorem lawfulTensorRingOps [ComplexPairArith R K] (L : CxCodes R) :
    @LawfulTensorRingOps Ks K _ _ _ _ (tensorRingOps L) :=
  tensorRingOps_eq (Ks := Ks) (K := K) (ops := instKernelOpsDefault) L ▸
    KernelLang.Cx.lawfulTensorRingOps (R := R) (K := K) (Ks := Ks)

/-- **The tensor algebra of a complex scalar by compiled kernels is NumLean's generic instance**: the same
tensors and scalars, bit for bit on floats. -/
theorem tensorRingOps_eq_generic [ComplexPairArith R K] (L : CxCodes R) :
    (tensorRingOps L : TensorRingOps Ks K) = instTensorRingOpsOfArrayType :=
  TensorRingOps.Internal.eq_of_lawful _ _ (lawfulTensorRingOps (Ks := Ks) (K := K) L)
    TensorRingOps.Internal.lawfulOfArrayType

/-- **The rounding laws of the tensor algebra of a complex scalar by compiled kernels**:
`LawfulRoundingComplexTensorRingOps Ks K` for `Host.Cx.tensorRingOps L`. -/
theorem lawfulRoundingComplexTensorRingOps [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K]
    [ComplexPairArith R K] (L : CxCodes R) :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOps L) :=
  tensorRingOps_eq_generic (Ks := Ks) (K := K) L ▸ ArrayType.lawfulRoundingComplexTensorRingOps

end

/-- **`Host.Cx.tensorRingOps32` is `Cx.tensorRingOps` on `Complex32`**, for every `KernelOps Float32` (the
interpreter, a backend). -/
theorem tensorRingOps32_eq (ops : KernelOps Float32) :
    tensorRingOps32 = @KernelLang.Cx.tensorRingOps Float32 Complex32 (Buffer Float32) (Buffer Complex32)
      _ _ _ _ _ _ _ _ _ ops :=
  tensorRingOps_eq cxCodes32

/-- **`Host.Cx.tensorRingOps64` is `Cx.tensorRingOps` on `Complex64`**, for every `KernelOps Float64` (the
interpreter, a backend). -/
theorem tensorRingOps64_eq (ops : KernelOps Float64) :
    tensorRingOps64 = @KernelLang.Cx.tensorRingOps Float64 Complex64 (Buffer Float64) (Buffer Complex64)
      _ _ _ _ _ _ _ _ _ ops :=
  tensorRingOps_eq cxCodes64

/-- **Every law of `LawfulTensorRingOps` for the compiled kernels on `Complex32`.** -/
theorem lawfulTensorRingOps32 : @LawfulTensorRingOps (Buffer Complex32) Complex32 _ _ _ _ tensorRingOps32 :=
  lawfulTensorRingOps (R := Float32) cxCodes32

/-- **Every law of `LawfulTensorRingOps` for the compiled kernels on `Complex64`.** -/
theorem lawfulTensorRingOps64 : @LawfulTensorRingOps (Buffer Complex64) Complex64 _ _ _ _ tensorRingOps64 :=
  lawfulTensorRingOps (R := Float64) cxCodes64

/-- **`Host.Cx.tensorRingOps32` is NumLean's generic instance** at `Complex32` (the present instance of
`Complex32`). -/
theorem tensorRingOps32_eq_generic :
    tensorRingOps32 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) :=
  tensorRingOps_eq_generic (R := Float32) cxCodes32

/-- **`Host.Cx.tensorRingOps64` is NumLean's generic instance** at `Complex64`. -/
theorem tensorRingOps64_eq_generic :
    tensorRingOps64 = (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) :=
  tensorRingOps_eq_generic (R := Float64) cxCodes64

/-- **`Host.Cx.tensorRingOps64` is the present instance of `Complex64`** (the generic loops with the native
kernels of `c/complex64_tensor_ops.c`, whose logical definitions are the generic loops). -/
theorem tensorRingOps64_eq_native : tensorRingOps64 = instTensorRingOpsBufferComplex64 :=
  tensorRingOps64_eq_generic

/-- **The rounding laws of the compiled kernels on `Complex32`.** -/
theorem lawfulRoundingComplexTensorRingOps32 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _ tensorRingOps32 :=
  lawfulRoundingComplexTensorRingOps (R := Float32) cxCodes32

/-- **The rounding laws of the compiled kernels on `Complex64`.** -/
theorem lawfulRoundingComplexTensorRingOps64 :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _ tensorRingOps64 :=
  lawfulRoundingComplexTensorRingOps (R := Float64) cxCodes64

end NumLean.KernelLang.Host.Cx.Lemmas
