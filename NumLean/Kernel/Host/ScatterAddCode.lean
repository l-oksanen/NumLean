module

public import NumLean.Kernel.Host.ComplexScatterAddLemmas
public import NumLean.Kernel.Host.ScatterAddLemmas

/-!
# The code of the ordered scatter-add of the float scalars

The instances `instTensorScatterAddOpsBufferFloat32`, `instTensorScatterAddOpsBufferFloat64`
(`Interface/Host/FloatTensorScatter.lean`) are, for the logic, NumLean's generic instance; **the code that runs**
for them in this module and in every module that imports it is `KernelLang.Host.tensorScatterAddOpsAuto32` and
`tensorScatterAddOpsAuto64` (`Host/ScatterAdd.lean`: NumLean's loop for small calls, under the interpreter of Lean
and where the compiled launch does not apply or serves worse; the compiled ordered scatter-add otherwise), by the
two `@[csimp]` theorems below. The two are equal (`Host.Lemmas.tensorScatterAddOpsAuto32_eq`), so no bit of a
result depends on the replacement. In the same way the instances of `Complex32` and `Complex64` run
`KernelLang.Host.Cx.tensorScatterAddOpsAuto32`, `…64` (`Host/ComplexScatterAdd.lean`: the real dispatch on the real
parts, then on the imaginary parts, of the flat storage), equal to them by
`KernelLang.Host.Cx.Lemmas.tensorScatterAddOpsAuto32_eq`. `Scalar/Model/Float.lean` imports this file, so every
program that imports `NumLean` runs the dispatch.

Proof obligations kept here, the four `@[csimp]`: `Lemmas.instTensorScatterAddOpsBufferFloat32_eq_auto`,
`…Float64_eq_auto`, `…Complex32_eq_auto`, `…Complex64_eq_auto`.
-/

@[expose] public section

namespace NumLean

/-- **The code of the ordered scatter-add of `Float32` is the dispatch** `KernelLang.Host.tensorScatterAddOpsAuto32`;
the two are equal (`KernelLang.Host.Lemmas.tensorScatterAddOpsAuto32_eq`). -/
@[csimp] theorem Lemmas.instTensorScatterAddOpsBufferFloat32_eq_auto :
    @instTensorScatterAddOpsBufferFloat32 = @KernelLang.Host.tensorScatterAddOpsAuto32 :=
  KernelLang.Host.Lemmas.tensorScatterAddOpsAuto32_eq.symm

/-- **The code of the ordered scatter-add of `Float64` is the dispatch** `KernelLang.Host.tensorScatterAddOpsAuto64`;
the two are equal (`KernelLang.Host.Lemmas.tensorScatterAddOpsAuto64_eq`). -/
@[csimp] theorem Lemmas.instTensorScatterAddOpsBufferFloat64_eq_auto :
    @instTensorScatterAddOpsBufferFloat64 = @KernelLang.Host.tensorScatterAddOpsAuto64 :=
  KernelLang.Host.Lemmas.tensorScatterAddOpsAuto64_eq.symm

/-- **The code of the ordered scatter-add of `Complex32` is the dispatch** on the parts
`KernelLang.Host.Cx.tensorScatterAddOpsAuto32`; the two are equal. -/
@[csimp] theorem Lemmas.instTensorScatterAddOpsBufferComplex32_eq_auto :
    @instTensorScatterAddOpsBufferComplex32 = @KernelLang.Host.Cx.tensorScatterAddOpsAuto32 :=
  KernelLang.Host.Cx.Lemmas.tensorScatterAddOpsAuto32_eq.symm

/-- **The code of the ordered scatter-add of `Complex64` is the dispatch** on the parts
`KernelLang.Host.Cx.tensorScatterAddOpsAuto64`; the two are equal. -/
@[csimp] theorem Lemmas.instTensorScatterAddOpsBufferComplex64_eq_auto :
    @instTensorScatterAddOpsBufferComplex64 = @KernelLang.Host.Cx.tensorScatterAddOpsAuto64 :=
  KernelLang.Host.Cx.Lemmas.tensorScatterAddOpsAuto64_eq.symm

end NumLean
