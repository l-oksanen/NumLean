module

public import NumLean.Kernel.Host.ComplexAutoLemmas
public import NumLean.Kernel.Host.ComplexRingLemmas

/-!
# The axioms of the theorems about the compiled complex kernels

No new axiom: the theorems depend on Lean's three (`propext`, `Classical.choice`, `Quot.sound`) at most. What is
trusted of the compiled code is the `implemented_by` of `Host.Compiled.store`, which is no axiom of the logic.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

/--
info: 'NumLean.KernelLang.Host.Ops.Lemmas.caxpyR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Ops.Lemmas.caxpyR_eq

/--
info: 'NumLean.KernelLang.Host.Ops.Lemmas.cgemmR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Ops.Lemmas.cgemmR_eq

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOps_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOps_eq

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.lawfulTensorRingOps32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.lawfulTensorRingOps32

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.lawfulTensorRingOps64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.lawfulTensorRingOps64

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOps64_eq_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOps64_eq_generic

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.lawfulRoundingComplexTensorRingOps32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.lawfulRoundingComplexTensorRingOps32

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.lawfulRoundingComplexTensorRingOps64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.lawfulRoundingComplexTensorRingOps64

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic

/--
info: 'NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOpsAuto64_eq_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Cx.Lemmas.tensorRingOpsAuto64_eq_generic

end NumLean.Tests.KernelLang.Host
