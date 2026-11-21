module

public import NumLean.Kernel.Host.OpsLemmas

/-!
# The axioms of the theorems of the host backend

The backend adds no axiom: the theorems about the test of a launch and about the launches of a compiled kernel
depend on Lean's three (`propext`, `Classical.choice`, `Quot.sound`) at most. What is trusted of the compiled
code is the `implemented_by` of `Host.Compiled.store`, which is no axiom of the logic.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

/--
info: 'NumLean.KernelLang.Host.Lemmas.test_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.test_sound

/--
info: 'NumLean.KernelLang.Host.Compiled.Lemmas.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Compiled.Lemmas.run_eq

/--
info: 'NumLean.KernelLang.Host.Compiled.Lemmas.runInPlace_eq_runInPlace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Compiled.Lemmas.runInPlace_eq_runInPlace

/--
info: 'NumLean.KernelLang.Host.Ops.Lemmas.axpyR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Ops.Lemmas.axpyR_eq

/--
info: 'NumLean.KernelLang.Host.Ops.Lemmas.gemmNewFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Ops.Lemmas.gemmNewFast_eq

end NumLean.Tests.KernelLang.Host
