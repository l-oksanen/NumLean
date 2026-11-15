module

public import NumLean.Tactic.ApplyRuleSets

/-!
# The `compile_kernel` ruleset

Registers the `apply_rulesets` ruleset `compile_kernel`, whose rules are in
`Kernel/Internal/Compile/Rules.lean` and `Kernel/Internal/Compile/ComplexRules.lean` and whose
driver is `Kernel/Internal/Compile/Tactic.lean`. `register_ruleset` creates the attribute in a
`meta initialize`, which runs only in the modules that import this one, so the registration is a
module of its own.
-/

@[expose] public section

open NumLean.Tactic.ApplyRuleSets

namespace NumLean

/-- The `apply_rulesets` ruleset of `compile_kernel`: one theorem per `KernelExpr` constructor
(`Kernel/Internal/Compile/Rules.lean`), each stating that the constructor's `eval` is the
corresponding operation of the scalar. It is registered in its own module because
`register_ruleset` creates the attribute in a `meta initialize`, which runs only in the modules
that import this one. -/
register_ruleset compile_kernel

end NumLean
