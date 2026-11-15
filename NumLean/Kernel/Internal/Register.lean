module

public import NumLean.Tactic.ApplyRuleSets

@[expose] public section

open NumLean.Tactic.ApplyRuleSets

namespace NumLean

/-- The `apply_rulesets` ruleset of `compile_kernel`: one theorem per `KernelExpr` constructor
(`NumLean/Interfaces/Kernel/Compile.lean`), each stating that the constructor's `eval` is the
corresponding operation of the scalar. It is registered in its own module because
`register_ruleset` creates the attribute in a `meta initialize`, which runs only in the modules
that import this one. -/
register_ruleset compile_kernel

end NumLean
