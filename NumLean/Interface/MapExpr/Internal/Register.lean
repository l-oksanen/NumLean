/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tactic.ApplyRuleSets

/-!
# The `compile_map` ruleset

Registers the `apply_rulesets` ruleset `compile_map`, whose rules are in
`Interface/MapExpr/Internal/Compile/Rules.lean` and `Interface/MapExpr/Internal/Compile/ComplexRules.lean` and whose
driver is `Interface/MapExpr/Internal/Compile/Tactic.lean`. `register_ruleset` creates the attribute in a
`meta initialize`, which runs only in the modules that import this one, so the registration is a
module of its own.
-/

@[expose] public section

open NumLean.Tactic.ApplyRuleSets

namespace NumLean

/-- The `apply_rulesets` ruleset of `compile_map`: one theorem per `MapExpr` constructor
(`Interface/MapExpr/Internal/Compile/Rules.lean`), each stating that the constructor's `eval` is the
corresponding operation of the scalar. It is registered in its own module because
`register_ruleset` creates the attribute in a `meta initialize`, which runs only in the modules
that import this one. -/
register_ruleset compile_map

end NumLean
