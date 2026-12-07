/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tactic.ApplyRuleSets.Attr
public import NumLean.Tactic.ApplyRuleSets.Core
public import NumLean.Tactic.ApplyRuleSets.Elab
public import NumLean.Tactic.ApplyRuleSets.RuleProc
public import NumLean.Tactic.ApplyRuleSets.Types

/-!
# The `apply_rulesets` tactic

The tactic `apply_rulesets [rules]` closes a goal by applying the lemmas and rule procedures of named rule
sets. This file imports the framework: the types (`Types.lean`), rule procedures (`RuleProc.lean`), rule-set
attributes and the command `register_ruleset` (`Attr.lean`), the search (`Core.lean`) and the tactic
syntax (`Elab.lean`).
-/

@[expose] public section

