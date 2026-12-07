/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# The `for_all_simp` simp set: registration

`@[for_all_simp]` is registered apart from its lemmas because an attribute declared by `initialize`
is available only to the modules that import the declaring one. The lemmas are tagged in
`NumLean/Loop/ForAllLemmas.lean`.
-/

public meta section

/-- `@[for_all_simp]`: the lemmas that remove the elaboration of a `for_all_fast` block, so that a
proof reasons about the loop `ForAllIn'.forAllIn' xs init f` itself: the `Id` wrappers of the `do`
block (`Id.run_bind`, `Id.run_pure`, `ForAllIn'.run_forAllIn'`). Use it as
`simp only [foo, for_all_simp]`; the `have`s of the block are removed by `simp`'s `zeta`. -/
register_simp_attr for_all_simp
