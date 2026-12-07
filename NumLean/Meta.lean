/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.CodegenCheck
public import NumLean.Meta.Deriving.Algebra
public import NumLean.Meta.Deriving.Algebra.SigmaOps
public import NumLean.Meta.ExposedProxyType
public import NumLean.Meta.GetElemSetElemLinter
public import NumLean.Meta.HierarchyGraph
public import NumLean.Meta.HierarchyGraph.Types
public import NumLean.Meta.NumLit
public import NumLean.Meta.RewriteBy
public import NumLean.Meta.Visualize

/-!
# Meta: metaprogramming helpers

* `CodegenCheck.lean`: checks on the generated code (IR) of a declaration, for tests.
* `RewriteBy.lean`: the term syntax `e rewrite_by <conv>`, rewriting a term with a `conv` sequence.
* `GetElemSetElemLinter.lean`: the linter for left-hand sides of equation lemmas with `get`/`set`
  element syntax that is not in simp normal form.
* `ExposedProxyType.lean`: a copy of Mathlib's `ProxyType.ensureProxyEquiv` that exposes its declarations.
* `Deriving/Algebra.lean` (with `Deriving/Algebra/`): deriving the algebra operation classes for
  structures, and the operations on sigma types.
* `HierarchyGraph.lean` (with `HierarchyGraph/`): the graph of the class hierarchy.
* `Visualize.lean` (with `Visualize/`): visualisation of such graphs in the browser.
-/

@[expose] public section
