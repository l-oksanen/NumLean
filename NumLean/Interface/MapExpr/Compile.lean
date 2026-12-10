/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Internal.Compile.Tactic
public import NumLean.Interface.MapExpr.Internal.Compile.Rules
public import NumLean.Interface.MapExpr.Internal.Compile.ComplexRules

/-!
# The `compile_map` tactic

`compile_map` proves `IsMap k params f` (`IsMap₁`, `IsMap₂`) and the complex
predicates `IsComplexMap₁ k rparams cparams f` (`IsComplexMap`, `IsComplexMap₂`,
`IsRealMap`, `IsRealMap₁`) by finding the kernel expression tree `k` of the Lean function
`f` and the captured scalars `params`. It is meant as a default argument,
`(h : IsMap₁ k params f := by compile_map)`.

Importing this module gives every rule (`Interface/MapExpr/Internal/Compile/Rules.lean` for `MapExpr`,
`Interface/MapExpr/Internal/Compile/ComplexRules.lean` for `ComplexMapExpr`); the driver is in
`Interface/MapExpr/Internal/Compile/Tactic.lean`.

Callers import `NumLean.Interface.MapExpr` or `NumLean`, not this module (the reason is in `Interface/MapExpr.lean`).
-/

@[expose] public section

namespace NumLean

/-- Proves `IsMap k params f` (or `IsMap₁`, `IsMap₂`) by the `compile_map` ruleset,
finding the tree `k` when it is a metavariable. Meant as a default argument,
`(h : IsMap₁ k params f := by compile_map)`.

The tactic follows these rules:
1. the body of `f` may use the input variables, numeric literals (`OfNat`, `OfScientific`, and their
   negation, each one `lit`), `+`, `-`, `*`, `/`, unary `-`, and `ROps.abs`, `sqrt`, `exp`, `log`,
   `sin`, `cos`, `min`, `max`, and the power `x ^ n` with a literal `n : Nat` (`npow n`, at the floats the
   products for `n ≤ 3`), each giving the constructor of that operation;
2. the tree is indexed by the arity, so it is well formed by construction;
3. captured scalars become parameters: when `params` is a metavariable, it is set to
   `![t₀, …, tₙ₋₁]`, the maximal subterms without the inputs that are not literals, deduplicated, in
   order of first occurrence, and `nparam` to their count; each `tᵢ` compiles to `param i`;
4. the rules are structural, one per operation, so the proof holds at `Float64` by unfolding; there is
   no reassociation or simplification, `f` is the tree as written (`a + b + c` is `(a + b) + c`); a
   point-free function such as `ROps.exp` works. On any other term (an `if`, a comparison, an index,
   an array read, a cast) the tactic fails with `compile_map: unsupported term` and the innermost
   unsupported subterm (the input variable shows as `vars 0`); write such a function with
   `ROps.abs`, `min`, `max` or as a loop. The error is pinned by `Tests/Interface/MapExpr.lean`.

It works under binders introduced inside the term: `fun c => x.map fun v => v * c`, the body of a
`do` loop, the bodies of `have` and `let`, an applied `fun s => …`. A captured variable bound there
is one parameter (`![c]`, `![s]`, tree `div (var 0) (param 0)` for `fun v => v / s`); the proof has
the goal's type `IsMap₁ k params f` (not the unfolded `∀ vars, …`). One exception in the
*elaborated term*: a `let`-bound scalar `let s := t + t` is compiled as `param 0` with `s` in the
search, but the elaborator writes the parameter vector with the value, `![t + t]` (the implicit
arguments `k` and `params` live outside the `let` when the tactic runs, so the unifier substitutes
the value); `have s := t + t` keeps `![s]`. For code that may run on a device, bind a captured
reduction with `have`, as `softmax` (`Tensor/Operations.lean`) does.

It proves the complex predicates `IsComplexMap₁ k rparams cparams f` (`IsComplexMap`,
`IsComplexMap₂`, `IsRealMap`, `IsRealMap₁`) the same way, with the rules of
`Interface/MapExpr/Internal/Compile/ComplexRules.lean`, under the same binders; a captured scalar goes to
`rparams` or `cparams` by its type.

It runs with `maxDepth := 1000` (the default 50 would cap the nesting depth of `f`) and without
closing goals by local hypotheses. The caller's module must import `NumLean.Interface.MapExpr` or
`NumLean`, which meta-import the rule procedures. -/
elab "compile_map" : tactic => evalCompileMap

end NumLean
