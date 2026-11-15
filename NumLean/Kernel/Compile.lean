module

public import NumLean.Kernel.Internal.Compile.Tactic
public import NumLean.Kernel.Internal.Compile.Rules
public import NumLean.Kernel.Internal.Compile.ComplexRules

/-!
# The `compile_kernel` tactic

`compile_kernel` proves `IsKernel k params f` (`IsKernel₁`, `IsKernel₂`) and the complex
predicates `IsComplexKernel₁ k rparams cparams f` (`IsComplexKernel`, `IsComplexKernel₂`,
`IsRealKernel`, `IsRealKernel₁`) by finding the kernel expression tree `k` of the Lean function
`f` and the captured scalars `params`. It is meant as a default argument,
`(h : IsKernel₁ k params f := by compile_kernel)`.

Importing this module gives every rule (`Kernel/Internal/Compile/Rules.lean` for `KernelExpr`,
`Kernel/Internal/Compile/ComplexRules.lean` for `ComplexKernelExpr`); the driver is in
`Kernel/Internal/Compile/Tactic.lean`.

Callers import `NumLean.Kernel` or `NumLean`, not this module (the reason is in `Kernel.lean`).
-/

@[expose] public section

namespace NumLean

/-- Proves `IsKernel k params f` (or `IsKernel₁`, `IsKernel₂`) by the `compile_kernel` ruleset,
finding the tree `k` when it is a metavariable. Meant as a default argument,
`(h : IsKernel₁ k params f := by compile_kernel)`.

The tactic follows these rules:
1. the body of `f` may use the input variables, numeric literals (`OfNat`, `OfScientific`, and their
   negation, each one `lit`), `+`, `-`, `*`, `/`, unary `-`, and `ROps.abs`, `sqrt`, `exp`, `log`,
   `sin`, `cos`, `min`, `max`, each giving the constructor of that operation;
2. the tree is indexed by the arity, so it is well formed by construction;
3. captured scalars become parameters: when `params` is a metavariable, it is set to
   `![t₀, …, tₙ₋₁]`, the maximal subterms without the inputs that are not literals, deduplicated, in
   order of first occurrence, and `nparam` to their count; each `tᵢ` compiles to `param i`;
4. the rules are structural, one per operation, so the proof holds at `Float64` by unfolding; there is
   no reassociation or simplification, `f` is the tree as written (`a + b + c` is `(a + b) + c`); a
   point-free function such as `ROps.exp` works. On any other term (an `if`, a comparison, an index,
   an array read, a cast) the tactic fails with `compile_kernel: unsupported term` and the innermost
   unsupported subterm (the input variable shows as `vars 0`); write such a function with
   `ROps.abs`, `min`, `max` or as a loop. The error is pinned by `Tests/Kernel/KernelExpr.lean`.

It works under binders introduced inside the term: `fun c => x.map fun v => v * c`, the body of a
`do` loop, the bodies of `have` and `let`, an applied `fun s => …`. A captured variable bound there
is one parameter (`![c]`, `![s]`, tree `div (var 0) (param 0)` for `fun v => v / s`); the proof has
the goal's type `IsKernel₁ k params f` (not the unfolded `∀ vars, …`). One exception in the
*elaborated term*: a `let`-bound scalar `let s := t + t` is compiled as `param 0` with `s` in the
search, but the elaborator writes the parameter vector with the value, `![t + t]` (the implicit
arguments `k` and `params` live outside the `let` when the tactic runs, so the unifier substitutes
the value); `have s := t + t` keeps `![s]`. For code that may run on a device, bind a captured
reduction with `have`, as `softmax` (`Algorithms/LogSumExp.lean`) does.

It proves the complex predicates `IsComplexKernel₁ k rparams cparams f` (`IsComplexKernel`,
`IsComplexKernel₂`, `IsRealKernel`, `IsRealKernel₁`) the same way, with the rules of
`Kernel/Internal/Compile/ComplexRules.lean`, under the same binders; a captured scalar goes to
`rparams` or `cparams` by its type.

It runs with `maxDepth := 1000` (the default 50 would cap the nesting depth of `f`) and without
closing goals by local hypotheses. The caller's module must import `NumLean.Kernel` or
`NumLean`, which meta-import the rule procedures. -/
elab "compile_kernel" : tactic => evalCompileKernel

end NumLean
