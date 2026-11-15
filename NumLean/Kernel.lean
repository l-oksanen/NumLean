module

public import NumLean.Kernel.CExpr
public import NumLean.Kernel.Compile
public meta import NumLean.Kernel.Compile
public import NumLean.Kernel.ComplexCExpr
public import NumLean.Kernel.ComplexExpr
public import NumLean.Kernel.ComplexExprLemmas
public import NumLean.Kernel.Expr
public import NumLean.Kernel.ExprLemmas
public import NumLean.Kernel.Internal.Compile.ComplexRules
public meta import NumLean.Kernel.Internal.Compile.ComplexRules
public import NumLean.Kernel.Internal.Compile.Meta
public import NumLean.Kernel.Internal.Compile.Rules
public meta import NumLean.Kernel.Internal.Compile.Rules
public import NumLean.Kernel.Internal.Compile.Tactic
public meta import NumLean.Kernel.Internal.Compile.Tactic
public import NumLean.Kernel.Internal.Register

/-!
# Kernel expressions

Bundles `KernelExpr` (`Kernel/Expr.lean`), its C printer (`Kernel/CExpr.lean`) and the
`compile_kernel` tactic (`Kernel/Compile.lean`, `Kernel/Internal/Register.lean`), and the two-sorted complex
kernel expression `ComplexKernelExpr`/`RealKernelExpr` (`Kernel/ComplexExpr.lean`) with its C printer
(`Kernel/ComplexCExpr.lean`) and its `compile_kernel` rules (`Kernel/Internal/Compile/ComplexRules.lean`).

The `public meta import`s of `Kernel/Compile.lean` and of `Kernel/Internal/Compile/{Tactic,Rules,ComplexRules}.lean` are what let
`compile_kernel` run in the modules that import this one: the tactic's rule procedures
(`KernelExpr.compileLit`, `KernelExpr.compileUnsupported`, `ComplexKernelExpr.compileLit`, …) run in
a module only if it meta-imports their module, directly or through a `public meta import` like this
one. Callers of `compile_kernel` therefore import `NumLean.Kernel` or `NumLean`.

The meta helpers that the rule procedures of the two modules share (`KernelExpr.kernelParam?`,
`kernelLit?`, `throwKernelUnsupported`, `collectKernelParams`) are in `Kernel/Internal/Compile/Meta.lean`.
-/

@[expose] public section
