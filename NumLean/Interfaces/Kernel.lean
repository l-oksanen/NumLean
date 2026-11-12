module

public import NumLean.Interfaces.Kernel.CExpr
public import NumLean.Interfaces.Kernel.Compile
public meta import NumLean.Interfaces.Kernel.Compile
public import NumLean.Interfaces.Kernel.ComplexCExpr
public import NumLean.Interfaces.Kernel.ComplexExpr
public import NumLean.Interfaces.Kernel.Expr
public import NumLean.Interfaces.Kernel.Register

/-!
# Kernel expressions

Bundles `KernelExpr` (`Kernel/Expr.lean`), its C printer (`Kernel/CExpr.lean`) and the
`compile_kernel` tactic (`Kernel/Register.lean`, `Kernel/Compile.lean`), and the two-sorted complex
kernel expression `ComplexKernelExpr`/`RealKernelExpr` (`Kernel/ComplexExpr.lean`) with its C printer (`Kernel/ComplexCExpr.lean`).

The `public meta import` of `Kernel/Compile.lean` is what lets `compile_kernel` run in the modules
that import this one: the tactic's rule procedures (`KernelExpr.compileLit`,
`KernelExpr.compileUnsupported`) run in a module only if it meta-imports their module, directly or
through a `public meta import` like this one. Callers of `compile_kernel` therefore import
`NumLean.Interfaces.Kernel` or `NumLean`.
-/

@[expose] public section
