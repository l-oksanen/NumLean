module

public import NumLean.Interfaces.Kernel.CExpr
public import NumLean.Interfaces.Kernel.Compile
public meta import NumLean.Interfaces.Kernel.Compile
public import NumLean.Interfaces.Kernel.CompileMeta
public import NumLean.Interfaces.Kernel.ComplexCExpr
public import NumLean.Interfaces.Kernel.ComplexCompile
public meta import NumLean.Interfaces.Kernel.ComplexCompile
public import NumLean.Interfaces.Kernel.ComplexExpr
public import NumLean.Interfaces.Kernel.Expr
public import NumLean.Interfaces.Kernel.Register

/-!
# Kernel expressions

Bundles `KernelExpr` (`Kernel/Expr.lean`), its C printer (`Kernel/CExpr.lean`) and the
`compile_kernel` tactic (`Kernel/Register.lean`, `Kernel/Compile.lean`), and the two-sorted complex
kernel expression `ComplexKernelExpr`/`RealKernelExpr` (`Kernel/ComplexExpr.lean`) with its C printer
(`Kernel/ComplexCExpr.lean`) and its `compile_kernel` rules (`Kernel/ComplexCompile.lean`).

The `public meta import`s of `Kernel/Compile.lean` and `Kernel/ComplexCompile.lean` are what let
`compile_kernel` run in the modules that import this one: the tactic's rule procedures
(`KernelExpr.compileLit`, `KernelExpr.compileUnsupported`, `ComplexKernelExpr.compileLit`, …) run in
a module only if it meta-imports their module, directly or through a `public meta import` like this
one. Callers of `compile_kernel` therefore import `NumLean.Interfaces.Kernel` or `NumLean`.

The meta helpers that the rule procedures of the two modules share (`KernelExpr.kernelParam?`,
`kernelLit?`, `throwKernelUnsupported`, `collectKernelParams`) are in `Kernel/CompileMeta.lean`.
-/

@[expose] public section
