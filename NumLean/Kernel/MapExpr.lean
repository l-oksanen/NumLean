module

public import NumLean.Kernel.MapExpr.C
public import NumLean.Kernel.MapExpr.Compile
public meta import NumLean.Kernel.MapExpr.Compile
public import NumLean.Kernel.MapExpr.ComplexC
public import NumLean.Kernel.MapExpr.Complex
public import NumLean.Kernel.MapExpr.ComplexLemmas
public import NumLean.Kernel.MapExpr.Basic
public import NumLean.Kernel.MapExpr.BasicLemmas
public import NumLean.Kernel.MapExpr.Internal.Compile.ComplexRules
public meta import NumLean.Kernel.MapExpr.Internal.Compile.ComplexRules
public import NumLean.Kernel.MapExpr.Internal.Compile.Meta
public import NumLean.Kernel.MapExpr.Internal.Compile.Rules
public meta import NumLean.Kernel.MapExpr.Internal.Compile.Rules
public import NumLean.Kernel.MapExpr.Internal.Compile.Tactic
public meta import NumLean.Kernel.MapExpr.Internal.Compile.Tactic
public import NumLean.Kernel.MapExpr.Internal.Register

/-!
# Map expressions: the tree of an element-wise map

Bundles `MapExpr` (`Kernel/MapExpr/Basic.lean`), its C printer (`Kernel/MapExpr/C.lean`) and the
`compile_map` tactic (`Kernel/MapExpr/Compile.lean`, `Kernel/MapExpr/Internal/Register.lean`), and the two-sorted complex
kernel expression `ComplexMapExpr`/`RealMapExpr` (`Kernel/MapExpr/Complex.lean`) with its C printer
(`Kernel/MapExpr/ComplexC.lean`) and its `compile_map` rules (`Kernel/MapExpr/Internal/Compile/ComplexRules.lean`).

The `public meta import`s of `Kernel/MapExpr/Compile.lean` and of `Kernel/MapExpr/Internal/Compile/{Tactic,Rules,ComplexRules}.lean` are what let
`compile_map` run in the modules that import this one: the tactic's rule procedures
(`MapExpr.compileLit`, `MapExpr.compileUnsupported`, `ComplexMapExpr.compileLit`, …) run in
a module only if it meta-imports their module, directly or through a `public meta import` like this
one. Callers of `compile_map` therefore import `NumLean.Kernel.MapExpr` or `NumLean`.

The meta helpers that the rule procedures of the two modules share (`MapExpr.mapParam?`,
`mapLit?`, `throwMapUnsupported`, `collectMapParams`) are in `Kernel/MapExpr/Internal/Compile/Meta.lean`.
-/

@[expose] public section
