/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Compile
public meta import NumLean.Interface.MapExpr.Compile
public import NumLean.Interface.MapExpr.Complex
public import NumLean.Interface.MapExpr.ComplexLemmas
public import NumLean.Interface.MapExpr.Basic
public import NumLean.Interface.MapExpr.BasicLemmas
public import NumLean.Interface.MapExpr.Internal.Compile.ComplexRules
public meta import NumLean.Interface.MapExpr.Internal.Compile.ComplexRules
public import NumLean.Interface.MapExpr.Internal.Compile.Meta
public import NumLean.Interface.MapExpr.Internal.Compile.Rules
public meta import NumLean.Interface.MapExpr.Internal.Compile.Rules
public import NumLean.Interface.MapExpr.Internal.Compile.Tactic
public meta import NumLean.Interface.MapExpr.Internal.Compile.Tactic
public import NumLean.Interface.MapExpr.Internal.Register

/-!
# Map expressions: the tree of an element-wise map

Bundles `MapExpr` (`Interface/MapExpr/Basic.lean`) and the
`compile_map` tactic (`Interface/MapExpr/Compile.lean`, `Interface/MapExpr/Internal/Register.lean`), and the
two-sorted complex kernel expression `ComplexMapExpr`/`RealMapExpr` (`Interface/MapExpr/Complex.lean`) with its
`compile_map` rules (`Interface/MapExpr/Internal/Compile/ComplexRules.lean`). The tree is the argument of the
classes `TensorKernelOps` and `ComplexTensorKernelOps` of `Interface/`, so it sits below them in the import order;
its kernels in the kernel language are `MapExpr.mapN` (`Kernel/Lib/MapLayout.lean`), `MapExpr.maxN`, `gmapN`
(`Kernel/Lib/MapReduce.lean`) and `ComplexMapExpr.cmapN`, `RealMapExpr.rgmapN` (`Kernel/Lib/ComplexMap.lean`).

The `public meta import`s of `Interface/MapExpr/Compile.lean` and of
`Interface/MapExpr/Internal/Compile/{Tactic,Rules,ComplexRules}.lean` are what let `compile_map` run in the
modules that import this one: the tactic's rule procedures (`MapExpr.compileLit`, `MapExpr.compileUnsupported`,
`ComplexMapExpr.compileLit`, …) run in a module only if it meta-imports their module, directly or through a
`public meta import` like this one. Callers of `compile_map` therefore import `NumLean.Interface.MapExpr` or `NumLean`.

The meta helpers that the rule procedures of the two modules share (`MapExpr.mapParam?`,
`mapLit?`, `throwMapUnsupported`, `collectMapParams`) are in
`Interface/MapExpr/Internal/Compile/Meta.lean`.
-/

@[expose] public section
