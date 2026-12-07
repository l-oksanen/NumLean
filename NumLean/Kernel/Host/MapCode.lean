/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Host.Ops.MapLemmas
public meta import NumLean.Kernel.Host.Ops.MapLemmas
public import NumLean.Kernel.Host.Compiled.Registry
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Codes
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Ops.ComplexMapLemmas
public import NumLean.Interface.Host.BufferTensorKernel
public import NumLean.Kernel.Host.MapAutoLemmas
public import NumLean.Interface.Host.TensorKernel

/-!
# The compiled code of `Tensor.map` and `Tensor.zipWith` at `Float32` and `Float64`

**The call path.** `x.map f` at `Float64` (`Tensor.map`, `Tensor/Operations.lean`) has two default arguments:
`compile_map` finds the tree `k` of `f` and its parameters, then `map_code` finds the code of `k`
(`MapCode₁ (Buffer Float64) k`, `Interface/TensorKernel.lean`). Here, at `Float32` and `Float64`, inside a
declaration `d`:

1. `map_code` declares the family of the kernels of the tree, `d.map_<i> : Nat → Kernel := MapExpr.mapFam k`
   (reducible, so that instance search sees the tree through it), and compiles it with `@[kernel_extern]`: the
   member for one normalised axis (`Host.mapMembers`; a layout read whole, or through one stride, is one axis), at
   the scalar of the call only. `@[kernel_extern]` declares its entry of the registry,
   `instance d.map_<i>.hasFamilyCode64 : Host.HasFamilyCode d.map_<i> Float64`;
2. then `exact inferInstance`: the instances below read the registry (`Host.HasFamilyCode (MapExpr.mapFam k) R`,
   the default instance when there is no entry) and give the run `Host.mapRunFn₁` (`mapRunFn₂`): the compiled member
   from the floor of the key `map` (`zip`) of the tuning table of the run (`Host.Tuning.current`) on, NumLean's loop
   of `f` below it and for the other numbers of axes.

No annotation by the user; the run is exactly `Vector.tensorMap f` (`Host.Lemmas.toVector_mapRunFn₁`), so the code
changes no bit. Elsewhere (a generic scalar, no declaration, a tree with free variables) `map_code` is the default
`exact inferInstance`: at `Float32`, `Float64` the run with no compiled member (NumLean's loop), at a generic scalar
`MapCode₁.none` (the known gap of `Host/Compiled/Registry.lean`).

**What it costs.** A call site at `Float64` compiles one kernel, which adds to the elaboration of the declaration
(the handler of `@[kernel_extern]`, `docs/design/kernels.md`). Two call sites with equal trees compile
twice.

The run below the floor, and for a number of axes without a compiled member, is the method of the instance
`TensorKernelOps` of the scalar (`Host/MapAuto.lean`). What a run means is `Ops.map`, `Ops.zip`
(`Kernel/Ops/Map.lean`). There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

/-- **The team word of an element-wise launch of `work` entries at `Float64`**: `Host.teamPer` with the
memory-bound end point of the schedule `axpy fast` of the build and the threads of this process. -/
@[inline] def elemTeam64 (work : Nat) : Nat :=
  teamPer (Tuning.current.f64.schedOf .axpy .fast).memory.floor
    (Tuning.current.f64.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

/-- **The team word of an element-wise launch of `work` entries at `Float32`** (see `elemTeam64`). -/
@[inline] def elemTeam32 (work : Nat) : Nat :=
  teamPer (Tuning.current.f32.schedOf .axpy .fast).memory.floor
    (Tuning.current.f32.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

/-- **The run of the map of a tree at `Float64`**: the compiled members that the registry holds, NumLean's loop
otherwise. -/
@[inline] instance instMapCode₁Float64 {nparam : Nat} (t : MapExpr Float64 1 nparam)
    [h : HasFamilyCode (MapExpr.mapFam t) Float64] : MapCode₁ (Buffer Float64) t :=
  ⟨some ⟨fun f params hk _ _ _ xs xmap hx => mapRunFn₁ t h.family mapFloor64 f params hk xs xmap hx
      elemTeam64,
    fun f params hk _ _ _ xs xmap hx => Lemmas.toVector_mapRunFn₁ t _ _ f params hk xs xmap hx⟩⟩

/-- **The run of the map of a tree at `Float32`**. -/
@[inline] instance instMapCode₁Float32 {nparam : Nat} (t : MapExpr Float32 1 nparam)
    [h : HasFamilyCode (MapExpr.mapFam t) Float32] : MapCode₁ (Buffer Float32) t :=
  ⟨some ⟨fun f params hk _ _ _ xs xmap hx => mapRunFn₁ t h.family mapFloor32 f params hk xs xmap hx
      elemTeam32,
    fun f params hk _ _ _ xs xmap hx => Lemmas.toVector_mapRunFn₁ t _ _ f params hk xs xmap hx⟩⟩

/-- **The run of the zip of a tree at `Float64`**. -/
@[inline] instance instMapCode₂Float64 {nparam : Nat} (t : MapExpr Float64 2 nparam)
    [h : HasFamilyCode (MapExpr.mapFam t) Float64] : MapCode₂ (Buffer Float64) t :=
  ⟨some ⟨fun f params hk _ _ _ _ xs xmap hx ys ymap =>
      mapRunFn₂ t h.family zipFloor64 f params hk xs xmap hx ys ymap elemTeam64,
    fun f params hk _ _ _ _ xs xmap hx ys ymap => Lemmas.toVector_mapRunFn₂ t _ _ f params hk xs xmap hx ys ymap⟩⟩

/-- **The run of the zip of a tree at `Float32`**. -/
@[inline] instance instMapCode₂Float32 {nparam : Nat} (t : MapExpr Float32 2 nparam)
    [h : HasFamilyCode (MapExpr.mapFam t) Float32] : MapCode₂ (Buffer Float32) t :=
  ⟨some ⟨fun f params hk _ _ _ _ xs xmap hx ys ymap =>
      mapRunFn₂ t h.family zipFloor32 f params hk xs xmap hx ys ymap elemTeam32,
    fun f params hk _ _ _ _ xs xmap hx ys ymap => Lemmas.toVector_mapRunFn₂ t _ _ f params hk xs xmap hx ys ymap⟩⟩


/-- **The run of the complex map of a tree at `Complex64`**: the compiled members that the registry holds (the
kernel of the tree on pairs of `Float64`), NumLean's loop otherwise. -/
@[inline] instance instCMapCode₁Complex64 {nrparam ncparam : Nat} (t : ComplexMapExpr Float64 Complex64 1 nrparam ncparam)
    [h : HasFamilyCode (ComplexMapExpr.cmapFam t) Float64] : CMapCode₁ (Buffer Complex64) t :=
  ⟨some ⟨fun f rparams cparams hk _ _ _ xs xmap hx =>
      cmapRunFn₁ t h.family (Tuning.current.c64.floor .map) f rparams cparams hk xs xmap hx,
    fun f rparams cparams hk _ _ _ xs xmap hx =>
      Lemmas.toVector_cmapRunFn₁ t _ _ f rparams cparams hk xs xmap hx⟩⟩

/-- **The run of the complex map of a tree at `Complex32`**. -/
@[inline] instance instCMapCode₁Complex32 {nrparam ncparam : Nat} (t : ComplexMapExpr Float32 Complex32 1 nrparam ncparam)
    [h : HasFamilyCode (ComplexMapExpr.cmapFam t) Float32] : CMapCode₁ (Buffer Complex32) t :=
  ⟨some ⟨fun f rparams cparams hk _ _ _ xs xmap hx =>
      cmapRunFn₁ t h.family (Tuning.current.c32.floor .map) f rparams cparams hk xs xmap hx,
    fun f rparams cparams hk _ _ _ xs xmap hx =>
      Lemmas.toVector_cmapRunFn₁ t _ _ f rparams cparams hk xs xmap hx⟩⟩

/-- **The run of the complex zip of a tree at `Complex64`**. -/
@[inline] instance instCMapCode₂Complex64 {nrparam ncparam : Nat} (t : ComplexMapExpr Float64 Complex64 2 nrparam ncparam)
    [h : HasFamilyCode (ComplexMapExpr.cmapFam t) Float64] : CMapCode₂ (Buffer Complex64) t :=
  ⟨some ⟨fun f rparams cparams hk _ _ _ _ xs xmap hx ys ymap =>
      czipRunFn₂ t h.family (Tuning.current.c64.floor .zip) f rparams cparams hk xs xmap hx ys ymap,
    fun f rparams cparams hk _ _ _ _ xs xmap hx ys ymap =>
      Lemmas.toVector_czipRunFn₂ t _ _ f rparams cparams hk xs xmap hx ys ymap⟩⟩

/-- **The run of the complex zip of a tree at `Complex32`**. -/
@[inline] instance instCMapCode₂Complex32 {nrparam ncparam : Nat} (t : ComplexMapExpr Float32 Complex32 2 nrparam ncparam)
    [h : HasFamilyCode (ComplexMapExpr.cmapFam t) Float32] : CMapCode₂ (Buffer Complex32) t :=
  ⟨some ⟨fun f rparams cparams hk _ _ _ _ xs xmap hx ys ymap =>
      czipRunFn₂ t h.family (Tuning.current.c32.floor .zip) f rparams cparams hk xs xmap hx ys ymap,
    fun f rparams cparams hk _ _ _ _ xs xmap hx ys ymap =>
      Lemmas.toVector_czipRunFn₂ t _ _ f rparams cparams hk xs xmap hx ys ymap⟩⟩

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host.MapCode

open Lean Meta Elab Lean.Elab.Tactic

/-- **`map_code` at `Float32`, `Float64` inside a declaration**: declare the family of the kernels of the tree as
`d.map_<i>`, compile it with `@[kernel_extern]` (which registers it), then `exact inferInstance`. Any other goal is
left to the default rule (`throwUnsupportedSyntax`). -/
meta def compileAt (goal : MVarId) : TacticM Unit := do
  let ty ← instantiateMVars (← goal.getType)
  -- the real trees (`MapCode₁ Ks k`: the scalar `K` is the second argument, the tree the seventh) and the complex
  -- trees (`CMapCode₁ Ks k`: the real scalar `R` is the third argument, the tree the tenth)
  let (Rarg, k, fam) ←
    if ty.isAppOfArity ``MapCode₁ 7 || ty.isAppOfArity ``MapCode₂ 7 then
      pure (ty.getAppArgs[1]!, ty.getAppArgs[6]!, ``MapExpr.mapFam)
    else if ty.isAppOfArity ``CMapCode₁ 10 || ty.isAppOfArity ``CMapCode₂ 10 then
      pure (ty.getAppArgs[2]!, ty.getAppArgs[9]!, ``ComplexMapExpr.cmapFam)
    else throwUnsupportedSyntax
  let R ← whnfR Rarg
  let some tag := (if R.isConstOf ``Float then some "64" else if R.isConstOf ``Float32 then some "32" else none)
    | throwUnsupportedSyntax
  -- the instances at the scalar are NumLean's (else the default rule: NumLean's loop of `f`)
  if ty.isAppOfArity ``MapCode₁ 7 || ty.isAppOfArity ``MapCode₂ 7 then
    unless ← Host.Attr.hostInstancesOKAt R ty.getAppArgs[2]! ty.getAppArgs[3]! ty.getAppArgs[4]! do
      throwUnsupportedSyntax
  else unless ← Host.Attr.hostInstancesOK R do throwUnsupportedSyntax
  if k.hasMVar || k.hasFVar then throwUnsupportedSyntax
  let some decl ← Term.getDeclName? | throwUnsupportedSyntax
  let decl := privateToUserName decl
  let env ← getEnv
  let mut i := 1
  while env.contains (decl ++ Name.mkSimple s!"map_{i}") do i := i + 1
  let name := decl ++ Name.mkSimple s!"map_{i}"
  let famE ← mkAppM fam #[k]
  let famTy ← inferType famE
  withExporting do
    addAndCompile (Declaration.defnDecl (mkDefinitionValEx name [] famTy famE (.abbrev) .safe [name]))
    setReducibleAttribute name
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
      Host.Attr.addKernelExtern name { members := some 1, first := 1, only := some tag, parallel := true }
  evalTactic (← `(tactic| exact inferInstance))

end NumLean.KernelLang.Host.MapCode

namespace NumLean

open Lean Elab Lean.Elab.Tactic in
/-- `map_code` at `Float32`, `Float64` inside a declaration: compile the kernel of the tree and register it
(`Host.MapCode.compileAt`). -/
elab_rules : tactic
  | `(tactic| map_code) => do NumLean.KernelLang.Host.MapCode.compileAt (← getMainGoal)

end NumLean
