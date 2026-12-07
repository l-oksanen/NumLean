/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import NumLean
public meta import NumLean
public import NumLean.Kernel.Host.Ops.RealAction
public meta import NumLean.Kernel.Host.Ops.RealAction

/-!
# The code of the callers of a launch on the operands

Checks on the Lean IR (`NumLean/Meta/CodegenCheck.lean`) of code that calls the launches `X.launch<p>`,
`X.launchIn<p>` that `@[kernel_extern]` writes (`NumLean/Kernel/Host/Extern/Attr.lean`), at `Float64`, **as a user's
code compiles them**: **no closure is built and no float is boxed** on the path that runs the C, and no tuple or
list is built. `Tests/Kernel/Host/DirectIR.lean` checks the launches alone; here the launches are inlined into
code that branches before them, where the compiler can share the four calls of the C between the branches as
closures (the scalar boxed into them): the calls of the C are one function of their own, `X.callV<p>`
(`X.callVIn<p>` for an update in place), called with every argument.

* `callerScal`, `callerAxpy`: the launches of the real action on the flat storage of a `Complex64` tensor
  (`Complex64.realScalK`, `realAxpyK`, `Host/Lib/RealAction.lean`): a branch (the reinterpretation of the
  storage) before the launch;
* `opsScal`, `opsAxpy`, `opsDot`: the operations of `Host.Direct` over a layout of one axis, at `Float64`
  (`Host.Ops.scalDirect`, `axpyDirect`, `dotByChunksDirect` with `Host.codes64`, `Host.chunkCodes64`): the launch on the operands, and
  the launch through the tuples for a layout that the launch on the operands does not serve, in a function of its
  own;
* `instScal`, `instAxpy`, `instDot`, `instGemv`: the methods of the instance `TensorRingOps (Buffer Float64)
  Float64` over layouts of one axis (a matrix for `instGemv`): NumLean's loops below the thresholds, the compiled
  kernels from them on (`Host.tensorRingOpsAuto64`);
* `instScalAny`, `instAxpyAny`: the same methods for a shape that the caller does not know: the case of one axis
  (`Host.leafSplit`) builds nothing; the closure of the walk over several axes is built in the other case only,
  after the test of the shape.

What the preset `assertHotPath` forbids and these functions do, allowed by name: the arithmetic on natural
numbers and integers of the straight-line test of a launch (exact), and the shape of one axis
(`HTuple.leaf n`) that `opsDot` and `instDot` build for the launch through the tuples and for NumLean's loop.
The check is of each function itself (`family := false`): the functions it calls on the cold paths (the
semantics, the test that interprets the plan, a launch through the tuples, the copy of a shared storage: `slowP64`,
`testCold64`, `axpy`, `dotByChunks`, `copyToPairs`, …) are functions of their own. The calls of the C are checked too:
`X.callV<p>` and `X.callVIn<p>` build no object and no closure and box no float.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.CallerIR

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.CodegenCheck

/-- `y := a y` on a `Complex64` tensor, by the kernel on its flat storage. -/
@[noinline] def callerScal {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := Complex64.realScalK a y

/-- `y := a x + y` on `Complex64` tensors, by the kernel on their flat storage. -/
@[noinline] def callerAxpy {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Complex64.realAxpyK a x y

/-- `Host.Ops.scalDirect` at `Float64` over a layout of one axis. -/
@[noinline] def opsScal {n : Nat} (a : Float64) (l : @& Layout h(n) h(n)) (hl : l.Injective) (y : Float64^[n]) :
    Float64^[n] :=
  Host.Ops.scalDirect Host.codes64 a y l hl

/-- `Host.Ops.axpyDirect` at `Float64` over layouts of one axis. -/
@[noinline] def opsAxpy {n m : Nat} (a : Float64) (xl : @& Layout h(n) h(n)) (yl : @& Layout h(n) h(m))
    (hl : yl.Injective) (x : @& Float64^[n]) (y : Float64^[m]) : Float64^[m] :=
  Host.Ops.axpyDirect Host.codes64 a x xl y yl hl

/-- `Host.Ops.dotByChunksDirect` at `Float64` over layouts of one axis. -/
@[noinline] def opsDot {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float64^[n]) : Float64^[1] :=
  Host.Ops.dotByChunksDirect Host.chunkCodes64 x l y l

/-- The method `tensorScal` of the instance at `Float64`, over a layout of one axis. -/
@[noinline] def instScal {n : Nat} (a : Float64) (l : @& Layout h(n) h(n)) (hl : l.Injective) (y : Float64^[n]) :
    Float64^[n] :=
  TensorRingOps.tensorScal a y l hl

/-- The method `tensorAxpy` of the instance at `Float64`, over layouts of one axis. -/
@[noinline] def instAxpy {n : Nat} (a : Float64) (l : @& Layout h(n) h(n)) (hl : l.Injective) (x : @& Float64^[n])
    (y : Float64^[n]) : Float64^[n] :=
  TensorRingOps.tensorAxpy a x l y l hl

/-- The method `tensorDot` of the instance at `Float64`, over layouts of one axis. -/
@[noinline] def instDot {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float64^[n]) : Float64 :=
  TensorRingOps.tensorDot x l y l

/-- The method `tensorGemv` of the instance at `Float64`, for a matrix. -/
@[noinline] def instGemv {n : Nat} (m : @& Layout h(n, n) h(n * n)) (l : @& Layout h(n) h(n)) (hl : l.Injective)
    (A : @& Float64^[n * n]) (x : @& Float64^[n]) (y : Float64^[n]) : Float64^[n] :=
  TensorRingOps.tensorGemv false 1 (some 1) A m x l y l hl

/-- The method `tensorScal` of the instance at `Float64`, for a shape the caller does not know. -/
@[noinline] def instScalAny {r : Rank} {shape : Shape r} {n : Nat} (a : Float64) (l : @& Layout shape h(n))
    (hl : l.Injective) (y : Float64^[n]) : Float64^[n] :=
  TensorRingOps.tensorScal a y l hl

/-- The method `tensorAxpy` of the instance at `Float64`, for a shape the caller does not know. -/
@[noinline] def instAxpyAny {r : Rank} {shape : Shape r} {n : Nat} (a : Float64) (l : @& Layout shape h(n))
    (hl : l.Injective) (x : @& Float64^[n]) (y : Float64^[n]) : Float64^[n] :=
  TensorRingOps.tensorAxpy a x l y l hl

/-- `assertHotPath` on `decl` and on its copy without the arguments that are only types (`decl._redArg`), when
the compiler made one: the function itself, not the functions it calls. -/
meta def assertHot (decl : Lean.Name) (allow : List String) : Lean.CoreM Unit := do
  assertHotPath decl (allow := allow) (family := false)
  let r := decl ++ `_redArg
  if (Lean.IR.findEnvDecl (← Lean.getEnv) r).isSome then
    assertHotPath r (allow := allow) (family := false)

/-- `assertIRLacks` on the IR of `decl` without the names of closed constants (`…_closed_<k>`): such a constant
runs once, at initialization, and the compiler shares it between functions under the name of the
specialization that made it first (a name that may contain `Plan.test` though the constant is a number). -/
meta def assertLacks (decl : Lean.Name) (needles : List String) : Lean.CoreM Unit := do
  let ir ← irOf decl
  let words := (ir.split (fun c => c == ' ' || c == '\n' || c == ';' || c == '(' || c == ')')).toList.map (·.toString)
  let kept := " ".intercalate (words.filter fun w => !containsStr w "_closed_")
  for s in needles do
    if containsStr kept s then throwError "IR of {decl} mentions `{s}`:\n{ir}"

run_meta do
  for d in [``callerScal, ``callerAxpy, ``opsScal, ``opsAxpy, ``opsDot, ``instScal, ``instAxpy, ``instDot,
      ``instGemv] do
    assertHot d ["Nat.", "Int.", "ctor_1[NumLean.HTuple.leaf]", "ctor_2[NumLean.HTuple.prod]"]
  -- for a shape the caller does not know, the closure of the walk over several axes (and the float boxed into
  -- it) is built once, in the case of several axes: after the test of the shape, not before it
  for d in [``instScalAny, ``instAxpyAny] do
    let ir ← irOf (d ++ `_redArg)
    let some c := (ir.splitOn "case ").head?.map (·.length) | throwError "{d}: no case"
    let some p := (ir.splitOn "pap ").head?.map (·.length) | throwError "{d}: no pap"
    unless c < p && (ir.splitOn "pap ").length == 2 do
      throwError "{d}: the closure is built before the test of the shape, or more than once:\n{ir}"
  -- the calls of the C are one call of a function of its own, with every argument
  assertIRHas ``callerScal ["scalFlatS.callVIn64"] (family := true)
  assertIRHas ``callerAxpy ["axpyFlatS.callVIn64"] (family := true)
  assertIRHas ``opsAxpy ["updN.axpy.m1.callVIn64", "updN.axpy.m1.slowP64", "updN.axpy.m1.testCold64"] (family := true)
  assertIRHas ``opsScal ["scalN.m1.callVIn64"] (family := true)
  assertIRHas ``opsDot ["dotChunkN4.m1.callV64"] (family := true)
  for d in [``callerScal, ``callerAxpy, ``opsScal, ``opsAxpy, ``opsDot] do
    assertLacks d ["Plan.test", "polyVal", "condsOK", "bufReal", "paramReal", "intAt", "Prod.mk", "List.cons"]
    let r := d ++ `_redArg
    if (Lean.IR.findEnvDecl (← Lean.getEnv) r).isSome then
      assertLacks r ["Plan.test", "polyVal", "condsOK", "bufReal", "paramReal", "intAt", "Prod.mk", "List.cons"]
  -- the generated `callV<p>`, `callVIn<p>` themselves: no object, closure or boxed float
  for d in [``scalFlatS.callVIn64, ``axpyFlatS.callVIn64, ``updN.axpy.m1.callVIn64, ``updN.axpy.m1.callV64,
      ``dotChunkN4.m1.callV64] do
    assertHot d ["Nat.", "Int."]

end NumLean.Tests.KernelLang.Host.CallerIR
