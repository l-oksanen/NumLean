/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of `Tensor.map`, `zipWith`, `mapSum`, `mapMax`

A map is a choice between a Lean loop and a launch (`KernelOps.loopOr`). Checked on the final IR of the module that defines it
(`NumLean.CodegenCheck`), at `Float64`, for a size known at run time:

* **the loop** (`Tensor.updateLoop`, `foldLoop`) is specialised to the function: a load, the function, a store (or the operation of
  the fold), with no closure, no allocation, no boxed float and no `Nat`;
* **below the floor** a map and a zip run that loop and nothing of the launch: the first `case` is the comparison with
  `KernelOps.loopBelow`, a constant at a host scalar, and in the instructions before it and in the branch below the floor no object is
  built and nothing of the launch is called. An operand of the launch built there would hold a second reference to the tensor,
  and the loop would copy it;
* **from the floor on** the site asks, once, whether the kernel is compiled (`Host.Jit.kernelCompiled`) and launches
  it in place (`Kernel.runInPlace`), a reduction into one fresh entry (`Kernel.runNewCovered`). No closure is built there either.

A map of small tensors (`smallTensorSized`), of a map (`nested`), of a zip (`ofZip`) and of a launch (`ofLaunch`) is in place too.

The same holds for several maps in a row (`inARow`): no loop is a closure, built before the tests.

**Constant data**: a map or a sum of constant data that a later loop uses is computed once, not once per iteration (`constSum`,
`constMap`).

**Start-up**: no other constant waits for the answer whether the kernel is compiled (`complexLiteral`, `realLiteral`). Boxed constants are
computed when the program starts, so one that did would compile the kernel then.

At a size known when the code is compiled only one side is left: `mapSmall` (16 entries) has no launch, `mapLarge` (1024) no test.
-/

namespace NumLean.Tests.MapIR

open NumLean NumLean.Tensor NumLean.CodegenCheck

/-- A map with a captured scalar. -/
@[noinline] def mapSized {n : Nat} (x : Float64^[n]) (m : Float64) : Float64^[n] := x.map fun v => ROps.exp (v - m)

/-- A zip with a captured scalar. -/
@[noinline] def zipSized {n : Nat} (x y : Float64^[n]) (m : Float64) : Float64^[n] := x.zipWith (fun a b => a * m + b) y

/-- A sum with a captured scalar. -/
@[noinline] def sumSized {n : Nat} (x : @& Float64^[n]) (m : Float64) : Float64 := x.mapSum fun v => ROps.exp (v - m) * 2

/-- A complex map with a captured scalar: the storage is launched as that of the parts, which must not cost a small map. -/
@[noinline] def complexSized {n : Nat} (a : Complex64) (x : Complex64^[n]) : Complex64^[n] := x.map fun z => a * z + z

/-- A complex map with a literal, `OfScientific.ofScientific 15 true 1`: the `true` is not the answer about the kernel. -/
@[noinline] def complexLiteral {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => z / (z + (1.5 : Complex64))

/-- The same at a real scalar, the literal captured from outside the function. -/
@[noinline] def realLiteral {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  let m : Float64 := ROps.exp 1.5
  x.map fun v => v * m

/-- A map of small tensors. -/
@[noinline] def smallTensorSized {n : Nat} (x : (Float64^⟦3⟧)^[n]) : (Float64^⟦3⟧)^[n] := x.map fun v => (2.0 : Float64) • v + v

/-- A map of a map. -/
@[noinline] def nested {n : Nat} (x : Float64^[n]) : Float64^[n] := (x.map fun v => v * 2 + 1).map fun v => v * 3 + 1

/-- A map of a zip. -/
@[noinline] def ofZip {n : Nat} (x y : Float64^[n]) : Float64^[n] := (x.zipWith (fun u v => u * v + 1) y).map fun v => v * 3 + 1

/-- A map of a launch. -/
@[noinline] def ofLaunch {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  (Tensor.ofFnK fun i : Fin n => x[i] * 0.5 : Float64^[n]).map fun v => v * 3 + 1

/-- Three in a row, each with the result of the one before (the shape of `Tensor.softmax`). -/
@[noinline] def inARow {n : Nat} (x : Float64^[n + 1]) : Float64^[n + 1] :=
  have m := x.mapMax fun v => v
  have s := x.mapSum fun v => ROps.exp (v - m)
  x.map fun v => ROps.exp (v - m) / s

/-- Constant data. -/
def constData : Float64^[1024] := Tensor.ofFn fun i => i.val.toFloat

/-- A sum of constant data, used by a loop. -/
@[noinline] def constSum (_ : Unit) : Float64^[1024] :=
  let s := constData.mapSum fun v => v * v
  Tensor.ofFn fun i => constData[i] / s

/-- A map of constant data, used by a loop. -/
@[noinline] def constMap (_ : Unit) : Float64^[1024] :=
  let y := constData.map fun v => v * v + 1
  Tensor.ofFn fun i => constData[i] / y[i]

/-- A map of few entries. -/
@[noinline] def mapSmall (x : Float64^[16]) : Float64^[16] := x.map fun v => ROps.sin v + 3

/-- A map of many entries. -/
@[noinline] def mapLarge (x : Float64^[1024]) : Float64^[1024] := x.map fun v => ROps.cos v + 3

section
open Lean

/-- What a launch calls. (A constant, `…_closed_i`, is not a call: the `0` of a sum has the name of the function that first used it.) -/
meta def launchNames : List String := ["Host.Jit.", "Kernel.run", "KernelOps."]

/-- The offending instructions of `b` (following the jumps to the join points of `jps`, each once). -/
meta partial def belowViolations (jps : Std.HashMap Nat IR.FnBody) (b : IR.FnBody)
    (seen : Std.HashSet Nat := {}) : Array String × Std.HashSet Nat := Id.run do
  let mut out := #[]
  let mut seen := seen
  let mut jps := jps
  let mut b := b
  repeat
    match b with
    | .vdecl _ _ e k =>
      match e with
      | .fap c _ _ =>
        if launchNames.any (containsStr c.toString) && !containsStr c.toString "_closed_" then out := out.push s!"a call of `{c}`"
      | .pap c _ _ => out := out.push s!"a closure (pap) of `{c}`"
      | .ap .. => out := out.push "a closure application (app)"
      | .ctor i _ => if i.isRef then out := out.push s!"an object built, `{i.name}`"
      | _ => pure ()
      b := k
    | .jdecl j _ v k => jps := jps.insert j.idx v; b := k
    | .case _ _ _ alts =>
      for alt in alts do
        let (o, s') := belowViolations jps alt.body seen
        out := out ++ o; seen := s'
      break
    | .jmp j _ =>
      if seen.contains j.idx then break
      seen := seen.insert j.idx
      match jps[j.idx]? with
      | some v => b := v
      | none => break
    | .ret _ | .unreachable => break
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ k | .del _ k => b := k
  return (out, seen)

/-- Throws unless the IR of `decl` has a comparison with the floor (`Nat.decLt`, the first `case` on one) whose
branch below the floor, and the instructions before it, are free of the launch (`belowViolations`). -/
meta def assertBelowFloorPlain (decl : Name) : CoreM Unit := do
  let some (.fdecl _ _ _ body _) := IR.findEnvDecl (← getEnv) decl | throwError "no IR for {decl}"
  let mut lts : Std.HashSet Nat := {}
  let mut jps : Std.HashMap Nat IR.FnBody := {}
  let mut before := #[]
  let mut b := body
  repeat
    match b with
    | .vdecl x _ e k =>
      if let .fap c _ _ := e then
        if c == ``Nat.decLt then lts := lts.insert x.idx
      before := before.push b; b := k
    | .jdecl j _ v k => jps := jps.insert j.idx v; b := k
    | .case _ x _ alts =>
      unless lts.contains x.idx do throwError "{decl}: the first case is not on the comparison with the floor:\n{← irOf decl}"
      let some alt := alts.find? fun
          | .ctor i _ => i.name == ``Bool.true
          | .default _ => false
        | throwError "{decl}: no branch `true` of the comparison with the floor"
      -- the instructions before the comparison, then the branch below the floor
      let pre := before.foldr (init := IR.FnBody.unreachable) fun i acc =>
        match i with
        | .vdecl x ty e _ => .vdecl x ty e acc
        | _ => acc
      let (o1, _) := belowViolations jps pre
      let (o2, _) := belowViolations jps alt.body
      unless (o1 ++ o2).isEmpty do
        throwError "{decl}: below the floor: {", ".intercalate (o1 ++ o2).toList}"
      return
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ k | .del _ k => b := k
    | _ => throwError "{decl}: no comparison with the floor before the end of the function"

end

/-- The violations of the hot-path preset in the loops of the family of `decl`, and the number of loops. -/
meta def loopViolations (decl : Lean.Name) : Lean.CoreM (Array String × Nat) := do
  let isLoop (s : String) : Bool := containsStr s "updateLoop.go" || containsStr s "foldLoop.go"
  let vs ← hotPathViolations decl
  let ds ← irDeclsOfFamily decl (boxed := false) (closed := false)
  return (vs.filter isLoop, (ds.filter fun d => isLoop d.name.toString).size)

run_meta do
  for decl in [``mapSized, ``zipSized, ``sumSized, ``mapSmall] do
    let (vs, loops) ← loopViolations decl
    unless vs.isEmpty && loops > 0 do
      throwError "{decl}: {loops} loops, hot path violated:\n{"\n".intercalate vs.toList}"
  assertIRHas ``mapSized ["ElementaryCalls.exp64", "ureadFloat", "uwriteFloat"] (family := true)
  assertIRHas ``sumSized ["ElementaryCalls.exp64", "ureadFloat"] (family := true)

run_meta do
  for decl in [``mapSized, ``zipSized, ``sumSized, ``complexSized] do
    assertBelowFloorPlain decl
    unless (← countIn decl "Nat.decLt" (family := false)) == 1 do
      throwError "{decl}: expected one comparison with the floor:\n{← irOf decl}"
    -- the question is a constant of the call site, asked once
    assertIRHas decl ["Host.Jit.kernelCompiled"] (family := true)
  for decl in [``mapSized, ``zipSized, ``mapLarge, ``complexSized] do assertIRHas decl ["Kernel.runInPlace"]
  -- in place, and nothing of it into a fresh tensor: each of the maps of a chain
  for (decl, maps) in [(``mapSized, 1), (``complexSized, 1), (``smallTensorSized, 1), (``nested, 2), (``ofZip, 2), (``ofLaunch, 1)] do
    let inPlace ← countIn decl ":= NumLean.KernelLang.Kernel.runInPlace" (family := false)
    unless inPlace == maps do throwError "{decl}: {inPlace} launches in place, expected {maps}:\n{← irOf decl}"
    unless decl == ``ofLaunch do assertIRLacks decl ["Kernel.runNew"]
  assertIRHas ``sumSized ["Kernel.runNewCovered"]
  for decl in [``mapSized, ``zipSized, ``sumSized, ``complexSized, ``inARow] do assertIRLacks decl ["pap ", ":= app "]
  assertIRLacks ``mapSmall ["kernelCompiled", "Kernel.run"]
  assertIRLacks ``mapLarge ["Nat.decLt"]

run_meta do
  for decl in [``constSum, ``constMap] do
    -- a constant of the module is not a call: it has no argument
    let calls := ["Host.Jit.kernelCompiled", "Kernel.run", "foldLoop.go", "updateLoop.go"]
    let mut loops : Nat := 0
    for d in ← irDeclsOfFamily decl (boxed := false) (closed := false) do
      -- the loop itself, not the functions that the specializer made of the loop and the launch of the map (`_lam_`)
      unless containsStr d.name.toString "ofUFn.loop._at_" && !containsStr d.name.toString "_lam_" do continue
      loops := loops + 1
      for l in (toString d).splitOn "\n" do
        if calls.any (containsStr l) && !containsStr l "_closed_" && !containsStr l "def " then
          throwError "{decl}: computed again in the loop {d.name}:\n{l}"
    unless loops > 0 do throwError "{decl}: no loop of `Tensor.ofFn`"

run_meta do
  for decl in [``complexLiteral, ``realLiteral, ``complexSized, ``mapSized] do
    let ds ← irDeclsOfFamily decl (boxed := false) (closed := true)
    let isConst (d : Lean.IR.Decl) : Bool := containsStr d.name.toString "_closed_" || containsStr d.name.toString "_boxed_const"
    let answers := ds.filter fun d => isConst d && containsStr (toString d) "Host.Jit.kernelCompiled"
    unless answers.size == 1 do throwError "{decl}: {answers.size} constants ask for the kernel, expected 1"
    for d in ds do
      if isConst d && answers.any fun a => a.name != d.name && containsStr (toString d) s!"{a.name};" then
        throwError "{decl}: a constant waits for the kernel:\n{toString d}"

end NumLean.Tests.MapIR
