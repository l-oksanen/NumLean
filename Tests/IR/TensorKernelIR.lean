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
# IR of the host `Tensor.map`

The example `fun v => 2 * ROps.sin v + ROps.exp v` through `Tensor.map` at `Float64^[1024]` **through NumLean's
loop** (the code argument `MapCode₁.none`: the instance `TensorKernelOps (Buffer Float64) Float64`), and
`Tensor.mapSum` of `ROps.exp (v - m)`, checked on the final IR of the module that defines the kernel
(`NumLean.CodegenCheck`):

* no `MapExpr` is evaluated anywhere in the family (the function and its `_spec`/`_redArg` copies): the loop
  runs `f`; the tree is a closed constant, made once, that only the branch of the JIT receives;
* there is no closure application (`app`) and no partial application (`pap`), and no float is boxed
  or unboxed: `f` is specialized into the loops, which call `Float.sin`/`Float.exp` directly (by their twins, `ElementaryCalls.sin64`/`exp64`);
* the layout test of `Buffer.tensorMap` (`layoutCount`, `layoutContiguous`, offset) is a few `USize`
  comparisons on the constant `Layout.id` once per call, outside the loops;
* the whole-storage layout runs `Buffer.mapInPlace` (`mapUIdx.loop`, the exclusive input is updated
  in place) or, for a shared input, writes into fresh uninitialised memory (`ofUFn.loop`).

The only instructions allowed by the hot-path preset are the two `Nat` operations that size the
fresh buffer of the shared case, `Nat.shiftRight` (byte size to element count) and `Nat.mul`
(element count to byte size), and the comparison with the floor of the tuning key `map` (`Nat.decLt`): one each per
call, in the function body, never in a loop. From the floor on, the instance runs the kernel of the tree by the JIT
(`Host.Jit.mapJit`, `Kernel/Host/Jit/Map.lean`): one call of a function that is neither inlined nor specialized, so
nothing of the launch is in the family here.

`mapUser` is the map as a user writes it, with the code that `map_code` compiled at the call site: its family has
both branches, the loop above (below the floor of the tuning key `map`) and the launch of the compiled member
(`Host.Compiled.runInPlace`, the general launch: its test and its call are once per call, not per entry).
-/

namespace NumLean.Tests.TensorKernelIR

open NumLean NumLean.Tensor NumLean.CodegenCheck

/-- Owned argument: the in-place path (`isExclusiveUnsafe`) and the fresh-memory path (shared). -/
@[noinline] def mapSinExp (x : Float64^[1024]) : Float64^[1024] :=
  x.map (fun v => 2 * ROps.sin v + ROps.exp v) (c := MapCode₁.none _)

/-- Borrowed argument: the input is shared with the caller, so the call `inc`s it. The terms are
swapped so that the compiler's specializations are not shared with `mapSinExp` (the family of a
declaration is found by name). -/
@[noinline] def mapBorrowed (x : @& Float64^[1024]) : Float64^[1024] :=
  x.map (fun v => ROps.exp v + 2 * ROps.sin v) (c := MapCode₁.none _)

/-- A map-reduction with a captured scalar; it writes nothing. -/
@[noinline] def mapSumExp (x : @& Float64^[1024]) (m : Float64) : Float64 :=
  x.mapSum fun v => ROps.exp (v - m)

run_meta do
  for decl in [``mapSinExp, ``mapBorrowed] do
    -- Cold calls: sizing the fresh buffer of the shared case, once per call outside the loops. The family includes
    -- the loop out of line (`Host.Jit.mapLoopFar`: from the floor on, when the JIT has no body), checked too, with
    -- one exemption: its element count `ByteArray.size / elemSize` is a `Nat.div` (the element size reaches the copy
    -- as an argument, where the inline loop has the constant shift), once per call, before the loops.
    let all ← hotPathViolations decl (allow := ["Nat.shiftRight", "Nat.mul", "Nat.decLt"])
    let far := all.filter fun v => containsStr v "LoopFar" && containsStr v ":= Nat.div "
    let vs := if far.size ≤ 1 then all.filter (!far.contains ·) else all
    unless vs.isEmpty do throwError "hot path of {decl} violated:\n{"\n".intercalate vs.toList}"
    -- The tree is not evaluated, in the function or its `_spec`/`_redArg` copies (it is a closed constant, made
    -- once, which the branch of the JIT receives).
    assertIRLacks decl ["MapExpr.eval"] (family := true)
    -- The loops call the scalar `sin` and `exp` directly.
    assertIRHas decl ["ElementaryCalls.sin64", "ElementaryCalls.exp64"] (family := true)
    -- Both paths of `Buffer.mapInPlace` are specialized loops: in place and fresh memory.
    assertIRHas decl ["Buffer.mapUIdx.loop", "Buffer.ofUFn.loop", "isExclusiveUnsafe"]
      (family := true)
    -- The `Nat` operations are in the function body only: one of each per call (one copy of the loop below the
    -- floor; the copy out of line, `mapLoopFar`, is a function of its own).
    unless (← countIn decl "Nat.shiftRight" (family := false)) == 1 &&
        (← countIn decl "Nat.mul" (family := false)) == 1 do
      throwError "{decl}: expected exactly one Nat.shiftRight and one Nat.mul in the function"

run_meta do
  -- The reduction has nothing cold at all.
  assertHotPath ``mapSumExp
  assertIRLacks ``mapSumExp ["MapExpr.eval"] (family := true)
  assertIRHas ``mapSumExp ["ElementaryCalls.exp64", "Float.sub", "Float.add"] (family := true)

/-- The map as a user writes it: the code of `map_code`. Declared after the checks above: the compiler shares closed
terms between the families of equal specialisations, and the family of a declaration is found by name. -/
@[noinline] def mapUser (x : Float64^[1024]) : Float64^[1024] :=
  x.map fun v => ROps.sin v * 2 + ROps.exp v

run_meta do
  -- The user's map: the loop and the launch of the compiled member, and no evaluation of the tree.
  assertIRHas ``mapUser ["Buffer.mapUIdx.loop", "ElementaryCalls.sin64", "Compiled.runInPlace"] (family := true)
  assertIRLacks ``mapUser ["MapExpr.eval"] (family := true)

/-! ### Below the floor: the loop, and nothing of the JIT

A map or a zip of the host floats below the floor of its tuning key costs what it costs without the JIT, plus one
comparison (`Host.Jit.mapBImpl`, `zipBImpl`). Checked on the structured IR of each call site: the first `case` on a
`Nat.decLt` (the comparison with the floor; at a site of a constant size, the floor being a constant too, the
compiler computes it once: a closed constant of type `u8` of the site, whose IR mentions `mapFloor`, `zipFloor` or
`Nat.decLt`), the instructions before it and its branch `true` (below the floor,
with the join points it jumps to) have no call of the JIT's decision or launch (`mapServed`, `zipServed`,
`kernelServed`, `mapKernelOf`, `zipKernelOf`, `mapJit`, `zipJit`) and no closure built or applied (`pap`, `app`):
the tree and the parameters of the JIT are built in the other branch only. The sites: a map and a zip through
NumLean's loop (`MapCode.none`), a map whose tree has a parameter of the call (`exp (v - m)`, the shape of
`Tensor.softmax`: its parameters are a closure), and the same map and zip with the code of `map_code`, whose own
test of the same floor comes first (the instance's test is then known: no second lookup, no second branch). -/

section
open Lean

/-- The forbidden callees below the floor. -/
meta def jitNames : List String :=
  ["mapServed", "zipServed", "kernelServed", "mapKernelOf", "zipKernelOf", "mapJit", "zipJit"]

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
      | .fap c _ =>
        if jitNames.any (containsStr c.toString) then out := out.push s!"a call of `{c}`"
      | .pap c _ => out := out.push s!"a closure (pap) of `{c}`"
      | .ap .. => out := out.push "a closure application (app)"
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
branch below the floor, and the instructions before it, are free of the JIT (`belowViolations`). -/
meta def assertBelowFloorPlain (decl : Name) : CoreM Unit := do
  let some (.fdecl _ _ _ body _) := IR.findEnvDecl (← getEnv) decl | throwError "no IR for {decl}"
  let mut lts : Std.HashSet Nat := {}
  let mut jps : Std.HashMap Nat IR.FnBody := {}
  let mut before := #[]
  let mut b := body
  repeat
    match b with
    | .vdecl x ty e k =>
      -- the comparison, or its value when the size is a constant too (the compiler computes it once: a closed
      -- constant of type `u8` whose IR is the comparison with the floor)
      if let .fap c _ := e then
        if c == ``Nat.decLt then lts := lts.insert x.idx
        else if containsStr c.toString "_closed_" && ty == .uint8 then
          let ir ← irOf c
          if ["mapFloor", "zipFloor", "Nat.decLt"].any (containsStr ir ·) then lts := lts.insert x.idx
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

/-- A zip through NumLean's loop. -/
@[noinline] def zipPlain (x y : Float64^[1024]) : Float64^[1024] :=
  x.zipWith (fun a b => a * b + a) y (c := MapCode₂.none _)

/-- A map whose tree has a parameter of the call (`m`): the shape of `Tensor.softmax`. -/
@[noinline] def mapParam (x : Float64^[1024]) (m : Float64) : Float64^[1024] :=
  x.map (fun v => ROps.exp (v - m)) (c := MapCode₁.none _)

/-- The map with a parameter, with the code of `map_code`. -/
@[noinline] def mapParamUser (x : Float64^[1024]) (m : Float64) : Float64^[1024] :=
  x.map fun v => ROps.exp (v - m) * 2

/-- A map with a parameter through NumLean's loop, of a size known at run time. -/
@[noinline] def mapSized {n : Nat} (x : Float64^[n]) (m : Float64) : Float64^[n] :=
  x.map (fun v => ROps.exp (v - m)) (c := MapCode₁.none _)

/-- A zip with a parameter through NumLean's loop, of a size known at run time. -/
@[noinline] def zipSized {n : Nat} (x y : Float64^[n]) (m : Float64) : Float64^[n] :=
  x.zipWith (fun a b => a * m + b) y (c := MapCode₂.none _)

/-- The zip with the code of `map_code`. -/
@[noinline] def zipUser (x y : Float64^[1024]) : Float64^[1024] :=
  x.zipWith (fun a b => a * b - b) y

run_meta do
  for decl in [``mapSinExp, ``mapBorrowed, ``zipPlain, ``mapParam, ``mapParamUser, ``mapUser, ``zipUser] do
    assertBelowFloorPlain decl
  -- not vacuous: from the floor on, the sites through NumLean's loop ask the JIT
  -- (`mapServed` of closed arguments may be a constant of the family, computed once on first use)
  for decl in [``mapSinExp, ``mapParam] do assertIRHas decl ["mapServed", "mapJit", "mapLoopFar"] (family := true)
  assertIRHas ``zipPlain ["zipServed", "zipJit", "zipLoopFar"] (family := true)
  -- the floor is a constant (`mapFloor64`, `zipFloor64`): no lookup of the table, and one comparison per site, also
  -- where `map_code` and the instance compare with the same floor (the compiler shares it)
  for decl in [``mapSinExp, ``zipPlain, ``mapParam, ``mapParamUser, ``mapUser, ``zipUser] do
    unless (← countIn decl "Tuning.Table.floor" (family := false)) == 0 do
      throwError "{decl}: expected no lookup of the table:\n{← irOf decl}"
  -- through the instance, the comparison with the floor is the only `Nat` comparison of the function (none at a
  -- site of a constant size: the compiler computed it), exactly one at a site of a size known at run time
  for decl in [``mapSinExp, ``zipPlain, ``mapParam] do
    unless (← countIn decl "Nat.decLt" (family := false)) ≤ 1 do
      throwError "{decl}: expected at most one comparison with the floor:\n{← irOf decl}"
  for decl in [``mapSized, ``zipSized] do
    assertBelowFloorPlain decl
    unless (← countIn decl "Nat.decLt" (family := false)) == 1 do
      throwError "{decl}: expected one comparison with the floor:\n{← irOf decl}"

end NumLean.Tests.TensorKernelIR
