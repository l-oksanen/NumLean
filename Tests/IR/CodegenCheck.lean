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
# Tests of the hot-path preset `assertHotPath`

Real small-tensor kernels pass; each category of the preset (constructor, allocation, float box/unbox,
`app`/`pap`, `Nat` arithmetic) fails with its own reason on a small function made for it; `allow`
lifts exactly the listed instruction; with `family := true` a violation in a `_spec` or `_lam_` copy
is found.
-/

namespace NumLean.Tests.CodegenCheck

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor NumLean.CodegenCheck

/-! ### Real kernels -/

@[noinline] def dot3 (x y : @& Float^⟦3⟧) : Float := dot x y
@[noinline] def det33 (A : @& Float^⟦3, 3⟧) : Float := A.det
@[noinline] def cross3 (u v : @& Float^⟦3⟧) : Float^⟦3⟧ := cross₃ u v

run_meta do
  assertHotPath ``dot3
  assertHotPath ``det33
  -- `cross₃` builds its result: one `ctor_`, allowed as a cold call.
  assertHotPath ``cross3 (allow := ["ctor_"])
  let vs ← hotPathViolations ``cross3
  unless vs.size == 1 && vs.all (containsStr · "constructor (ctor_)") do
    throwError "cross3: expected exactly one constructor violation, got {vs}"

/-! ### One function per category -/

/-- constructor and boxed float: a pair of floats -/
@[noinline] def pairOf (a b : Float) : Float × Float := (a * b, a + b)

/-- `app`: calling a closure argument -/
@[noinline] def applyTo (f : Float → Float) (a : Float) : Float := f a

@[noinline] def addF (a b : Float) : Float := a + b

@[noinline] def idF (f : Float → Float) : Float → Float := f

/-- `pap`: a lambda handed on as a closure (a lambda returned bare is eta-expanded) -/
@[noinline] def adder (a : Float) : Float → Float := idF fun b => addF a b

/-- `Nat` arithmetic -/
@[noinline] def natAdd (a b : Nat) : Nat := a + b

/-- allocating extern -/
@[noinline] def newBytes (n : Nat) : ByteArray := ByteArray.emptyWithCapacity n

/-- unbox of a float read from an `Array Float` -/
@[noinline] def firstOf (a : @& Array Float) : Float := a[0]!

/-- `true` iff some violation message of `decl` contains `reason` -/
meta def hasReason (decl : Lean.Name) (reason : String) (allow : List String := [])
    (family := true) : Lean.CoreM Bool := do
  return (← hotPathViolations decl allow family).any (containsStr · reason)

/-- `decl` is rejected for `reason`, and `assertHotPath` throws. -/
meta def expectViolation (decl : Lean.Name) (reason : String) : Lean.CoreM Unit := do
  unless ← hasReason decl reason do
    throwError "{decl}: no violation `{reason}`: {← hotPathViolations decl}\n\
      {← irOfFamily decl (boxed := false)}"
  let threw ← try assertHotPath decl; pure false catch _ => pure true
  unless threw do throwError "assertHotPath {decl} did not throw"

run_meta do
  expectViolation ``pairOf "constructor (ctor_)"
  expectViolation ``pairOf "box of a float"
  expectViolation ``applyTo "closure application (app)"
  expectViolation ``adder "partial application (pap)"
  expectViolation ``natAdd "Nat arithmetic"
  expectViolation ``newBytes "allocation"
  expectViolation ``firstOf "unbox of a float"

-- A violation is reported with the declaration, the reason and the instruction.
run_meta do
  let vs ← hotPathViolations ``natAdd
  unless vs.size == 1 && vs.all (containsStr · "natAdd: Nat arithmetic: let ") &&
      vs.all (containsStr · "Nat.add") do
    throwError "natAdd: unexpected report {vs}"
  let msg ← try assertHotPath ``natAdd; pure "" catch e => e.toMessageData.toString
  unless containsStr msg "natAdd" && containsStr msg "Nat arithmetic" && containsStr msg "Nat.add" do
    throwError "assertHotPath message does not name declaration, reason and instruction: {msg}"

/-! ### `allow` lifts exactly the listed instruction -/

run_meta do
  -- the allowed string lifts the `Nat.add` call only
  assertHotPath ``natAdd (allow := ["Nat.add"])
  -- another string lifts nothing
  unless (← hotPathViolations ``natAdd (allow := ["Nat.mul"])).size == 1 do
    throwError "allow := [\"Nat.mul\"] changed the violations of natAdd"
  -- `pairOf` has a constructor and float boxes: allowing `ctor_` lifts only the constructor
  let all ← hotPathViolations ``pairOf
  let some := ← hotPathViolations ``pairOf (allow := ["ctor_"])
  unless all.size == some.size + 1 && !some.any (containsStr · "ctor_") &&
      some.any (containsStr · "box of a float") do
    throwError "allow := [\"ctor_\"] on pairOf: {all} ↦ {some}"

/-! ### The family -/

/-- Specialized with the lambda `fun x => x * 2.0`: the loop becomes a `_spec` copy of the module,
with `Nat` arithmetic on the counter, while the IR of `loopSpec` itself is one call. -/
@[specialize] def iterate (f : Float → Float) (n : Nat) (acc : Float) : Float :=
  match n with
  | 0 => acc
  | n + 1 => iterate f n (f acc)

@[noinline] def loopSpec (a : Float) : Float := iterate (fun x => x * 2.0) 100 a

run_meta do
  unless (← hotPathViolations ``loopSpec (family := false)).isEmpty do
    throwError "loopSpec: its own IR should be clean:\n{← irOf ``loopSpec}"
  let vs ← hotPathViolations ``loopSpec (family := true)
  unless vs.any (fun v => containsStr v "spec_" && containsStr v "Nat arithmetic") do
    throwError "loopSpec: the violation in the `_spec` copy is not found: {vs}"
  -- the `_closed_` constant of the copy is not walked, `assertHotPath` throws on the copy
  let threw ← try assertHotPath ``loopSpec; pure false catch _ => pure true
  unless threw do throwError "assertHotPath loopSpec did not throw"
  -- allowing the `Nat` calls of the copy lifts them
  assertHotPath ``loopSpec (allow := ["Nat."])

@[noinline] def viaPair (f : Float → Float × Float) (a : Float) : Float := (f a).1

/-- The closure body is a `_lam_` copy that builds a pair. -/
@[noinline] def lamHost (a : Float) : Float := viaPair (fun b => (b * a, b)) a

run_meta do
  let vs ← hotPathViolations ``lamHost (family := true)
  unless vs.any (fun v => containsStr v "_lam_" && containsStr v "constructor (ctor_)") do
    throwError "lamHost: the violation in the `_lam_` copy is not found: {vs}"
  unless (← hotPathViolations ``lamHost (family := false)).all
      (fun v => !containsStr (v.splitOn ": ").head! "_lam_") do
    throwError "lamHost: family := false walked a copy"

end NumLean.Tests.CodegenCheck
