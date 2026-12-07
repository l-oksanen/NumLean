/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Work-group programs call kernel functions

A work-group program (`kernel% … items … => …`) calls functions declared by `kernel_fn`, as a per-element
kernel does. Every call is a statement of the step it occurs in: its arguments and its result are locals of a
block that ends with the statement of the call, so they are no private variables of the work item.

* `sqAdd`, `cube`: two kernel functions (one with a local and a call of the other);
* `wgCalls`: calls in the value of a declaration of a step, in the value of a store to a shared array (two
  calls), in a loop of the whole group, nested in a branch, in a loop of a step, and in the value of a store to
  the output;
* `wgOne_stores`: in every model, the group `g` of a program with one call stores the specification of the
  function (the proof unfolds the step and the implementation of the function);
* a call in a bound of a loop of the whole group is an error (pinned);
* `run`: the stores of `wgCalls` by the reference semantics on host data, against plain Lean.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.WorkgroupCalls

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `a * a + b`. -/
kernel_fn sqAdd (a : real) (b : real) : real where
  spec := a * a + b
  impl := return a * a + b
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    rfl

/-- `a * a * a`, with a local and a call of `sqAdd`. -/
kernel_fn cube (a : real) : real where
  spec := (a * a + 0) * a
  impl :=
    let z : real := 0
    let s := sqAdd(a, z)
    return s * a
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    simp only [Stmt.eval, KFun.correct, Expr.eval, Env.set, Env.get, Vars.vals, RBin.eval]
    rfl

/-- A program with calls in every position. -/
def wgCalls : Kernel := kernel% (a : real) [x] -> [out] shared [s[4]] items 4 =>
  let v := sqAdd(x[gid * 4 + lid], a)
  let mut acc : real := 0
  s[lid] := sqAdd(v, 1.0) + sqAdd(a, v)
  syncgroup
  for t in [0:2] do
    acc := acc + sqAdd(s[(lid + t) % 4], real(t))
    syncgroup
  if lid < 2 then
    acc := sqAdd(acc, cube(v))
  for k in [0:3] do
    acc := acc + cube(real(k)) * 0.125
  out[gid * 4 + lid] := sqAdd(acc, sqAdd(v, a))

/-- One call, in the value of the store to the output. -/
def wgOne : Kernel := kernel% (a : real) [x] -> [out] items 1 =>
  out[gid] := sqAdd(x[gid], a)

/--
error: a bound of a loop of the whole group cannot call a kernel function: it is computed outside the steps, by no work item
-/
#guard_msgs in
example : Kernel := kernel% (a : real) (n : int) [x] -> [out] shared [s[4]] items 4 =>
  for t in [0 : n + int(sqAdd(a, a))] do
    s[lid] := x[gid * 4 + lid]
    syncgroup
  out[gid * 4 + lid] := s[lid]

section Theorems

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

open NumLean.KernelLang.Prog.Lemmas

/-- **The group `g` of `wgOne` stores the specification of the function it calls**, in every model. -/
theorem wgOne_stores (a : R) (x : BufView R .real) (n g : Nat) :
    (wgOne.evalGroup (R := R) (a, ()) (x, ()) [n] g).flatMap (Write.scalarsAt 0)
      = [((g : Int), x.read g * x.read g + a)] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [wgOne, eval_seq, eval_skip]
  rw [out_eval_step]
  simp [Stmt.writes, Stmt.eval, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, Expr.loadN, stepCtx, Var.idx,
    List.finRange_succ, axesSize, Bufs.get, Bufs.append, RBin.eval, Env.get, Env.set, Env.append, sqAdd]

end Theorems

/--
info: 'NumLean.Tests.KernelLang.WorkgroupCalls.wgOne_stores' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms wgOne_stores

/-- `wgCalls` in plain Lean: the value of the work item `l` of the group `g`. -/
def refCalls (a : Float64) (xs : Array Float64) (g l : Nat) : Float64 := Id.run do
  let sq (p q : Float64) : Float64 := p * p + q
  let cb (p : Float64) : Float64 := (p * p + 0) * p
  let v (l : Nat) : Float64 := sq (xs.getD (g * 4 + l) 0) a
  let s (l : Nat) : Float64 := sq (v l) 1.0 + sq a (v l)
  let mut acc : Float64 := 0
  for t in [0:2] do
    acc := acc + sq (s ((l + t) % 4)) (Float.ofNat t)
  if l < 2 then acc := sq acc (cb (v l))
  for k in [0:3] do
    acc := acc + cb (Float.ofNat k) * 0.125
  return sq acc (sq (v l) a)

def run : IO Unit := do
  let groups := 3
  let a : Float64 := 0.625
  let xs : Array Float64 := Array.ofFn fun i : Fin (4 * groups) => Util.g64 8 i.val
  let x : BufView Float64 .real := { size := xs.size, get := fun j => xs.getD j 0 }
  let ws := wgCalls.outStores (R := Float64) (a, ()) (x, ()) [groups] 0
  let want : List (Int × Float64) := (List.range (4 * groups)).map fun (i : Nat) =>
    (Int.ofNat i, refCalls a xs (i / 4) (i % 4))
  check (ws.length == want.length) s!"WorkgroupCalls: {ws.length} stores, {want.length} expected"
  for (w, r) in ws.zip want do
    check (w.1 == r.1 && w.2.toBits == r.2.toBits) s!"WorkgroupCalls: at {r.1}: {w.2} and {r.2}"
  -- the calls add no private variable: `v` and `acc` only
  let rec privs : {d : Nat} → {Γ : List Ty} → Prog wgCalls.sig wgCalls.shared d Γ → Nat
    | _, _, .letMut _ rest => 1 + privs rest
    | _, _, _ => 0
  check (privs wgCalls.body == 2) s!"WorkgroupCalls: {privs wgCalls.body} private variables"

#eval run

end NumLean.Tests.KernelLang.WorkgroupCalls
