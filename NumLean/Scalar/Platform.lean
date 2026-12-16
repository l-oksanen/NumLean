/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import NumLean.Meta.HierarchyGraph
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float64

/-!
# The platform of a scalar

Tier 1. Host and device run different kernels for the same operation (they have different
performance characteristics), so code must be able to choose by platform; and a theorem stated at
the reals must hold on every platform. This file offers:

* `Platform`: the inductive `cpu | gpu`. There is no case for the reals.
* `HasPlatform R`: the class whose one field `platform R : Platform` is the platform the scalar `R`
  runs on. It is a parent of `RealModelOps R Rs` (`Kernel/Model.lean`), so code generic in the model,
  `{R Rs : Type} [RealModelOps R Rs]`, can select with no binder of its own. Complex code selects by
  its real scalar `R`: `ComplexModelOps R K Ks` takes the real model as an instance argument, so
  there is no second platform and no diamond.
* `Platform.select R (cpu := a) (gpu := b)`: the one combinator for a selection, lazy in both
  branches (`@[macro_inline]`, as `ite`). User code selects with it and never matches on
  `platform R`, so the automation needs rules for one function (`Scalar/PlatformLemmas.lean`).
* The instances: `Float32` and `Float64` run on the `cpu`; at `ℝ` the platform is
  `Platform.undetermined`, a value that has no code and that the logic cannot prove equal to either
  case. A device scalar (NumLeanOpenCL) gives the instance `gpu`.
* The tactic `split_platform` (with its proof obligations `Platform.Lemmas.select_of_cpu` and
  `Platform.Lemmas.select_of_gpu`) splits a goal that contains `Platform.select R a b` into the case
  `platform R = .cpu` and the case `platform R = .gpu`.

**What follows.** At a concrete scalar the selection reduces: `Platform.select Float64 a b = a` is
`rfl`, and in compiled code where the scalar is known the test and the code of the other branch are
gone (`Tests/IR/PlatformIR.lean`). At `ℝ`, and in code generic in the model, the selection does not
reduce: a theorem about code that selects by platform is stuck until both branches are proved
(`Tests/Scalar/Platform.lean`). The precision of a scalar is not part of its platform
(`ROps.machinePrec`). The design note is `docs/design/platform.md`.

The theorems are in `Scalar/PlatformLemmas.lean`, in the namespace `Platform.Lemmas`.
-/

@[expose] public section

namespace NumLean

/-- The platform that code runs on: the host (`cpu`) or a device (`gpu`). There is no case for the
reals: at `ℝ` the platform is `Platform.undetermined`, which is neither case for the logic. -/
inductive Platform where
  /-- The host: NumLean's loops and the kernels compiled to C on the host. -/
  | cpu
  /-- A device: the kernels of a device backend (NumLeanOpenCL). -/
  | gpu
  deriving DecidableEq, Repr, Inhabited

/-- `HasPlatform R`: the scalar `R` runs on the platform `platform R`. Data carried by the model: a
parent of `RealModelOps R Rs`. Read it only through `Platform.select`.

Instances: `Float32` and `Float64` (`cpu`), `ℝ` (`Platform.undetermined`); the device scalars of
NumLeanOpenCL (`gpu`). -/
@[hierarchy_graph algebra_ops]
class HasPlatform (R : Type) where
  /-- The platform of the scalar `R`. -/
  platform : Platform

export HasPlatform (platform)

/-- The selection by the platform of the scalar `R`: `cpu` on the host, `gpu` on a device. Lazy in
both branches (`@[macro_inline]`, as `ite`): where `R` is known only the code of its branch is
compiled, and in code generic in `R` it is one read of the dictionary and a branch. Use it with the
names of the branches: `Platform.select R (cpu := a) (gpu := b)`.

At `ℝ` neither branch can be taken by the logic, so a statement at `ℝ` about code that selects is
proved for both branches (`Platform.Lemmas.select_eq`, `split_platform`). -/
@[macro_inline]
def Platform.select (R : Type) [HasPlatform R] {α : Sort u} (cpu gpu : α) : α :=
  match platform R with
  | .cpu => cpu
  | .gpu => gpu

/-! ## The instances -/

/-- The platform of `ℝ`: a value with no code that the logic cannot prove equal to `cpu` or to `gpu`
(`Classical.choice` of a nonempty type is unspecified). It is a `noncomputable def` and not an
`opaque` constant: an `opaque` constant has compiled code, which `native_decide` could read. So a
theorem at `ℝ` about code that selects by platform has to prove both branches. -/
noncomputable def Platform.undetermined : Platform :=
  Classical.choice ⟨.cpu⟩

/-- `ℝ` runs on no platform the logic can name: its platform is `Platform.undetermined`. -/
noncomputable instance instHasPlatformReal : HasPlatform ℝ := ⟨Platform.undetermined⟩

/-- `Float64` runs on the host. -/
instance instHasPlatformFloat64 : HasPlatform Float64 := ⟨.cpu⟩

/-- `Float32` runs on the host. -/
instance instHasPlatformFloat32 : HasPlatform Float32 := ⟨.cpu⟩

/-! ## The tactic `split_platform`

### Proof obligations of the tactic

`split_platform` rewrites the selections of a case with these two lemmas; each needs a proof of the
platform, which exists at `Float32` and `Float64` and not at `ℝ`. -/

/-- On the `cpu` the selection is its `cpu` branch (used by `split_platform`). -/
theorem Platform.Lemmas.select_of_cpu {R : Type} [HasPlatform R] {α : Sort u}
    (h : platform R = .cpu) (a b : α) : Platform.select R a b = a := by
  simp only [Platform.select, h]

/-- On a `gpu` the selection is its `gpu` branch (used by `split_platform`). -/
theorem Platform.Lemmas.select_of_gpu {R : Type} [HasPlatform R] {α : Sort u}
    (h : platform R = .gpu) (a b : α) : Platform.select R a b = b := by
  simp only [Platform.select, h]

/-- `split_platform` splits the goal at the first `Platform.select R a b` it contains into the goal
`cpu`, with the hypothesis `h : platform R = .cpu` and every selection by `R` in the goal replaced by
its `cpu` branch, and the goal `gpu`, with `h : platform R = .gpu` and the `gpu` branches. It closes
neither goal. `split_platform with h` names the hypothesis (else it is inaccessible). -/
syntax (name := splitPlatform) "split_platform" (" with " ident)? : tactic

open Lean Elab Tactic Meta in
/-- The scalar `R` and its instance of the first `Platform.select` in `e`. -/
private meta def Platform.findSelect? (e : Expr) : Option (Expr × Expr) :=
  (e.find? fun t => t.isAppOfArity ``Platform.select 5).map fun t => (t.getArg! 0, t.getArg! 1)

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| split_platform $[with $h?]?) => do
    let goal ← instantiateMVars (← getMainTarget)
    let some (r, inst) := Platform.findSelect? goal
      | throwError "split_platform: the goal contains no `Platform.select`"
    let rStx ← Term.exprToSyntax r
    let instStx ← Term.exprToSyntax inst
    let tac ← match h? with
      | some h => `(tactic| (cases $h:ident : @HasPlatform.platform $rStx $instStx <;>
          repeat (first
            | rewrite [Platform.Lemmas.select_of_cpu $h:ident]
            | rewrite [Platform.Lemmas.select_of_gpu $h:ident])))
      | none => `(tactic| (cases h : @HasPlatform.platform $rStx $instStx <;>
          repeat (first
            | rewrite [Platform.Lemmas.select_of_cpu h]
            | rewrite [Platform.Lemmas.select_of_gpu h])))
    evalTactic tac

end NumLean
