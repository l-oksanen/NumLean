/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Index
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Lemmas about the indices of a launch

In the namespace `Expr.Lemmas`, what the indices of the work item of a launch with two axes (`@[iy < ny, ix < nx]`)
evaluate to: `eval_gaxis_two_zero` (`iy` is `gid / nx`) and `eval_gaxis_two_one` (`ix` is `gid mod nx`), with
`nx` the extent of the second axis of the launch. `axisIndex_two_zero` and `axisIndex_two_one` are the same facts
about the number `axisIndex`, for a proof that has unfolded `Expr.eval`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Expr.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- The first index of the work item at the position `gid` of a launch with two axes: the row of `gid`. -/
theorem axisIndex_two_zero (od : List Nat) (gid : Nat) :
    ((axisIndex od gid 2 0 : Nat) : Int) = (gid : Int) / ((od[1]?.getD 1 : Nat) : Int) := by
  simp [axisIndex, axisStride]

/-- The second index of the work item at the position `gid` of a launch with two axes: the column of `gid`. -/
theorem axisIndex_two_one (od : List Nat) (gid : Nat) :
    ((axisIndex od gid 2 1 : Nat) : Int) = (gid : Int).tmod ((od[1]?.getD 1 : Nat) : Int) := by
  simp [axisIndex, axisStride, Int.tmod_eq_emod_of_nonneg]

/-- The first index of the work item of a launch with two axes: the row of `gid`. -/
theorem eval_gaxis_two_zero (c : Ctx R S) (ρ : Env R Γ) :
    (Expr.gaxis 2 0 : Expr S Γ .int).eval c ρ = (c.gid : Int) / ((c.odims[1]?.getD 1 : Nat) : Int) :=
  axisIndex_two_zero _ _

/-- The second index of the work item of a launch with two axes: the column of `gid`. -/
theorem eval_gaxis_two_one (c : Ctx R S) (ρ : Env R Γ) :
    (Expr.gaxis 2 1 : Expr S Γ .int).eval c ρ = (c.gid : Int).tmod ((c.odims[1]?.getD 1 : Nat) : Int) :=
  axisIndex_two_one _ _

end Expr.Lemmas

end NumLean.KernelLang
