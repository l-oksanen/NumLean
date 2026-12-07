/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Regression tests for the boundary between NumLean's `*Ops` hierarchy and Mathlib's classes.

The Ops→Mathlib bridges (`NumLean.Bridge.instFieldOfOps`, `instCommRingOfOps`,
`instNormedFieldOfOps`, `instModuleOfOps`, …) are scoped instances. As global instances they formed
cycles with the global Mathlib→Ops bridges (`Field X → FieldOps X → … → RCLike X → … → Field X`),
so *failing* searches for Mathlib classes on Mathlib types explored the NumLean hierarchy and
could time out.

`#assert_no_instance T` runs the instance search for `T` and succeeds only if it *fails* within
`synthInstance.maxHeartbeats`; a timeout is reported as an error (unlike `fail_if_success`, which
treats a timeout as an ordinary failure).
-/

namespace NumLean.Tests.InstanceSearchBoundary

open Lean Meta Elab

/-- Succeed iff instance search for the given class fails within `synthInstance.maxHeartbeats`. -/
elab "#assert_no_instance " t:term : command => Command.runTermElabM fun _ => do
  let ty ← Term.elabType t
  let result ← tryCatchRuntimeEx (synthInstance? ty) fun ex => do
    throwError "instance search for `{ty}` did not fail fast:{indentD ex.toMessageData}"
  if let some inst := result then
    throwError "unexpectedly found an instance of `{ty}`:{indentExpr inst}"

/-! ## Failing searches on Mathlib types fail fast (no `open scoped NumLean.Bridge`) -/

section CommRing

variable {X : Type} [CommRing X]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance Field X
#assert_no_instance NormedField X
#assert_no_instance RCLike X
#assert_no_instance NormedAddCommGroup X

end CommRing

section NormedAddCommGroup

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance Field X
#assert_no_instance NormedField X
#assert_no_instance One (Submodule ℝ X)

-- With the bridges global, `One ↥s` timed out at 2000 heartbeats (it needed ~10⁵).
variable (s : Submodule ℝ X)

#assert_no_instance One s
#assert_no_instance Mul s

end NormedAddCommGroup

/-! ## The failing search for `Field X` (`X` a commutative ring) never visits `FieldOps` -/

/-- Run `synthInstance?` on `Field X` for a local `X : Type` with `[CommRing X]` and return the
rendered `trace.Meta.synthInstance` output. -/
meta def fieldSearchTrace : MetaM String := do
  withLocalDeclD `X (mkSort Level.one) fun X => do
    withLocalDecl `inst .instImplicit (← mkAppM ``CommRing #[X]) fun _ => do
      let goal ← mkAppM ``Field #[X]
      let oldTraces ← getTraces
      modifyTraces fun _ => {}
      let result ← withOptions (fun o => o.setBool `trace.Meta.synthInstance true) do
        synthInstance? goal
      let traces ← getTraces
      modifyTraces fun _ => oldTraces
      if result.isSome then
        throwError "unexpected: found an instance of {goal}"
      let mut out := ""
      for t in traces do
        out := out ++ (← t.msg.toString) ++ "\n"
      return out

run_meta do
  let trace ← fieldSearchTrace
  if trace.isEmpty then
    throwError "no synthInstance trace was recorded"
  if (trace.splitOn "FieldOps").length > 1 then
    throwError "failing search for `Field X` visited `FieldOps`:\n{trace}"

/-! ## With `open scoped NumLean.Bridge` the bridges are available -/

section Positive

open scoped NumLean.Bridge

example {K : Type} [FieldOps K] [LawfulFieldOps K] : Field K := inferInstance

example {K : Type} [RingOps K] [LawfulRingOps K] : CommRing K := inferInstance

example {K X : Type} [SemiringOps K] [LawfulSemiringOps K] [AddMonoidOps X]
    [LawfulAddMonoidOps X] [SMul K X] [LawfulModuleOps K X] : Module K X := inferInstance

noncomputable example {R K : Type} [RNorm K R] [FieldOps K] [ToReal R]
    [LawfulNormedFieldOps K] : NormedField K := inferInstance

end Positive

/-! ## The bridges are usable by name without opening the scope -/

example {K : Type} [FieldOps K] [LawfulFieldOps K] : Field K := NumLean.Bridge.instFieldOfOps

end NumLean.Tests.InstanceSearchBoundary
