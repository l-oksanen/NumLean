/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# Primitives with preconditions: the launch obligation

Checks of `Machine/CallsPre.lean`:

* **no compiled kernel of the library calls a primitive with a precondition**: the plan of every kernel that
  `@[kernel_extern]` compiled in NumLean (the literals `X.lit`, `Host.Plan`) has `pre = false`, so its launches
  keep their compiled code (`Host.Plan.test`) and satisfy their obligation for every launch
  (`Kernel.Lemmas.callsPre_of_hasPre`);
* a primitive with a precondition: a kernel that calls it has `Kernel.hasPre`, its plan has `pre = true` and the
  test of a launch gives `Verdict.semantics`, with the reason; its obligation is proved from a fact about the
  launch by `ElemKernel.Lemmas.callsPre_toKernel`;
* a kernel without such a call: its obligation from `Kernel.Lemmas.callsPre_of_hasPre`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.CallsPre

open Lean Meta NumLean.KernelLang NumLean.Tensor

/-! ### The compiled kernels of the library -/

/-- The plans (`Host.Plan` literals, `X.lit`) of the kernels that `@[kernel_extern]` compiled in the modules of
NumLean, with the module of each. -/
meta def libraryPlans : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    unless ci.type == mkConst ``Host.Plan do continue
    unless n.components.getLast? == some `lit do continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if (`NumLean).isPrefixOf m then
      out := out.push (n, m)
  return out

run_meta do
  let plans ← libraryPlans
  -- the library has dozens of compiled kernels (`Kernel/Host/Lib/` and the other modules of `Kernel/Host/`)
  unless plans.size ≥ 50 do
    throwError "expected the plans of the compiled kernels of the library, found {plans.size}"
  unless plans.any (fun p => (`NumLean.Kernel.Host.Lib).isPrefixOf p.2) do
    throwError "no plan of a kernel of `NumLean/Kernel/Host/Lib/` found"
  for (n, _) in plans do
    let v ← whnfD (mkApp (mkConst ``Host.Plan.pre) (mkConst n))
    unless v == mkConst ``Bool.false do
      throwError "the compiled kernel of `{n}` calls a primitive with a precondition (`Plan.pre` is {v})"

/-! ### A primitive with a precondition -/

/-- The integer itself, for a non-negative integer: a primitive with a precondition and a range rule that holds
only under it. -/
def natId : Prim [.int] .int where
  name := "natId"
  spec xs := xs.1
  pre? := some fun xs => 0 ≤ (xs.1 : Int)
  range rs := (rs ⟨0, by decide⟩).map fun i => ⟨max i.lo 0, i.hi⟩
  range_sound := by
    intro R _ Rt _ v rs h hp
    have h0 := h ⟨0, by decide⟩
    have hp' : (0 : Int) ≤ v ⟨0, by decide⟩ := hp
    rcases hr : rs ⟨0, by decide⟩ with _ | i
    · simp only [Option.map_none]; exact Range.Lemmas.InR.none _ _
    · rw [hr] at h0
      have h1 : Range.InR .int (some i) (v ⟨0, by decide⟩) := h0
      have h2 := h1.1
      simp only [Option.map_some]
      exact ⟨by show max i.lo 0 ≤ (v ⟨0, by decide⟩ : Int); omega, h1.2⟩

/-- A per-element kernel that calls `natId` on the index of the work item. -/
def natIdK : ElemKernel .real := kernel% [x] =>
  return x[natId(gid)]

/-- The same kernel without the primitive. -/
def plainK : ElemKernel .real := kernel% [x] =>
  return x[gid]

example : natIdK.toKernel.hasPre = true := by decide
example : plainK.toKernel.hasPre = false := by decide

#guard natIdK.toKernel.body.prePrims == ["natId"]
#guard (Host.Plan.of natIdK.toKernel).pre
#guard !(Host.Plan.of plainK.toKernel).pre

/-- The buffers of a launch of the two kernels: one real buffer of four elements. -/
def ins4 : Ins Float [.real] := (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 4 => (i.val.toFloat : Float)), ())

-- the test of a launch refuses the compiled code of a kernel with a precondition, and says why
#guard (Host.Plan.of natIdK.toKernel).test natIdK.toKernel () ins4 [4] 0 4 == .semantics
#guard (Host.Plan.of plainK.toKernel).test plainK.toKernel () ins4 [4] 0 4 != .semantics
#guard ((Host.Plan.of natIdK.toKernel).whySemantics natIdK.toKernel () ins4 [4] 0 4).startsWith
  "the kernel calls primitives with preconditions (natId)"

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The obligation of `natIdK`**: the index of a work item is not negative, for every launch. -/
theorem natIdK_callsPre (bufs : Bufs R natIdK.sig.bufs) (gdims : List Nat) :
    natIdK.toKernel.CallsPre () bufs gdims :=
  ElemKernel.Lemmas.callsPre_toKernel natIdK fun g _ => by
    simp only [natIdK, Expr.loadN, Prim.call, Body.CallsPre, Expr.CallsPre, Prim.Pre, Prim.PreOf, natId, Env.ofFn]
    exact ⟨fun ⟨0, _⟩ => trivial, Int.natCast_nonneg g⟩

/-- The obligation of a kernel without a primitive with a precondition, from the syntax alone. -/
theorem plainK_callsPre (bufs : Bufs R plainK.sig.bufs) (gdims : List Nat) :
    plainK.toKernel.CallsPre () bufs gdims :=
  Kernel.Lemmas.callsPre_of_hasPre _ (by decide)

end NumLean.Tests.KernelLang.CallsPre
