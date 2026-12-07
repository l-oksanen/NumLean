/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Lib.RealAction
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# The kernels of the real action on `Complex64` tensors: what a work item stores, independence, in place

About the kernels `scalFlatS` and `axpyFlatS` of `Host/Lib/RealAction.lean`, in every model:

* `KernelLang.Lemmas.scalFlatS_valAt`, `axpyFlatS_valAt` (with `…_countAt`, `…_destAt`): what a work item stores;
* `…_independent`: the work items store to different places, so a launch may run them on several threads
  (`Host/Ops/RealAction.lean`);
* `…_inPlace`: the launches may store into the buffer they read (the hypothesis (4) of `Host.Compiled.trustedCall`).

The entries of the launches and the theorems of the real action are in `Host/Ops/RealActionLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- One slot per work item of `scalFlatS`. -/
theorem Lemmas.scalFlatS_countAt (a : R) (y : BufView R .real) (n i : Nat) :
    scalFlatS.countAt (R := R) (a, ()) (y, ()) n i = 1 := by
  simp [scalFlatS, StoreKernel.countAt, Body.eval, Expr.eval]

/-- The work item `i` of `scalFlatS` stores to `i`. -/
theorem Lemmas.scalFlatS_destAt (a : R) (y : BufView R .real) (n i s : Nat) :
    scalFlatS.destAt (R := R) (a, ()) (y, ()) n i s = (i : Int) := by
  simp [scalFlatS, StoreKernel.destAt, sctx, Body.eval, Expr.eval]

/-- **What a work item of `scalFlatS` stores**: `a * y[i]`. -/
theorem Lemmas.scalFlatS_valAt (a : R) (y : BufView R .real) (n i s : Nat) :
    scalFlatS.valAt (R := R) (a, ()) (y, ()) n i s = a * y.read (i : Int) := by
  simp only [scalFlatS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Expr.eval, Env.get, RBin.eval]
  rfl

/-- One slot per work item of `axpyFlatS`. -/
theorem Lemmas.axpyFlatS_countAt (a : R) (y x : BufView R .real) (n i : Nat) :
    axpyFlatS.countAt (R := R) (a, ()) (y, (x, ())) n i = 1 := by
  simp [axpyFlatS, StoreKernel.countAt, Body.eval, Expr.eval]

/-- The work item `i` of `axpyFlatS` stores to `i`. -/
theorem Lemmas.axpyFlatS_destAt (a : R) (y x : BufView R .real) (n i s : Nat) :
    axpyFlatS.destAt (R := R) (a, ()) (y, (x, ())) n i s = (i : Int) := by
  simp [axpyFlatS, StoreKernel.destAt, sctx, Body.eval, Expr.eval]

/-- **What a work item of `axpyFlatS` stores**: `y[i] + a * x[i]`, not fused. -/
theorem Lemmas.axpyFlatS_valAt (a : R) (y x : BufView R .real) (n i s : Nat) :
    axpyFlatS.valAt (R := R) (a, ()) (y, (x, ())) n i s = y.read (i : Int) + a * x.read (i : Int) := by
  simp only [axpyFlatS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Expr.eval, Env.get, RBin.eval]
  rfl

/-- `scalFlatS` is independent: the work items store to different places. -/
theorem Lemmas.scalFlatS_independent (a : R) (y : BufView R .real) (n m : Nat) :
    scalFlatS.Independent (R := R) (a, ()) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [Lemmas.scalFlatS_countAt] at hs hs'
  rw [Lemmas.scalFlatS_destAt, Lemmas.scalFlatS_destAt] at he
  exact ⟨by exact_mod_cast he, by omega⟩

/-- `axpyFlatS` is independent: the work items store to different places. -/
theorem Lemmas.axpyFlatS_independent (a : R) (y x : BufView R .real) (n m : Nat) :
    axpyFlatS.Independent (R := R) (a, ()) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [Lemmas.axpyFlatS_countAt] at hs hs'
  rw [Lemmas.axpyFlatS_destAt, Lemmas.axpyFlatS_destAt] at he
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **`scalFlatS` may store into the buffer it reads**: a work item loads `y` only at its own destination (the
hypothesis (4) of `Host.Compiled.trustedCall` for `scalFlatS.launchIn64`). -/
theorem Lemmas.scalFlatS_inPlace (a : R) (y : BufView R .real) (n : Grid) (m : Nat) :
    scalFlatS.InPlace (R := R) (a, ()) (y, ()) n m 0 := by
  inplace_of_own scalFlatS

/-- **`axpyFlatS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination (the
hypothesis (4) of `Host.Compiled.trustedCall` for `axpyFlatS.launchIn64`). -/
theorem Lemmas.axpyFlatS_inPlace (a : R) (y x : BufView R .real) (n : Grid) (m : Nat) :
    axpyFlatS.InPlace (R := R) (a, ()) (y, (x, ())) n m 0 := by
  inplace_of_own axpyFlatS

end NumLean.KernelLang
