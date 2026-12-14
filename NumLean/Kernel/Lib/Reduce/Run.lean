/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ReduceLemmas

/-!
# The sum on tensors: the partial sums of the lanes

* `sumLanes8`: `sumLanes 8` as a constant, so that a launch hands the backend the same kernel object every time
  (`Kernel/Run/Cached.lean`);
* `sumPartials G x zero`: one launch of `sumLanes8` over `G` groups of `256` lanes, the partial sums of the
  groups, through `Kernel.run` with the proof that it is independent (`Reduce.Lemmas.sum_independent`);
* `sumPartialsNew G x`: the same launch into a fresh output (`Kernel.runNew`), with no tensor of zeros to be
  given; the compiled `sumPartials` is it.

A device adds `G` partial sums by `sumPartialsNew 1`: the second launch of `Ops.sumByLanes`, `Ops.dotByLanes`
(`Kernel/Ops/Reduce.lean`) and `Ops.mapSumByLanes` (`Kernel/Ops/MapSum.lean`). The other kernels of the reductions
are in `Lib/Reduce.lean`.

Proof obligations kept here (the `@[csimp]` equation and what it needs): `Reduce.Lemmas.sumPartials_eq_new`,
`Reduce.Lemmas.sumPartials_eq_impl`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The lane sums with `2 ^ 8` lanes per group. -/
def sumLanes8 : Kernel := sumLanes 8

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The partial sums of `x` over `G` groups of `256` lanes, into `zero`. -/
@[jit_unfold]
def sumPartials (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) : R^[G] :=
  sumLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] zero
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

/-! ### Into fresh outputs

The launch above stores to every entry of its output, so the tensor of zeros it is given does not matter
(`Reduce.Lemmas.sumPartials_eq_new`). The launch below takes none: it is `Kernel.runNew`, one allocation and one
launch on a device. The compiled `sumPartials` is this (`@[csimp]`), with the tensor of zeros ignored: a caller that builds
it only for the call does not build it in the compiled code, once the call is inlined. -/

/-- The partial sums of `x` over `G` groups of `256` lanes, into a fresh output. -/
@[jit_unfold]
def sumPartialsNew (G : Nat) {n : Nat} (x : R^[n]) : R^[G] :=
  sumLanes8.runNew ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] G
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

/-- The compiled `sumPartials`: the tensor of zeros is not used. -/
@[inline, jit_unfold] def sumPartials.impl (G : Nat) {n : Nat} (x : R^[n]) (_zero : R^[G]) : R^[G] := sumPartialsNew G x

/-! ### Proof obligations: the compiled launch -/

/-- **The partial sums do not depend on the tensor they are stored into**: every group stores its entry. -/
theorem Reduce.Lemmas.sumPartials_eq_new (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) :
    sumPartials G x zero = sumPartialsNew G x := by
  refine Kernel.Lemmas.run_eq_runNew_of_covers (sumLanes 8) _ _ _ _ _ fun g => ?_
  constructor
  show _ ∈ (sumLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ()) [G] 0
  rw [Reduce.Lemmas.outStores_sum]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- The compiled `sumPartials` launches into a fresh output. -/
@[csimp] theorem Reduce.Lemmas.sumPartials_eq_impl : @sumPartials = @sumPartials.impl := by
  funext R Rs _ Rt _ _ _ _ G n x zero
  exact Reduce.Lemmas.sumPartials_eq_new G x zero

end

end NumLean.KernelLang
