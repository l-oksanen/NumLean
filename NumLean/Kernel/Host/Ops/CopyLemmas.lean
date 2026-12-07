/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.Copy
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.OpsLemmas

/-!
# `TensorType` of the host: the theorems

* `Host.Ops.Lemmas.copySlice_eq`: the compiled launch is `Ops.copySlice`, through any instance of `KernelOps R`;
* **`Host.Lemmas.copySliceAuto_eq`: the dispatch of `copySlice` is NumLean's loop** (`ArrayType.copySlice`),
  whatever the threshold and the compiled members;
* `Host.Lemmas.toVector_copySliceAuto`: its law, `Vector.copySlice`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The compiled `copySlice` is `Ops.copySlice`. -/
theorem Ops.Lemmas.copySlice_eq [KernelOps R] (F : Family (fun r => (updN .set r).toKernel) R) {n m : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    Ops.copySlice F src srcMap dst dstMap hdst = KernelLang.Ops.copySlice src srcMap dst dstMap hdst :=
  Ops.Lemmas.update_eq .set F 0 src srcMap dst dstMap hdst

/-- **The `copySlice` of the host is NumLean's loop.** -/
theorem Lemmas.copySliceAuto_eq (F : Family (fun r => (updN .set r).toKernel) R) (thr : Nat) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective)
    {team : Nat → Nat} :
    copySliceAuto F thr src srcMap dst dstMap hdst team = ArrayType.copySlice src srcMap dst dstMap hdst := by
  unfold copySliceAuto
  split
  · rfl
  · simp only []
    split
    · rfl
    · let _ : KernelOps R := instKernelOpsDefault
      apply Tensor.Lemmas.toVector_injective
      refine (congrArg Tensor.toVector (Ops.Lemmas.updateWith_eq .set F 0 src srcMap dst dstMap hdst _ _ _ _)).trans ?_
      refine (KernelLang.Ops.Lemmas.toVector_copySlice src srcMap dst dstMap hdst).trans ?_
      exact (Tensor.Lemmas.toVector_ofVector _).symm

/-- **The law of the `copySlice` of the host**: `Vector.copySlice`. -/
theorem Lemmas.toVector_copySliceAuto (F : Family (fun r => (updN .set r).toKernel) R) (thr : Nat) {n m : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective)
    {team : Nat → Nat} :
    (copySliceAuto F thr src srcMap dst dstMap hdst team).toVector
      = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst := by
  rw [Lemmas.copySliceAuto_eq]
  exact Tensor.Lemmas.toVector_ofVector _

end NumLean.KernelLang.Host
