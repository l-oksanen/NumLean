/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ScatterAdd
public import NumLean.Kernel.Ops.ScatterAddLemmas

/-!
# The ordered scatter-add of the host: the theorems

* `Host.Ops.Lemmas.scatterRedWith_eq`: the compiled launch is `Ops.scatterAdd` (through any instance of
  `KernelOps R`);
* **`Host.Lemmas.scatterAddAuto_eq`: the dispatch is NumLean's generic loop** (`ArrayType.tensorScatterAdd`),
  whatever the threshold and the compiled members: the compiled launch has the
  exact result (`Ops.Lemmas.toVector_scatterAdd`);
* `Host.Lemmas.tensorScatterAddOpsAuto32_eq`, `tensorScatterAddOpsAuto64_eq`: the structures of the host are the
  instances `instTensorScatterAddOpsBufferFloat32`, `instTensorScatterAddOpsBufferFloat64` (the generic instance,
  named; `Interface/Host/Float.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The compiled ordered scatter-add is `Ops.scatterAdd`**, through any instance of `KernelOps R`. -/
theorem Ops.Lemmas.scatterRedWith_eq [KernelOps R] (F : Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (hA : ScatterAdd.ok (Layout.axes2 srcMap dstMap) = true) {team : Nat} :
    Ops.scatterRedWith F src srcMap dst dstMap (Layout.axes2 srcMap dstMap) hA team = Ops.scatterAdd src srcMap dst dstMap hA := by
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Ops.Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq]; rfl) _ _ _ _ _
    (Update.Lemmas.scatterRedN_independent _ _ _ _ _ _
      (ScatterAdd.Lemmas.posN_inj _ (ScatterAdd.Lemmas.injCheck_of_ok hA) _ _))
    (Update.Lemmas.scatterRedN_inPlace _ _ _ _ _ _)

/-- **The ordered scatter-add of the host is NumLean's generic loop**: every branch of the dispatch has the exact
result. -/
theorem Lemmas.scatterAddAuto_eq (F : Family (fun p => (scatterRedN p).toKernel) R) (thr : Nat) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) {team : Nat → Nat} :
    scatterAddAuto F thr src srcMap dst dstMap team = ArrayType.tensorScatterAdd src srcMap dst dstMap := by
  unfold scatterAddAuto
  split
  · rfl
  · unfold scatterAddLarge
    simp only []
    split
    · rename_i hA
      split
      · let _ : KernelOps R := instKernelOpsDefault
        apply Tensor.Lemmas.toVector_injective
        rw [Ops.Lemmas.scatterRedWith_eq, Ops.Lemmas.toVector_scatterAdd,
          ArrayType.toVector_tensorScatterAdd]
      · rfl
    · rfl

/-- The ordered scatter-add of `Float32` of the host is the instance of `Float32` (the generic instance). -/
theorem Lemmas.tensorScatterAddOpsAuto32_eq :
    tensorScatterAddOpsAuto32 = instTensorScatterAddOpsBufferFloat32 := by
  unfold tensorScatterAddOpsAuto32
  congr
  funext r m n shape src srcMap dst dstMap
  exact Lemmas.scatterAddAuto_eq _ _ src srcMap dst dstMap

/-- The ordered scatter-add of `Float64` of the host is the instance of `Float64` (the generic instance). -/
theorem Lemmas.tensorScatterAddOpsAuto64_eq :
    tensorScatterAddOpsAuto64 = instTensorScatterAddOpsBufferFloat64 := by
  unfold tensorScatterAddOpsAuto64
  congr
  funext r m n shape src srcMap dst dstMap
  exact Lemmas.scatterAddAuto_eq _ _ src srcMap dst dstMap

end NumLean.KernelLang.Host
