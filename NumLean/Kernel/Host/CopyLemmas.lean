module

public import NumLean.Kernel.Host.Copy
public import NumLean.Kernel.Host.FrontLemmas
public import NumLean.Kernel.Host.OpsLemmas

/-!
# `TensorType` of the host: the theorems

* `Host.Ops.Lemmas.copySliceWith_eq`, `copySliceC_eq`: the compiled launch is `Ops.copySliceR`, through any instance
  of `KernelOps R`;
* **`Host.Lemmas.copySliceAuto_eq`: the dispatch of `copySlice` is NumLean's loop** (`ArrayType.copySlice`),
  whatever the threshold, the decision `Host.nativeCode` and the compiled members;
* `Host.Lemmas.toVector_copySliceAuto`: its law, `Vector.copySlice`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The launch of `copySliceR` on a grid and a list of integers is `Ops.copySliceR`. -/
theorem Ops.Lemmas.copySliceWith_eq [KernelOps R] (F : Family (fun r => (copyN r).toKernel) R) {n m : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective)
    (g : Grid) (hg : g = axpyGrid srcMap dstMap) (l : List Int) (hl : (fun j => l.getD j 0) = axpyInts srcMap dstMap) :
    Ops.copySliceWith F src srcMap dst dstMap hdst g hg l hl = KernelLang.Ops.copySliceR src srcMap dst dstMap hdst := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Ops.Lemmas.runInPlace_congr _ (by rw [Ops.Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.copyN_independent _ _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj srcMap dstMap hdst))
    (Update.Lemmas.copyN_inPlace _ _ _ _ _ m)

/-- The compiled `copySliceR` is `Ops.copySliceR`. -/
theorem Ops.Lemmas.copySliceC_eq [KernelOps R] (F : Family (fun r => (copyN r).toKernel) R) {n m : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    Ops.copySliceC F src srcMap dst dstMap hdst = KernelLang.Ops.copySliceR src srcMap dst dstMap hdst :=
  Ops.Lemmas.copySliceWith_eq F src srcMap dst dstMap hdst _ rfl _ rfl

/-- **The `copySlice` of the host is NumLean's loop.** -/
theorem Lemmas.copySliceAuto_eq (F : Family (fun r => (copyN r).toKernel) R) (thr : Nat) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    copySliceAuto F thr src srcMap dst dstMap hdst = ArrayType.copySlice src srcMap dst dstMap hdst := by
  unfold copySliceAuto
  split
  · rfl
  · simp only []
    split
    · rfl
    · let _ : KernelOps R := instKernelOpsDefault
      apply Tensor.Lemmas.toVector_injective
      refine (congrArg Tensor.toVector (Ops.Lemmas.copySliceWith_eq F src srcMap dst dstMap hdst _ _ _ _)).trans ?_
      rw [KernelLang.Ops.Lemmas.toVector_copySliceR]
      exact (Tensor.Lemmas.toVector_ofVector _).symm

/-- **The law of the `copySlice` of the host**: `Vector.copySlice`. -/
theorem Lemmas.toVector_copySliceAuto (F : Family (fun r => (copyN r).toKernel) R) (thr : Nat) {n m : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySliceAuto F thr src srcMap dst dstMap hdst).toVector
      = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst := by
  rw [Lemmas.copySliceAuto_eq]
  exact Tensor.Lemmas.toVector_ofVector _

end NumLean.KernelLang.Host
