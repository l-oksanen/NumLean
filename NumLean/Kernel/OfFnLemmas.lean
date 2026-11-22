module

public import NumLean.Kernel.OfFn
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Host.FrontLemmas

/-!
# `Tensor.ofFnK` is `Tensor.ofFn`

`Tensor.Lemmas.ofFnK_eq`: the launch of a kernel that computes `f` is the tensor `Tensor.ofFn f`, in every model
and through every instance of `KernelOps`.
-/

@[expose] public section

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **`Tensor.ofFnK f` is `Tensor.ofFn f`.** -/
theorem Lemmas.ofFnK_eq [KernelOps R] (f : J → R) (c : OfFnKernel R f) : ofFnK f c = ofFn f := by
  have h : ofFnK f c = c.kernel.run c.params c.ins J := by
    unfold ofFnK
    cases c.host with
    | none => rfl
    | some h => exact ElemKernel.Lemmas.runHost_eq c.kernel h c.params c.ins J
  rw [h]
  ext j
  rw [Lemmas.getElem_ofFn, ← c.evalAt_eq j]
  exact ElemKernel.Lemmas.getElem_run c.kernel c.params c.ins J j

/-- An entry of `Tensor.ofFnK f`. -/
@[simp] theorem Lemmas.getElem_ofFnK [KernelOps R] (f : J → R) (c : OfFnKernel R f) (j : J) :
    (ofFnK f c)[j] = f j := by
  rw [Lemmas.ofFnK_eq, Lemmas.getElem_ofFn]

end NumLean.Tensor
