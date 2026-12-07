/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.AxpySelf
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# `tensorAxpySelf` as one compiled launch in place: it is `Ops.axpySelf`

* `Host.Ops.Lemmas.axpySelfWith_eq`: the launch on a grid and a list of integers is `Ops.axpySelf`;
* **`Host.Ops.Lemmas.axpySelf_eq`**: the compiled `axpySelf`, for any codes `F`, is `Ops.axpySelf`, through any
  instance of `KernelOps R`. So the theorems about `Ops.axpySelf` (`Ops.Lemmas.axpySelf_eq_tensorAxpySelf` over the
  reals, `Ops.Lemmas.getElem_axpySelf`, the rounding bound of `Ring/`) hold for the compiled operation.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- The launch of `axpySelf` on a grid and a list of integers is `Ops.axpySelf`. -/
theorem Lemmas.axpySelfWith_eq (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (g : Grid) (hg : g = Layout.grid2 srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 srcMap dstMap) {team : Nat} :
    axpySelfWith F a data srcMap dstMap hd h g hg l hl team = KernelLang.Ops.axpySelf a data srcMap dstMap hd h := by
  subst hg
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h))

/-- The compiled `axpySelf` is `Ops.axpySelf`. -/
theorem Lemmas.axpySelf_eq (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R)
    (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) {team : Nat} :
    axpySelf F a data srcMap dstMap hd h team = KernelLang.Ops.axpySelf a data srcMap dstMap hd h := by
  unfold axpySelf
  split
  · split <;> exact Lemmas.axpySelfWith_eq F a data _ _ _ _ _ _ _ _
  · exact Lemmas.axpySelfWith_eq F a data _ _ _ _ _ rfl _ rfl

end NumLean.KernelLang.Host.Ops
