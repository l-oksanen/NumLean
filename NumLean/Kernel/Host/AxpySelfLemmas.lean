module

public import NumLean.Kernel.Host.AxpySelf
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Ops.AxpySelfLemmas

/-!
# `tensorAxpySelf` as one compiled launch in place: it is `Ops.axpySelfR`

* `Host.Ops.Lemmas.axpySelfWith_eq`: the launch on a grid and a list of integers is `Ops.axpySelfD`;
* `Host.Ops.Lemmas.axpySelfD_eq_axpySelfD`: the compiled `axpySelfD`, for any codes `F`, is `Ops.axpySelfD`;
* **`Host.Ops.Lemmas.axpySelfD_eq`**: it is `Ops.axpySelfR`, through any instance of `KernelOps R`. So the
  theorems about `Ops.axpySelfR` (`Ops.Lemmas.axpySelfR_eq_tensorAxpySelf` over the reals, the entries
  `Ops.Internal.atLayout_axpySelfR` and the rounding bound of `Ring/`) hold for the compiled operation.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- The launch of `axpySelfD` on a grid and a list of integers is `Ops.axpySelfD`. -/
theorem Lemmas.axpySelfWith_eq (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (g : Grid) (hg : g = axpyGrid srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts srcMap dstMap) :
    axpySelfWith F a data srcMap dstMap hd h g hg l hl = KernelLang.Ops.axpySelfD a data srcMap dstMap hd h := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (KernelLang.Ops.Lemmas.axpy_posY_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (KernelLang.Ops.Lemmas.axpySelf_disj srcMap dstMap h))

/-- The compiled `axpySelfD` is `Ops.axpySelfD`. -/
theorem Lemmas.axpySelfD_eq_axpySelfD (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R)
    (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    axpySelfD F a data srcMap dstMap hd h = KernelLang.Ops.axpySelfD a data srcMap dstMap hd h := by
  unfold axpySelfD
  split
  · split <;> exact Lemmas.axpySelfWith_eq F a data _ _ _ _ _ _ _ _
  · exact Lemmas.axpySelfWith_eq F a data _ _ _ _ _ rfl _ rfl

/-- **The compiled `axpySelfD` is `Ops.axpySelfR`**, for any codes `F` and through any instance of
`KernelOps R`: one compiled launch in place computes the tensor of the gather and the launch. -/
theorem Lemmas.axpySelfD_eq (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    axpySelfD F a data srcMap dstMap hd h = KernelLang.Ops.axpySelfR a data srcMap dstMap hd :=
  (Lemmas.axpySelfD_eq_axpySelfD F a data srcMap dstMap hd h).trans
    (KernelLang.Ops.Lemmas.axpySelfD_eq a data srcMap dstMap hd h)

end NumLean.KernelLang.Host.Ops
