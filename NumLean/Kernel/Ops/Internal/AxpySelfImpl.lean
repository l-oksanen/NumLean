/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.UpdateImpl

/-!
# The run-time body of `Ops.axpySelf`: the numbers of the launch computed once

As `Ops/Internal/UpdateImpl.lean`, for the update of a tensor from itself: the axes of the two layouts are normalised once, and for
a shape of one axis the launch takes the operands themselves. It replaces `Ops.axpySelf` in compiled code
(`Ops.Lemmas.axpySelf_eq_axpySelfImpl`, `@[csimp]`, `Ops/Update.lean`).

* `Internal.axpySelfImpl`, on the launch `Internal.axpySelfWith` of a grid and a list of integers, and `Internal.axpySelfLeaf`;
* `Internal.axpySelfImpl_eq`: it is the launch that the operation is defined as.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `axpySelfN` on the grid `g` and the integers `l` of the two layouts. -/
@[jit_unfold]
def axpySelfWith {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) (g : Grid) (hg : g = Layout.grid2 srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 srcMap dstMap) : R^[n] :=
  (axpySelfN g.dims.length).runInPlace (K := axpySelfN.built g.dims.length) (a, Env.ofList l _)
    (AnyBuf.ofTensor data, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h))

/-- `Ops.axpySelf` for a shape of one axis: the launch on the operands, as `updateLeaf`. -/
@[inline, jit_unfold]
def axpySelfLeaf {e n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout (.leaf e) h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  if he : e = 1 then
    (axpySelfN 0).runOperands (axpySelfN.built 0) rfl true 2 0 rfl rfl a (Layout.offZ srcMap) (Layout.offZ dstMap)
      0 0 0 0 0 0 data (Tensor.replicate 0 : R^[0]) (Tensor.replicate 0 : R^[0]) false 1
      (by
        subst he
        rw [ints_two, Layout.Lemmas.unit_ints2 srcMap dstMap]
        refine Update.Lemmas.axpySelfN_independent 0 a _ _ ⟨1, [], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd
        rwa [← Layout.Lemmas.unit_grid2 srcMap dstMap] at this)
      (by
        subst he
        rw [ints_two, Layout.Lemmas.unit_ints2 srcMap dstMap]
        refine Update.Lemmas.axpySelfN_inPlace 0 a _ _ ⟨1, [], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints2_disj srcMap dstMap h
        rwa [← Layout.Lemmas.unit_grid2 srcMap dstMap] at this)
  else
    (axpySelfN 1).runOperands (axpySelfN.built 1) rfl true 4 0 rfl rfl a (Layout.offZ srcMap) (Layout.leafStride srcMap)
      (Layout.offZ dstMap) (Layout.leafStride dstMap) 0 0 0 0 data (Tensor.replicate 0 : R^[0])
      (Tensor.replicate 0 : R^[0]) true e
      (by
        rw [ints_four, Layout.Lemmas.one_ints2 srcMap dstMap he]
        refine Update.Lemmas.axpySelfN_independent 1 a _ _ ⟨e, [e], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd
        rwa [← Layout.Lemmas.one_grid2 srcMap dstMap he] at this)
      (by
        rw [ints_four, Layout.Lemmas.one_ints2 srcMap dstMap he]
        refine Update.Lemmas.axpySelfN_inPlace 1 a _ _ ⟨e, [e], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints2_disj srcMap dstMap h
        rwa [← Layout.Lemmas.one_grid2 srcMap dstMap he] at this)

/-- `Ops.axpySelf` on the normalised axes of the two layouts, which are computed once. -/
@[jit_unfold]
def axpySelfAxes {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  let ax := Layout.axes2 srcMap dstMap
  axpySelfWith a data srcMap dstMap hd h (Grid.ofAxes shape.numel ax (Layout.grid2 srcMap dstMap).n_eq) rfl
    ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl

/-- The run-time body of `Ops.axpySelf`: the axes are normalised once, and not at all for a shape of one axis. Inlined, as
`updateImpl`. -/
@[inline, jit_unfold]
def axpySelfImpl {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  match q, shape, srcMap, dstMap, hd, h with
  | _, .leaf _, srcMap, dstMap, hd, h => axpySelfLeaf a data srcMap dstMap hd h
  | _, _, srcMap, dstMap, hd, h => axpySelfAxes a data srcMap dstMap hd h

/-- The launch on a grid and a list of integers is the launch `Ops.axpySelf` is defined as. -/
theorem axpySelfWith_eq {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) (g : Grid) (hg : g = Layout.grid2 srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 srcMap dstMap) :
    axpySelfWith a data srcMap dstMap hd h g hg l hl
      = (axpySelfN (Layout.grid2 srcMap dstMap).dims.length).runInPlace (K := axpySelfN.built _)
        (a, Env.ints (Layout.ints2 srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here
        (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
        (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h)) := by
  subst hg
  unfold axpySelfWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h))

/-- The launch on a grid and a list of integers is the reference. -/
theorem axpySelfWith_eval {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) (g : Grid) (hg : g = Layout.grid2 srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 srcMap dstMap) :
    axpySelfWith a data srcMap dstMap hd h g hg l hl
      = (axpySelfN g.dims.length).toKernel.evalTensorAt (a, Env.ofList l _) (AnyBuf.ofTensor data, ()) g.dims 0 data :=
  StoreKernel.Lemmas.runInPlace_eq_eval (axpySelfN g.dims.length) (a, Env.ofList l _) (AnyBuf.ofTensor data, ()) g .here
    _ _ _ _

/-- `axpySelfLeaf` is the launch `Ops.axpySelf` is defined as. -/
theorem axpySelfLeaf_eq {e n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout (.leaf e) h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    axpySelfLeaf a data srcMap dstMap hd h
      = (axpySelfN (Layout.grid2 srcMap dstMap).dims.length).runInPlace (K := axpySelfN.built _)
        (a, Env.ints (Layout.ints2 srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here
        (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
        (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h)) := by
  unfold axpySelfLeaf
  split
  · rename_i he
    subst he
    rw [← axpySelfWith_eq a data srcMap dstMap hd h ⟨1, [], rfl⟩ (Layout.Lemmas.unit_grid2 srcMap dstMap)
      [Layout.offZ srcMap, Layout.offZ dstMap] (Layout.Lemmas.unit_ints2 srcMap dstMap)]
    rw [axpySelfWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_two, KernelLang.Lemmas.ofList_eq]
    rfl
  · rename_i he
    rw [← axpySelfWith_eq a data srcMap dstMap hd h ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 srcMap dstMap he)
      [Layout.offZ srcMap, Layout.leafStride srcMap, Layout.offZ dstMap, Layout.leafStride dstMap]
      (Layout.Lemmas.one_ints2 srcMap dstMap he)]
    rw [axpySelfWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_four, KernelLang.Lemmas.ofList_eq]
    rfl

/-- `axpySelfImpl` is the launch `Ops.axpySelf` is defined as, in every model and on every backend. -/
theorem axpySelfImpl_eq {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    axpySelfImpl a data srcMap dstMap hd h
      = (axpySelfN (Layout.grid2 srcMap dstMap).dims.length).runInPlace (K := axpySelfN.built _)
        (a, Env.ints (Layout.ints2 srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here
        (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
        (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h)) := by
  unfold axpySelfImpl
  split
  · exact axpySelfLeaf_eq a data _ _ _ _
  · exact axpySelfWith_eq a data _ _ (by assumption) (by assumption) _ rfl _ rfl

end NumLean.KernelLang.Ops.Internal
