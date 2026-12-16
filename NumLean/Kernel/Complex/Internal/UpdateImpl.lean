/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Ops.Internal.UpdateImpl
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.Launch

/-!
# The run-time body of `Ops.cupdFlat`: the axes normalised once

`Ops.cupdFlat` (`Complex/Ops.lean`) names the grid and the integers of its launch by functions of the two layouts, each of which
normalises the axes. `Internal.cupdImpl` is the same launch with the axes normalised once, and not at all for a shape of one axis.
It replaces the operation in compiled code (`Ops.Lemmas.cupdFlat_eq_cupdImpl`, `@[csimp]`).

* `Internal.cupdWith`: the launch of a grid and a list of integers;
* `Internal.cupdImpl_eq`: the run-time body is the launch that the operation is defined as.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `cupdN op` on the grid `g` and the integers `l` of the two layouts. -/
@[jit_unfold]
def cupdWith (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2)) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) : Tensor R (Fin (m * 2)) :=
  (cupdN op g.dims.length).runInPlace (K := cupdN.built op g.dims.length) (a, Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Cx.Lemmas.cupdN_independent op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)
        (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Cx.Lemmas.cupdN_inPlace op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2))

/-- The run-time body of `Ops.cupdFlat`: the axes are normalised once, and not at all for a shape of one axis. -/
@[jit_unfold]
def cupdImpl (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2)) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    Tensor R (Fin (m * 2)) :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      cupdWith op a P xmap ys ymap hymap (Layout.grid2 xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)) rfl
    else
      cupdWith op a P xmap ys ymap hymap ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap]
        (Layout.Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := Layout.axes2 xmap ymap
    cupdWith op a P xmap ys ymap hymap (Grid.ofAxes shape.numel ax (Layout.grid2 xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- The launch on a grid and a list of integers is the launch that `Ops.cupdFlat` is defined as. -/
theorem cupdWith_eq (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2)) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) :
    cupdWith op a P xmap ys ymap hymap g hg l hl
      = (cupdN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := cupdN.built op _)
        (a, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) (Layout.grid2 xmap ymap)
        .here (Cx.Lemmas.cupdN_independent op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)
          (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
        (Cx.Lemmas.cupdN_inPlace op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)) := by
  subst hg
  unfold cupdWith
  have hp : (a, Env.ofList l _) = (a, Env.ints (R := R) (Layout.ints2 xmap ymap) (2 * (Layout.grid2 xmap ymap).dims.length + 2)) := by
    rw [KernelLang.Lemmas.ofList_eq, hl]
  congr 1

/-- The run-time body is the launch that `Ops.cupdFlat` is defined as, in every model and on every backend. -/
theorem cupdImpl_eq (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2)) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    cupdImpl op a P xmap ys ymap hymap
      = (cupdN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := cupdN.built op _)
        (a, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) (Layout.grid2 xmap ymap)
        .here (Cx.Lemmas.cupdN_independent op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)
          (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
        (Cx.Lemmas.cupdN_inPlace op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)) := by
  unfold cupdImpl
  split
  · split <;> exact cupdWith_eq ..
  · exact cupdWith_eq ..

end NumLean.KernelLang.Ops.Internal
