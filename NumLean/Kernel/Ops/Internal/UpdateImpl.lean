/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Update.LayoutLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The run-time bodies of `Ops.update` and `Ops.scal`: the numbers of the launch computed once

`Ops.update` and `Ops.scal` (`Ops/Update.lean`) name the grid and the integers of their launch by functions of the
layouts, each of which normalises the axes. The bodies here are the same launch with the axes normalised once,
and not at all for a shape of one axis of an extent other than `1` (the helpers: `Run/Layout.lean`, "The numbers
of a launch, computed once"). They replace the operations in compiled code (`Ops.Lemmas.update_eq_updateImpl`,
`scal_eq_scalImpl`, `@[csimp]`, `Ops/Update.lean`), so `Ops.axpy`, `Ops.mul` and `Ops.copySlice`, which are
`Ops.update`, run them too.

* `Internal.updateImpl`, on the launch `Internal.updateWith` of a grid and a list of integers;
* `Internal.scalImpl`, on `Internal.scalWith`;
* `Internal.updateImpl_eq`, `Internal.scalImpl_eq`: each is the launch that the operation is defined as
  (`updateWith_eq`, `scalWith_eq`; `runInPlace_congrD`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `update` -/

/-- The launch of `updN op` on the grid `g` and the integers `l` of the two layouts (those of `Layout.grid2`,
`Layout.ints2`). -/
@[jit_unfold]
def updateWith {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) : R^[m] :=
  (updN op g.dims.length).runInPlace (K := updN.built op g.dims.length) (c, Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- The run-time body of `Ops.update`: the axes are normalised once, and not at all for a shape of one axis. -/
@[jit_unfold]
def updateImpl {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      updateWith op c xs xmap ys ymap hymap (Layout.grid2 xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)) rfl
    else
      updateWith op c xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap] (Layout.Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := Layout.axes2 xmap ymap
    updateWith op c xs xmap ys ymap hymap (Grid.ofAxes shape.numel ax (Layout.grid2 xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-! ### `scal` -/

/-- The launch of `scalN` on the grid `g` and the integers `l` of the layout. -/
@[jit_unfold]
def scalWith {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) : R^[n] :=
  (scalN g.dims.length).runInPlace (K := scalN.built g.dims.length) (a, Env.ofList l _)
    (AnyBuf.ofTensor xs, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- The run-time body of `Ops.scal`: the axes are normalised once, and not at all for a shape of one axis. -/
@[jit_unfold]
def scalImpl {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWith a xs xmap hx (Layout.grid1 xmap) rfl (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl
    else
      scalWith a xs xmap hx ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid1 xmap he) [Layout.offZ xmap, Layout.leafStride xmap]
        (Layout.Lemmas.one_ints0 xmap he)
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWith a xs xmap hx (Grid.ofAxes shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl

/-! ### They are the launches of the operations -/

/-- An update in place of a store kernel on equal parameters. -/
theorem runInPlace_congrD (k : StoreKernel) {p p' : Env R k.sig.params} (hp : p = p')
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent p (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace p (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs' : k.InPlace p' (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) {K : Kernel} {hK : K = k.toKernel} :
    k.runInPlace p ins n j h hs K hK = k.runInPlace p' ins n j h' hs' K hK := by
  subst hp
  rfl

/-- The launch of `updN op` on a grid and a list of integers is the launch `Ops.update` is defined as. -/
theorem updateWith_eq {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) :
    updateWith op c xs xmap ys ymap hymap g hg l hl
      = (updN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := updN.built op _)
        (c, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap)
        .here (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m) := by
  subst hg
  unfold updateWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- `updateImpl` is the launch `Ops.update` is defined as, in every model and on every backend. -/
theorem updateImpl_eq {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    updateImpl op c xs xmap ys ymap hymap
      = (updN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := updN.built op _)
        (c, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap)
        .here (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m) := by
  unfold updateImpl
  split
  · split <;> exact updateWith_eq op c xs _ ys _ _ _ _ _ _
  · exact updateWith_eq op c xs _ ys _ _ _ rfl _ rfl

/-- The launch of `scalN` on a grid and a list of integers is the launch `Ops.scal` is defined as. -/
theorem scalWith_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWith a xs xmap hx g hg l hl
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
        (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
        (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
        (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  subst hg
  unfold scalWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- `scalImpl` is the launch `Ops.scal` is defined as, in every model and on every backend. -/
theorem scalImpl_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalImpl a xs xmap hx
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
        (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
        (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
        (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  unfold scalImpl
  split
  · split <;> exact scalWith_eq a xs _ _ _ _ _ _
  · exact scalWith_eq a xs _ _ _ rfl _ rfl

end NumLean.KernelLang.Ops.Internal
