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
and not at all for a shape of one axis, whose launch takes the operands themselves and builds no tuple
(`Internal.updateLeaf`, `Internal.scalLeaf`, on `StoreKernel.runOperands`; the helpers: `Run/Layout.lean`, "The numbers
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

/-! ### The integers of a launch on operands -/

/-- One integer as an argument is the list of it. -/
theorem ints_one (a : Int) : Operands.ints a 0 0 0 0 0 0 0 = fun j => [a].getD j 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

/-- Two integers as arguments are the list of them. -/
theorem ints_two (a b : Int) : Operands.ints a b 0 0 0 0 0 0 = fun j => [a, b].getD j 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

/-- Four integers as arguments are the list of them. -/
theorem ints_four (a b c d : Int) : Operands.ints a b c d 0 0 0 0 = fun j => [a, b, c, d].getD j 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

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

/-- `Ops.update` for a shape of one axis: the launch on the operands (`StoreKernel.runOperands`), which builds no tuple. A shape
of one index has no axis after the normalisation. -/
@[inline, jit_unfold]
def updateLeaf {e n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (ys : R^[m])
    (ymap : Layout (.leaf e) h(m)) (hymap : ymap.Injective) : R^[m] :=
  if he : e = 1 then
    (updN op 0).runOperands (updN.built op 0) rfl true 2 1 rfl rfl c (Layout.offZ xmap) (Layout.offZ ymap) 0 0 0 0 0 0
      ys xs xs false 1
      (by
        subst he
        rw [ints_two, Layout.Lemmas.unit_ints2 xmap ymap]
        refine Update.Lemmas.updN_independent op 0 c _ _ _ ⟨1, [], rfl⟩ m ?_
        have := Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap
        rwa [← Layout.Lemmas.unit_grid2 xmap ymap] at this)
      (Update.Lemmas.updN_inPlace op 0 c _ _ _ ⟨1, [], rfl⟩ m)
  else
    (updN op 1).runOperands (updN.built op 1) rfl true 4 1 rfl rfl c (Layout.offZ xmap) (Layout.leafStride xmap)
      (Layout.offZ ymap) (Layout.leafStride ymap) 0 0 0 0 ys xs xs true e
      (by
        rw [ints_four, Layout.Lemmas.one_ints2 xmap ymap he]
        refine Update.Lemmas.updN_independent op 1 c _ _ _ ⟨e, [e], rfl⟩ m ?_
        have := Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap
        rwa [← Layout.Lemmas.one_grid2 xmap ymap he] at this)
      (Update.Lemmas.updN_inPlace op 1 c _ _ _ ⟨e, [e], rfl⟩ m)

/-- `Ops.update` on the normalised axes of the two layouts, which are computed once. -/
@[jit_unfold]
def updateAxes {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  let ax := Layout.axes2 xmap ymap
  updateWith op c xs xmap ys ymap hymap (Grid.ofAxes shape.numel ax (Layout.grid2 xmap ymap).n_eq) rfl
    ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- The run-time body of `Ops.update`: the axes are normalised once, and not at all for a shape of one axis. Inlined, so that a
caller that knows its shape builds no object for it. -/
@[inline, jit_unfold]
def updateImpl {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf _, xmap, ymap, hymap => updateLeaf op c xs xmap ys ymap hymap
  | _, _, xmap, ymap, hymap => updateAxes op c xs xmap ys ymap hymap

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

/-- `Ops.scal` for a shape of one axis: the launch on the operands, as `updateLeaf`. -/
@[inline, jit_unfold]
def scalLeaf {e n : Nat} (a : R) (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (hx : xmap.Injective) : R^[n] :=
  if he : e = 1 then
    (scalN 0).runOperands (scalN.built 0) rfl true 1 0 rfl rfl a (Layout.offZ xmap) 0 0 0 0 0 0 0
      xs (Tensor.replicate 0 : R^[0]) (Tensor.replicate 0 : R^[0]) false 1
      (by
        subst he
        rw [ints_one, Layout.Lemmas.unit_ints0 xmap]
        refine Update.Lemmas.scalN_independent 0 a _ _ ⟨1, [], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints0_inj xmap hx
        rwa [← Layout.Lemmas.unit_grid1 xmap] at this)
      (Update.Lemmas.scalN_inPlace 0 a _ _ ⟨1, [], rfl⟩ n)
  else
    (scalN 1).runOperands (scalN.built 1) rfl true 2 0 rfl rfl a (Layout.offZ xmap) (Layout.leafStride xmap) 0 0 0 0 0 0
      xs (Tensor.replicate 0 : R^[0]) (Tensor.replicate 0 : R^[0]) true e
      (by
        rw [ints_two, Layout.Lemmas.one_ints0 xmap he]
        refine Update.Lemmas.scalN_independent 1 a _ _ ⟨e, [e], rfl⟩ n ?_
        have := Layout.Lemmas.posN_ints0_inj xmap hx
        rwa [← Layout.Lemmas.one_grid1 xmap he] at this)
      (Update.Lemmas.scalN_inPlace 1 a _ _ ⟨e, [e], rfl⟩ n)

/-- `Ops.scal` on the normalised axes of the layout, which are computed once. -/
@[jit_unfold]
def scalAxes {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  let ax := Layout.axes1 xmap
  scalWith a xs xmap hx (Grid.ofAxes shape.numel ax (Layout.grid1 xmap).n_eq) rfl
    (Layout.offZ xmap :: Axes.strides ax 0) rfl

/-- The run-time body of `Ops.scal`: the axes are normalised once, and not at all for a shape of one axis. Inlined, as
`updateImpl`. -/
@[inline, jit_unfold]
def scalImpl {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf _, xmap, hx => scalLeaf a xs xmap hx
  | _, _, xmap, hx => scalAxes a xs xmap hx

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

/-- The launch on a grid and a list of integers is the reference. -/
theorem updateWith_eval {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) :
    updateWith op c xs xmap ys ymap hymap g hg l hl
      = (updN op g.dims.length).toKernel.evalTensorAt (c, Env.ofList l _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ()))
        g.dims 0 ys :=
  StoreKernel.Lemmas.runInPlace_eq_eval (updN op g.dims.length) (c, Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here _ _ _ _

/-- `updateLeaf` is the launch `Ops.update` is defined as. -/
theorem updateLeaf_eq {e n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (ys : R^[m])
    (ymap : Layout (.leaf e) h(m)) (hymap : ymap.Injective) :
    updateLeaf op c xs xmap ys ymap hymap
      = (updN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := updN.built op _)
        (c, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap)
        .here (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m) := by
  unfold updateLeaf
  split
  · rename_i he
    subst he
    rw [← updateWith_eq op c xs xmap ys ymap hymap ⟨1, [], rfl⟩ (Layout.Lemmas.unit_grid2 xmap ymap)
      [Layout.offZ xmap, Layout.offZ ymap] (Layout.Lemmas.unit_ints2 xmap ymap)]
    rw [updateWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_two, KernelLang.Lemmas.ofList_eq]
    rfl
  · rename_i he
    rw [← updateWith_eq op c xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 xmap ymap he)
      [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap]
      (Layout.Lemmas.one_ints2 xmap ymap he)]
    rw [updateWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_four, KernelLang.Lemmas.ofList_eq]
    rfl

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
  · exact updateLeaf_eq op c xs _ ys _ _
  · exact updateWith_eq op c xs _ ys _ (by assumption) _ rfl _ rfl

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

/-- The launch on a grid and a list of integers is the reference. -/
theorem scalWith_eval {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWith a xs xmap hx g hg l hl
      = (scalN g.dims.length).toKernel.evalTensorAt (a, Env.ofList l _) (AnyBuf.ofTensor xs, ()) g.dims 0 xs :=
  StoreKernel.Lemmas.runInPlace_eq_eval (scalN g.dims.length) (a, Env.ofList l _) (AnyBuf.ofTensor xs, ()) g .here _ _ _ _

/-- `scalLeaf` is the launch `Ops.scal` is defined as. -/
theorem scalLeaf_eq {e n : Nat} (a : R) (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (hx : xmap.Injective) :
    scalLeaf a xs xmap hx
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
        (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
        (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
        (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  unfold scalLeaf
  split
  · rename_i he
    subst he
    rw [← scalWith_eq a xs xmap hx ⟨1, [], rfl⟩ (Layout.Lemmas.unit_grid1 xmap) [Layout.offZ xmap]
      (Layout.Lemmas.unit_ints0 xmap)]
    rw [scalWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_one, KernelLang.Lemmas.ofList_eq]
    rfl
  · rename_i he
    rw [← scalWith_eq a xs xmap hx ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid1 xmap he) [Layout.offZ xmap, Layout.leafStride xmap]
      (Layout.Lemmas.one_ints0 xmap he)]
    rw [scalWith_eval]
    refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
    rw [ints_two, KernelLang.Lemmas.ofList_eq]
    rfl

/-- `scalImpl` is the launch `Ops.scal` is defined as, in every model and on every backend. -/
theorem scalImpl_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalImpl a xs xmap hx
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
        (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
        (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
        (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  unfold scalImpl
  split
  · exact scalLeaf_eq a xs _ _
  · exact scalWith_eq a xs _ (by assumption) _ rfl _ rfl

end NumLean.KernelLang.Ops.Internal
