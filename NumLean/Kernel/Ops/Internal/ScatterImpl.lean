/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.UpdateImpl

/-!
# The run-time body of `Ops.scatterOp`: the numbers of the launch computed once

`Ops.scatterOp` (`Ops/Update.lean`) names the grid and the integers of its launch by functions of the layout of the destination,
each of which normalises the axes. `Internal.scatterImpl` is the same launch with the axes normalised once. A destination that is
one axis after the normalisation (a contiguous matrix) is launched on the operands (`StoreKernel.runOperands`), without a tuple.
It replaces the operation in compiled code (`Ops.Lemmas.scatterOp_eq_scatterImpl`, `@[csimp]`).

* `Internal.scatterWith`: the launch of a grid and a list of integers; `Internal.scatterOne`: of one axis, on the operands;
* `Internal.scatterImpl_eq`: the run-time body is the launch that the operation is defined as.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `updN op r true` on the grid `g` and the integers `l` of the layout of the destination. -/
@[jit_unfold]
def scatterWith {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) : R^[cn] :=
  (updN op g.dims.length true).runInPlace (K := updN.built op g.dims.length true) (c, Env.ofList l _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- The launch over the one axis `e` of the destination, from `o` by `s`, on the operands. -/
@[jit_unfold]
def scatterOne {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) (e : Nat) (hg : (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 cmap) (o s : Int)
    (hl : (fun j => [o, s].getD j 0) = Layout.ints0 cmap) : R^[cn] :=
  (updN op 1 true).runOperands (updN.built op 1 true) rfl true 2 1 rfl rfl c o s 0 0 0 0 0 0 C P P true e
    (by
      rw [ints_two, hl]
      refine Update.Lemmas.updN_independent op 1 c _ _ _ ⟨e, [e], rfl⟩ cn ?_
      have := Layout.Lemmas.posN_ints0_inj cmap hc
      rwa [← hg] at this)
    (Update.Lemmas.updN_inPlace op 1 c _ _ _ ⟨e, [e], rfl⟩ cn)

/-- The grid of a layout that has one axis after the normalisation. -/
theorem grid1_of_axes1 {cn e : Nat} {ss : List Int} (cmap : Layout shape h(cn)) (h : Layout.axes1 cmap = [(e, ss)]) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 cmap := by
  have hd : (Layout.grid1 cmap).dims = [e] := by
    show (Layout.axes1 cmap).map (·.1) = [e]
    rw [h]; rfl
  generalize Layout.grid1 cmap = g at hd
  obtain ⟨n, dims, hn⟩ := g
  subst hd
  have he : e = n := hn.symm
  subst he
  rfl

/-- The integers of a layout that has one axis after the normalisation. -/
theorem ints0_of_axes1 {cn e : Nat} {ss : List Int} (cmap : Layout shape h(cn)) (h : Layout.axes1 cmap = [(e, ss)]) :
    (fun j => [Layout.offZ cmap, ss.getD 0 0].getD j 0) = Layout.ints0 cmap := by
  unfold Layout.ints0
  rw [h]
  rfl

/-- The run-time body of `Ops.scatterOp`: the axes are normalised once; one axis is launched on the operands. -/
@[jit_unfold]
def scatterImpl {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  match h : Layout.axes1 cmap with
  | [(e, ss)] =>
    scatterOne op c P C cmap hc e (grid1_of_axes1 cmap h) (Layout.offZ cmap) (ss.getD 0 0) (ints0_of_axes1 cmap h)
  | ax =>
    scatterWith op c P C cmap hc (Grid.ofAxes shape.numel ax (h ▸ (Layout.grid1 cmap).n_eq)) (by subst h; rfl)
      (Layout.offZ cmap :: Axes.strides ax 0) (by subst h; rfl)

/-- The launch on a grid and a list of integers is the launch that `Ops.scatterOp` is defined as. -/
theorem scatterWith_eq {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterWith op c P C cmap hc g hg l hl
      = (updN op (Layout.grid1 cmap).dims.length true).runInPlace (K := updN.built op _ true)
        (c, Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
        (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn) := by
  subst hg
  unfold scatterWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- The launch on the operands is the launch that `Ops.scatterOp` is defined as. -/
theorem scatterOne_eq {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) (e : Nat) (hg : (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 cmap) (o s : Int)
    (hl : (fun j => [o, s].getD j 0) = Layout.ints0 cmap) :
    scatterOne op c P C cmap hc e hg o s hl
      = (updN op (Layout.grid1 cmap).dims.length true).runInPlace (K := updN.built op _ true)
        (c, Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
        (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn) := by
  rw [← scatterWith_eq op c P C cmap hc ⟨e, [e], rfl⟩ hg [o, s] hl]
  unfold scatterOne scatterWith
  refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
  refine Eq.trans ?_ (StoreKernel.Lemmas.runInPlace_eq_eval (updN op 1 true) (c, Env.ofList [o, s] _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) ⟨e, [e], rfl⟩ .here _ _ _ _).symm
  rw [ints_two, KernelLang.Lemmas.ofList_eq]
  rfl

/-- The run-time body is the launch that `Ops.scatterOp` is defined as, in every model and on every backend. -/
theorem scatterImpl_eq {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) :
    scatterImpl op c P C cmap hc
      = (updN op (Layout.grid1 cmap).dims.length true).runInPlace (K := updN.built op _ true)
        (c, Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
        (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
        (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn) := by
  unfold scatterImpl
  split
  · exact scatterOne_eq ..
  · exact scatterWith_eq ..

end NumLean.KernelLang.Ops.Internal
