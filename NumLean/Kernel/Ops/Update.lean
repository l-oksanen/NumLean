module

public import NumLean.Kernel.Lib.Update.LayoutLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Host.Compiled.Kernels

/-!
# `tensorScal`, `tensorMul` and the updates from a row-major operand through NumLean's layouts of any rank

* `scatterOp op c P C cmap hc`: the entry of `C` at the position of the index `t` in the injective layout
  `cmap : Layout shape h(cn)` becomes `op.eval c C[cmap t] P[t]`, in place, where `P` is a **row-major** operand
  over `shape`: one launch of `updN op r true` (`Lib/Update/Layout.lean`, the operand read at the work item, only
  the layout of `cmap` as integers) over the normalised axes of `cmap`. The scatters
  of a product into its destination (`Ops/Scatter.lean`) and the reference form of `tensorAxpySelf` are these;
* `scal a xs xmap hx` (`tensorScal`): `xs[xmap t] := a * xs[xmap t]`, one launch of `scalN`
  (`Lib/Update/Layout.lean`), the kernel with the one buffer `xs`;
* `mul xs xmap ys ymap hy` (`tensorMul`): `ys[ymap t] := ys[ymap t] * xs[xmap t]`, `update .mul`: one launch of
  `updN .mul` over the normalised axes of the shape for both layouts, the operand read through its layout.

Both take the numbers of their launch computed once (`scalWith`, `updateWith`): the axes are normalised once, and
not at all for a shape of one axis.

The theorems are in `Ops/UpdateLemmas.lean`, proved in `Ops/Internal/Update.lean`: every entry of `scatterOp`,
`scal` and `mul` in every model (`Lemmas.getElem_scatterOp`, `getElem_scal`, `getElem_mul`), and over `ℝ` `scal`
and `mul` are NumLean's `tensorScal` and `tensorMul`.

No theorem is kept here: the proofs the launches take are `Layout.Lemmas.posN_ints0_inj`
(`Lib/Update/LayoutLemmas.lean`) and `Lemmas.axpy_posY_inj` (`Ops/Axpy.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `updN op r true` on the grid `g` and the integers `l` of the layout: by the compiled code of the
table `F` when it has the member (on the team `team`), by the backend (`KernelOps`) otherwise. -/
@[specialize] def scatterOpWith {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap)
    (F : Host.Family (fun r => (updN op r true).toKernel) R := Host.Family.nil) (team : Nat := 1) : R^[cn] :=
  F.runInPlaceStoreKernelOr g.dims.length (c, Env.ofList l _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)
    team (updN.built op g.dims.length true)

/-- **An update of the entries of a destination layout from a row-major operand**, in place: one launch of
`updN op r true` over the normalised axes of `cmap` (normalised once), the operand read at the work item. `F` is
the table of compiled code of the launch and `team` its team word (`scatterOpWith`): without them the backend
launches, and the result is the same tensor for every `F` and `team` (`Internal.scatterOp_eq_ref`). -/
@[specialize] def scatterOp {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective)
    (F : Host.Family (fun r => (updN op r true).toKernel) R := Host.Family.nil) (team : Nat := 1) : R^[cn] :=
  let ax := Layout.axes1 cmap
  scatterOpWith op c P C cmap hc (gridD shape.numel ax (Layout.grid1 cmap).n_eq) rfl
    (Layout.offZ cmap :: Axes.strides ax 0) rfl F team

/-! ### `scal` -/

/-- The launch of `scalN` on the grid `g` and the integers `l` of the layout: by the compiled code of the table
`F` when it has the member (on the team `team`), by the backend (`KernelOps`) otherwise. -/
@[specialize] def scalWith {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap)
    (F : Host.Family (fun r => (scalN r).toKernel) R := Host.Family.nil) (team : Nat := 1) : R^[n] :=
  F.runInPlaceStoreKernelOr g.dims.length (a, Env.ofList l _) (AnyBuf.ofTensor xs, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_inPlace _ a _ _ _ n)
    team (scalN.built g.dims.length)

/-- **`xs[xmap t] := a * xs[xmap t]`**: what NumLean's `tensorScal` takes. One launch of `scalN`, the kernel with
the one buffer `xs`; the axes are normalised once, and not at all for a shape of one axis. `F` is the table of
compiled code of the launch and `team` its team word (`scalWith`): without them the backend launches, and the
result is the same tensor for every `F` and `team` (`Internal.scal_eq_ref`). -/
@[specialize] def scal {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (F : Host.Family (fun r => (scalN r).toKernel) R := Host.Family.nil) (team : Nat := 1) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWith a xs xmap hx (Layout.grid1 xmap) rfl (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl F team
    else
      scalWith a xs xmap hx ⟨e, [e], rfl⟩ (Lemmas.one_grid1 xmap he) [Layout.offZ xmap, Layout.leafStride xmap]
        (Lemmas.one_ints0 xmap he) F team
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWith a xs xmap hx (gridD shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl F team

/-! ### `mul` -/

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: what NumLean's `tensorMul` takes. One launch of `updN .mul` over the
normalised axes of the shape for both layouts (`update`), the operand read through its layout. -/
def mul {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  update .mul 0 xs xmap ys ymap hy

end NumLean.KernelLang.Ops
