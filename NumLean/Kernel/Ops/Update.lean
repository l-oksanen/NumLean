module

public import NumLean.Kernel.Lib.ScalNLemmas
public import NumLean.Kernel.Lib.ScatterNLemmas
public import NumLean.Kernel.Lib.ScatterOpNLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# `tensorScal` and `tensorMul` through NumLean's layouts of any rank

* `scatterOp op c P C cmap hc`: one launch of `scatterOpN op` over the normalised axes of the injective layout
  `cmap : Layout shape h(cn)`, in place: the entry of `C` at the position of the index `t` becomes
  `op.eval c C[cmap t] P[t]`, where `P` is a row-major operand;
* `scal a xs xmap hx` (`tensorScal`): `xs[xmap t] := a * xs[xmap t]`, one launch of `scalN` (`Lib/ScalN.lean`),
  the kernel with the one buffer `xs`;
* `mul xs xmap ys ymap hy` (`tensorMul`): `ys[ymap t] := ys[ymap t] * xs[xmap t]`, one launch of `scatterOp2N .mul`
  over the normalised axes of the shape for both layouts (those of `axpy`), the operand read through its layout.

Both take the numbers of their launch computed once (`scalWith`, `mulWith`, `Ops/Axpy.lean`): the axes are
normalised once, and not at all for a shape of one axis.

The theorems are in `Ops/UpdateLemmas.lean`, proved in `Ops/Internal/Update.lean`: every entry of `scatterOp`,
`scal` and `mul` in every model (`Lemmas.getElem_scatterOp`, `getElem_scal`, `getElem_mul`), and over `ℝ` `scal`
and `mul` are NumLean's `tensorScal` and `tensorMul`.

No theorem is kept here: the proofs the launches take are `Layout.Lemmas.posN_ints0_inj`
(`Lib/ScatterNLemmas.lean`) and `Lemmas.axpy_posY_inj` (`Ops/Axpy.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An update of the entries of a destination layout from a row-major operand**, in place. -/
def scatterOp {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  (scatterOpK op (Layout.grid1 cmap).dims.length).runInPlaceWith (scatterOpK.built op _) rfl (c, Env.ints (Layout.ints0 cmap) _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterOpN_inPlace op _ c _ _ _ _ cn)

/-! ### `scal` -/

/-- The launch of `scalN` on the grid `g` and the integers `l` of the layout. -/
def scalWith {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) : R^[n] :=
  (scalN g.dims.length).runInPlaceWith (scalN.built g.dims.length) rfl (a, Env.ofList l _)
    (AnyBuf.ofTensor xs, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- **`xs[xmap t] := a * xs[xmap t]`**: what NumLean's `tensorScal` takes. One launch of `scalN`, the kernel with
the one buffer `xs`; the axes are normalised once, and not at all for a shape of one axis. -/
def scal {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWith a xs xmap hx (Layout.grid1 xmap) rfl (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl
    else
      scalWith a xs xmap hx ⟨e, [e], rfl⟩ (Lemmas.one_grid1 xmap he) [Layout.offZ xmap, leafStride xmap]
        (Lemmas.one_ints0 xmap he)
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWith a xs xmap hx (gridD shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl

/-! ### `mul` -/

/-- The launch of `scatterOp2N .mul` on the grid `g` and the integers `l` of the two layouts (those of `axpyGrid`,
`axpyInts`). -/
def mulWith {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  (mulK g.dims.length).runInPlaceWith (mulK.built g.dims.length) rfl ((0 : R), Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hy))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: what NumLean's `tensorMul` takes. One launch of
`scatterOp2N .mul` over the normalised axes of the shape for both layouts, the operand read through its layout; the
axes are normalised once, and not at all for a shape of one axis. -/
def mul {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hy with
  | _, .leaf e, xmap, ymap, hy =>
    if he : e = 1 then
      mulWith xs xmap ys ymap hy (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      mulWith xs xmap ys ymap hy ⟨e, [e], rfl⟩ (Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap] (Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hy =>
    let ax := axpyAxes xmap ymap
    mulWith xs xmap ys ymap hy (gridD shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

end NumLean.KernelLang.Ops
