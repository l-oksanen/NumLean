/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ComplexMapLemmas
public import NumLean.Kernel.Ops.Map
public import NumLean.Kernel.Complex.Repr

/-!
# Element-wise maps of complex tensors: `cmap`, `czip`, `gatherRealMap`

The complex counterparts of `Ops.map`, `Ops.zip` (`Ops/Map.lean`), on tensors of a complex scalar `K` over its real
scalar `R` (`[RCOps R K]`), through the correspondence of `Complex/Repr.lean`: the tensor is handed to the kernel as
its flat storage of reals (`Cx.flatPairs`, the same storage under `PairStorage`), and the result is the same
storage read as complex scalars again (`Cx.ofFlatPairs`).

* `cmap k rparams cparams xs xmap hx`: **`xs[xmap t] := k(xs[xmap t])`**, the other entries unchanged: one launch in
  place of `ComplexMapExpr.cmapN k` (`Lib/ComplexMap.lean`) over the normalised axes of the layout;
* `czip k rparams cparams xs xmap hx ys ymap`: **`xs[xmap t] := k(xs[xmap t], ys[ymap t])`**: one launch in place
  over the normalised axes of the two layouts;
* `gatherRealMap k rparams cparams xs xmap`: **the real tree `k` at the entries of a layout, into a fresh real tensor**:
  `out[t] := k(xs[xmap t])` for the `t` of the shape in the order of `IndexType.fromFin`: one launch of
  `RealMapExpr.rgmapN k`. What a backend reduces (`tensorMapSum`, `tensorMapMax` of `ComplexTensorKernelOps`);
* `cmapFlat`, `czipFlat`: the launches on the flat storages.

Every entry is the tree on pairs (`ComplexMapExpr.evalP`) in every model, so for a complex scalar that computes on
pairs (`ComplexPairMapArith`: `Complex64`, `Complex32`) **the map (zip) of `f` when the tree computes `f`**:
exactly `Vector.tensorMap f` (`Vector.tensorZip f`), the laws of `LawfulComplexTensorKernelOps`
(`Ops.Lemmas.toVector_cmap`, `toVector_czip`, `Ops/ComplexMapLemmas.lean`, proved in
`Ops/Internal/ComplexMap.lean`).

There are no theorems here.

Compiled counterpart: `Host.cmapRunFn₁`, `Host.czipRunFn₂` for `cmap`, `czip` (`Host/Ops/ComplexMap.lean`), joined
by `Host.Lemmas.toVector_cmapRunFn₁`, `toVector_czipRunFn₂` (the law that `Ops.Lemmas.toVector_cmap`,
`toVector_czip` state). `gatherRealMap` has none: a device backend runs it.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

section Flat

variable {R K Rs : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **`xs[xmap t] := k(xs[xmap t])` on the flat storage of `n` complex entries**, in place: one launch of
`ComplexMapExpr.cmapN k` over the normalised axes of the layout. -/
@[inline, jit_unfold] def cmapFlat {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor R (Fin (n * 2)) :=
  let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
  let g := Layout.grid1 xmap
  (k.cmapN g.dims.length).runInPlace (k.layoutParams _ (fun j => l.getD j 0) rparams cparams)
    (AnyBuf.ofTensor xs, ()) g .here
    (ComplexMapExpr.Lemmas.cmapN_independent k _ _ rparams cparams _ _ (n * 2)
      (Layout.Lemmas.posN_ints0_inj xmap hx))
    (ComplexMapExpr.Lemmas.cmapN_inPlace k _ _ rparams cparams _ _ (n * 2))
    (K := k.cmapFamCached g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

/-- **`xs[xmap t] := k(xs[xmap t], ys[ymap t])` on the flat storages of complex entries**, in place in `xs`: one
launch of `ComplexMapExpr.cmapN k` over the normalised axes of the two layouts. -/
@[inline, jit_unfold] def czipFlat {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) :
    Tensor R (Fin (n * 2)) :=
  let ax := Layout.axes2 xmap ymap
  let l := (Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)
  let g := Layout.grid2 xmap ymap
  (k.cmapN g.dims.length).runInPlace (k.layoutParams _ (fun j => l.getD j 0) rparams cparams)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) g .here
    (ComplexMapExpr.Lemmas.cmapN_independent k _ _ rparams cparams _ _ (n * 2) (Lemmas.zip_posX_inj xmap ymap hx))
    (ComplexMapExpr.Lemmas.cmapN_inPlace k _ _ rparams cparams _ _ (n * 2))
    (K := k.cmapFamCached g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

/-- **`out[t] := k(xs[xmap t])` for every `t` of the shape, into a fresh real tensor**, on the flat storage of the
complex entries: one launch of `RealMapExpr.rgmapN k` over the normalised axes of the layout. -/
@[inline, jit_unfold] def rgmapFlat {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) : R^[shape.numel] :=
  let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
  let g := Layout.grid1 xmap
  (k.rgmapN g.dims.length).runNew (k.layoutParams _ (fun j => l.getD j 0) rparams cparams)
    (AnyBuf.ofTensor xs, ()) g shape.numel
    (RealMapExpr.Lemmas.rgmapN_independent k _ _ rparams cparams _ _ shape.numel)
    (K := k.rgmapFamCached g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

end Flat

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **`xs[xmap t] := k(xs[xmap t])` on a complex tensor through a layout of any rank**, the other entries
unchanged: the storage read as its parts, one launch in place, read as complex scalars again. -/
@[inline, jit_unfold] def cmap {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    Tensor K (Fin n) :=
  Cx.ofFlatPairs (cmapFlat k rparams cparams (Cx.flatPairs xs) xmap hx)

/-- **`xs[xmap t] := k(xs[xmap t], ys[ymap t])` on complex tensors through two layouts of any rank**, in place in
`xs`. -/
@[inline, jit_unfold] def czip {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  Cx.ofFlatPairs (czipFlat k rparams cparams (Cx.flatPairs xs) xmap hx (Cx.flatPairs ys) ymap)

/-- **The real tree `k` at the entries of a complex tensor through a layout, into a fresh real tensor**:
`out[t] := k(xs[xmap t])`, `t` in the order of `IndexType.fromFin`. -/
@[inline, jit_unfold] def gatherRealMap {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  rgmapFlat k rparams cparams (Cx.flatPairs xs) xmap

end NumLean.KernelLang.Ops
