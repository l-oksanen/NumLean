/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.Code
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Ops.ComplexMap
public import NumLean.Interface.ComplexTensorKernel

/-!
# Complex element-wise maps by the compiled kernel of their tree

The complex counterparts of `Host.mapRunFn₁`, `mapRunFn₂` (`Host/Ops/Map.lean`), what `Tensor.cmap`, `Tensor.czipWith`
run at `Complex32`, `Complex64` (`Host/MapCode.lean`):

* `Host.cmapRunFn₁ t F floor f rparams cparams hk xs xmap hx`: the map of `f` through the layout `xmap`. Below
  `floor` entries, or when the family `F` (the compiled members of `ComplexMapExpr.cmapFam t`, from the registry
  `Host.HasFamilyCode`) has no member for the number of normalised axes of `xmap`, **the instance of
  `ComplexTensorKernelOps`** runs `f` (NumLean's loop); otherwise **the compiled member**, one launch in place of
  `ComplexMapExpr.cmapN t` on the parts of the entries (`Ops.cmap`);
* `Host.czipRunFn₂`: the same for a zip (`Ops.czip`).

Both branches are `Vector.tensorMap f` (`Vector.tensorZip f`) **exactly** for a complex scalar that computes on
pairs (`ComplexPairMapArith`: `Complex64`, `Complex32`; `Host.Lemmas.toVector_cmapRunFn₁`,
`toVector_czipRunFn₂`, `Host/Ops/ComplexMapLemmas.lean`): the compiled entry is the tree on pairs, the arithmetic of
NumLean's complex scalars operation by operation (compiled with `-ffp-contract=off`). So the choice changes no bit
(`NaN` payloads aside), only the time.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [ComplexTensorKernelOps Ks K]

variable {q : Rank} {shape : Shape q}

/-- **The complex map of `f` through a layout**: the compiled member of `F` for the normalised axes of the layout
from `floor` entries on, NumLean's loop (the instance of `ComplexTensorKernelOps`) otherwise. -/
@[inline] def cmapRunFn₁ {nrparam ncparam : Nat} (t : ComplexMapExpr R K 1 nrparam ncparam)
    (F : Family (ComplexMapExpr.cmapFam t) R) (floor : Nat) (f : K → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₁ t rparams cparams f) {n : Nat} (xs : K^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) : K^[n] :=
  if shape.numel < floor then ComplexTensorKernelOps.tensorMap f t rparams cparams hk xs xmap hx
  else
    let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
    match F (Layout.grid1 xmap).dims.length with
    | some c =>
      Cx.ofFlatPairs ((t.cmapN (Layout.grid1 xmap).dims.length).runInPlaceHost c
        (t.layoutParams _ (fun j => l.getD j 0) rparams cparams)
        (AnyBuf.ofTensor (Cx.flatPairs (R := R) xs), ()) (Layout.grid1 xmap) .here
        (ComplexMapExpr.Lemmas.cmapN_independent t _ _ rparams cparams _ _ (n * 2)
          (Layout.Lemmas.posN_ints0_inj xmap hx))
        (ComplexMapExpr.Lemmas.cmapN_inPlace t _ _ rparams cparams _ _ (n * 2)))
    | none => ComplexTensorKernelOps.tensorMap f t rparams cparams hk xs xmap hx

/-- **The complex zip of `f` through two layouts**: the compiled member of `F` for the normalised axes of the two
layouts from `floor` entries on, NumLean's loop otherwise. -/
@[inline] def czipRunFn₂ {nrparam ncparam : Nat} (t : ComplexMapExpr R K 2 nrparam ncparam)
    (F : Family (ComplexMapExpr.cmapFam t) R) (floor : Nat) (f : K → K → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₂ t rparams cparams f) {m n : Nat} (xs : K^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : K^[m]) (ymap : Layout shape h(m)) : K^[n] :=
  if shape.numel < floor then ComplexTensorKernelOps.tensorZip f t rparams cparams hk xs xmap hx ys ymap
  else
    let ax := Layout.axes2 xmap ymap
    let l := (Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)
    match F (Layout.grid2 xmap ymap).dims.length with
    | some c =>
      Cx.ofFlatPairs ((t.cmapN (Layout.grid2 xmap ymap).dims.length).runInPlaceHost c
        (t.layoutParams _ (fun j => l.getD j 0) rparams cparams)
        (AnyBuf.ofTensor (Cx.flatPairs (R := R) xs), (AnyBuf.ofTensor (Cx.flatPairs (R := R) ys), ()))
        (Layout.grid2 xmap ymap) .here
        (ComplexMapExpr.Lemmas.cmapN_independent t _ _ rparams cparams _ _ (n * 2)
          (Ops.Lemmas.zip_posX_inj xmap ymap hx))
        (ComplexMapExpr.Lemmas.cmapN_inPlace t _ _ rparams cparams _ _ (n * 2)))
    | none => ComplexTensorKernelOps.tensorZip f t rparams cparams hk xs xmap hx ys ymap

end NumLean.KernelLang.Host
