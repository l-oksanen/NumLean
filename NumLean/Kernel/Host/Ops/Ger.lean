/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.Ger

/-!
# The rank-one update of a matrix by rows or by columns, with compiled launches

`Host.Ops.gerByRows G L alpha x xmap y ymap A amap ha` is `Ops.gerByRows` (`Ops/Ger.lean`) with the compiled launches:
`G : Host.GerCodes R` is the compiled code of the kernels of `gerRows` and `gerCols` (`Host.gerCodes32`,
`Host.gerCodes64` of `Host/Lib.lean`) and `L` the codes of the library (`Host.codes32`, `Host.codes64`).

* For a **matrix** (`rows = .leaf I`, `cols = .leaf J`): `Host.Ops.gerByRowsMat G`, one compiled launch in place, of
  `gerRows` on the grid of the rows (`gerRowsMat`) when the stride of the columns is at most the stride of the
  rows, of `gerCols` on the grid of the columns (`gerColsMat`) otherwise. Its nine numbers are read from the three
  layouts (`Layout.offZ`, `Layout.leafStride`, `Layout.rowStride`, `Layout.colStride`): no list is built, nothing is
  normalised, and when nothing else holds `A` nothing is copied. The vector that the launch reads along the
  consecutive entries of `A` (`y` by rows, `x` by columns) is gathered first when it is strided (`gerGatherY`,
  `gerGatherX`: one pass over the vector), so that the launch reads it with vector loads;
* otherwise `Host.Ops.gerGathered L` (two gathers and a launch of `gerN`).

The theorems are in `Host/Ops/GerLemmas.lean`: the compiled form is `Ops.gerByRows`
(`Host.Ops.Lemmas.gerByRows_eq`), which is `Ops.gerGathered` and `Ops.gerByEntry`, through any instance of
`KernelOps R`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- `Ops.gerRowsMat` with the compiled launch: **`A := alpha x yᵀ + A` for a matrix, by rows**, in place. -/
@[specialize] def gerRowsMat (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) (team : Nat := 1) : R^[an] :=
  gerRows.runInPlaceHost G.rows
    (alpha, ((J : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Layout.Lemmas.mat_inj amap ha))
    (Update.Lemmas.gerRows_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an) team

/-- `Ops.gerColsMat` with the compiled launch: **`A := alpha x yᵀ + A` for a matrix, by columns**, in place. -/
@[specialize] def gerColsMat (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) (team : Nat := 1) : R^[an] :=
  gerCols.runInPlaceHost G.cols
    (alpha, ((I : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (Ops.Lemmas.gerCols_dest_inj amap ha))
    (Update.Lemmas.gerCols_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an) team

/-- `Ops.gerByRowsMat` with the compiled launches: **`A := alpha x yᵀ + A` for a matrix**, in place, by rows when the
stride of the columns is at most the stride of the rows, by columns otherwise. -/
@[specialize] def gerByRowsMat (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) (team : Nat := 1) : R^[an] :=
  if Layout.colStride amap ≤ Layout.rowStride amap then gerRowsMat G alpha x xmap y ymap A amap ha team
  else gerColsMat G alpha x xmap y ymap A amap ha team

/-- **`y` is gathered first** (`gerByRows`): the launch goes by rows (`gerByRowsMat`), the columns of `A` have the
stride `1` and `y` has not. Gathered, `y` is read with vector loads like the row of `A`; in place, every entry of
`y` is loaded by itself. The gather is one pass over `J` entries and one launch (about 0.5 us), so only for a
matrix of `G.gatherFrom` entries or more (default `4096`, `64 x 64`, f64: the gather wins there, and loses 3.5 times
at `16 x 16`). -/
@[inline] def gerGatherY (G : GerCodes R) {I J an yn : Nat} (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ymap : Layout (.leaf J) h(yn)) : Bool :=
  decide (G.gatherFrom ≤ I * J) && decide (Layout.colStride amap ≤ Layout.rowStride amap) && Layout.colStride amap == 1 &&
    Layout.leafStride ymap != 1

/-- **`x` is gathered first** (`gerByRows`): the launch goes by columns, the rows of `A` have the stride `1` and `x`
has not (`gerGatherY` with the roles of the rows and the columns swapped). -/
@[inline] def gerGatherX (G : GerCodes R) {I J an xn : Nat} (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (xmap : Layout (.leaf I) h(xn)) : Bool :=
  decide (G.gatherFrom ≤ I * J) && decide (Layout.rowStride amap < Layout.colStride amap) && Layout.rowStride amap == 1 &&
    Layout.leafStride xmap != 1

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `Ops.gerByRows` with the compiled launches: **`A := alpha x yᵀ + A` through layouts of any rank**, in place. For
a matrix one compiled launch by rows or by columns, without a division, after a gather of the vector that the
launch reads along the consecutive entries of `A` when that vector is strided (`gerGatherY`, `gerGatherX`);
otherwise the compiled `gerGathered`. It is `Ops.gerGathered` (`Lemmas.gerByRows_eq`). -/
@[specialize] def gerByRows (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf I, _, .leaf J, xmap, ymap, amap, ha =>
    if gerGatherY G amap ymap then
      gerByRowsMat G alpha x xmap (gather L y ymap) (Layout.rowMajor (.leaf J)) A amap ha (L.team (I * J))
    else if gerGatherX G amap xmap then
      gerByRowsMat G alpha (gather L x xmap) (Layout.rowMajor (.leaf I)) y ymap A amap ha (L.team (I * J))
    else gerByRowsMat G alpha x xmap y ymap A amap ha (L.team (I * J))
  | _, _, _, _, xmap, ymap, amap, ha => gerGathered L alpha x xmap y ymap A amap ha

end Ops

end NumLean.KernelLang.Host
