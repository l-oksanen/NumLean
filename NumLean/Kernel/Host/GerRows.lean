module

public import NumLean.Kernel.Host.FrontP
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.GerRows

/-!
# The rank-one update of a matrix by rows or by columns, with compiled launches

`Host.Ops.gerD G L alpha x xmap y ymap A amap ha` is `Ops.gerD` (`Ops/GerRows.lean`) with the compiled launches:
`G : Host.GerCodes R` is the compiled code of the kernels of `gerRows` and `gerCols` (`Host.gerCodes32`,
`Host.gerCodes64` of `Host/Lib/GerRows.lean`) and `L` the codes of the library (`Host.codes32`, `Host.codes64`).

* For a **matrix** (`rows = .leaf I`, `cols = .leaf J`): `Host.Ops.gerMat G`, one compiled launch in place, of
  `gerRows` on the grid of the rows (`gerRowsL`) when the stride of the columns is at most the stride of the
  rows, of `gerCols` on the grid of the columns (`gerColsL`) otherwise. Its nine numbers are read from the three
  layouts (`Layout.offZ`, `Ops.leafStride`, `Ops.rowStride`, `Ops.colStride`): no list is built, nothing is
  normalised, nothing is gathered, and when nothing else holds `A` nothing is copied;
* otherwise `Host.Ops.gerR L` (two gathers and a launch of `gerK`).

The theorems are in `Host/GerRowsLemmas.lean`: `Host.Ops.Lemmas.gerD_eq`, the compiled form is `Ops.gerR` (and
`Ops.gerD`) through any instance of `KernelOps R`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The compiled code of the kernels of the rank-one update of a matrix** at the scalar `R`. -/
structure GerCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The update by rows (`Ops.gerRowsL`). -/
  rows : Code gerRows.toKernel R
  /-- The update by columns (`Ops.gerColsL`). -/
  cols : Code gerCols.toKernel R

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- `Ops.gerRowsL` with the compiled launch: **`A := alpha x yᵀ + A` for a matrix, by rows**, in place. -/
@[specialize] def gerRowsL (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) : R^[an] :=
  gerRows.runInPlaceHost G.rows
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Ops.Lemmas.gerRows_dest_inj amap ha))
    (Update.Lemmas.gerRows_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- `Ops.gerColsL` with the compiled launch: **`A := alpha x yᵀ + A` for a matrix, by columns**, in place. -/
@[specialize] def gerColsL (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) : R^[an] :=
  gerCols.runInPlaceHost G.cols
    (alpha, ((I : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (Ops.Lemmas.gerCols_dest_inj amap ha))
    (Update.Lemmas.gerCols_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- `Ops.gerMat` with the compiled launches: **`A := alpha x yᵀ + A` for a matrix**, in place, by rows when the
stride of the columns is at most the stride of the rows, by columns otherwise. -/
@[specialize] def gerMat (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) : R^[an] :=
  if colStride amap ≤ rowStride amap then gerRowsL G alpha x xmap y ymap A amap ha
  else gerColsL G alpha x xmap y ymap A amap ha

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `Ops.gerD` with the compiled launches: **`A := alpha x yᵀ + A` through layouts of any rank**, in place. For
a matrix one compiled launch by rows or by columns, without gathers and without a division; otherwise the
compiled `gerR`. It is `Ops.gerR` (`Lemmas.gerD_eq`). -/
@[specialize] def gerD (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerMat G alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerR L alpha x xmap y ymap A amap ha

end Ops

end NumLean.KernelLang.Host
