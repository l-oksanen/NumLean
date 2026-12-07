/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.Approx
public import NumLean.Mathlib.Rounding.BinaryFormat
public import NumLean.Mathlib.Rounding.DoubleWord
public import NumLean.Mathlib.Rounding.ErrorFreeGrid
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Loop
public import NumLean.Mathlib.Rounding.Model
public import NumLean.Mathlib.Rounding.Nonoverlapping
public import NumLean.Mathlib.Rounding.SumOrders
public import NumLean.Mathlib.Rounding.SumTree
@[expose] public section

/-!
# The rounding toolkit, over `ℝ`

Pure real analysis, no NumLean types: an interpretation `toReal`, a finiteness predicate and a
rounding model.

* `Model`, `Gamma`, `Approx`: `IsRoundingModel`, `gamma` and the approximation lemmas.
* `SumTree`, `SumOrders`: the error of a sum in any order. The exact sum of the leaves is
  `SumTree.eval` at `ℝ` (`eval_eq_sum_leaves`); `sequential` and `pairwise` are the concrete orders
  (`leaves_sequential`, `all_sequential`, `eval_pairwise`).
* `Loop`, `Kernels`: the left-to-right loops from `0` (list lemmas and their `Fin.foldl` forms),
  `dotLoop`, `loopUnderflow`, `dotLoop_error_le`, `gemvUnderflow`.
* `BinaryFormat`, `ErrorFreeGrid`, `DoubleWord`: the binary grid (`IsBinaryFloat`, `IsNearestFloat`,
  `OnGrid` "multiple of `2 ^ k`" and its algebra, the lattice lemmas stated with it), the error-free
  transformations and double-word addition.
* `Nonoverlapping`: the grid vocabulary of Shewchuk's nonoverlapping sums (`BelowGrid`, `magSum`,
  `Nonoverlapping`, on `OnGrid` of `BinaryFormat`), nearest-float rounding on it (`IsNearestFloat.onGrid`,
  `IsNearestFloat.belowGrid_of_add`) and the sign of a nonoverlapping list.

The operations that use it (`logSumExp`, `softmax`, `linearInterp`) are in `NumLean/Algorithms/`.
-/

