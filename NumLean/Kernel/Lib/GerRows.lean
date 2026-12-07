/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.StoreKernel

/-!
# The rank-one update of a matrix, one work item per row or per column

Two store kernels with a prelude (`StoreKernel .real (some .real)`, `Run/StoreKernel.lean`) for
`A[ao + i ar + j ac] := (alpha * x[xo + i xs]) * y[yo + j ys] + A[ao + i ar + j ac]`, fused, in place. The matrix
has an offset and two strides (row-major, column-major, strided), and the two vectors are read through their own
offsets and strides: nothing is gathered, and the row and the column of an entry are the work item and the slot,
with no division.

* `gerRows`: the launch has one axis, the **rows**. The work item `i` computes `alpha * x[xo + i xs]` once (its
  prelude) and stores the `J` entries of its row, the slots `s < J`:
  `A[ao + i ar + s ac] := fma(alpha * x[xo + i xs], y[yo + s ys], A[ao + i ar + s ac])`.
  Parameters: `alpha`, then `J`, `xo`, `xs`, `yo`, `ys`, `ao`, `ar`, `ac`. Buffers: `A`, `x`, `y`.
* `gerCols`: the launch has one axis, the **columns**. The work item `j` reads `y[yo + j ys]` once (its prelude)
  and stores the `I` entries of its column, the slots `s < I`:
  `A[ao + s ar + j ac] := fma(alpha * x[xo + s xs], y[yo + j ys], A[ao + s ar + j ac])`.
  Parameters: `alpha`, then `I`, `xo`, `xs`, `yo`, `ys`, `ao`, `ar`, `ac`. Buffers: `A`, `x`, `y`.

The value of an entry is the same floating-point expression in both, the one of `gerS` and `gerN`
(`Lib/Update.lean`, `Lib/Update/Layout.lean`), operand order included: `fma(alpha * x[row], y[column], A[destination])`.
The loop of the slots of `gerRows` runs along a row and that of `gerCols` along a column: a launch takes the one
whose loop has the smaller stride in the matrix. The entry of the other vector is in a local before the loop
(the prelude), so the loop of the generated code has no load at a fixed address, and the C compiler vectorises
it for an update in place when the strides of the loop are `1`.

`gerRowsK`, `gerColsK` are the kernels of the two (`StoreKernel.toKernel`) as constants, so that a launch hands the
backend the same kernel object every time (`Kernel/Run/Cached.lean`); they are what `@[kernel_extern]` compiles
(`Kernel/Host/Lib/GerRows.lean`). The host launches them (`Ops.gerByRows`, `Kernel/Ops/Ger.lean`;
`Host.Ops.gerByRows`, `Kernel/Host/Ops/Ger.lean`); a device takes `gerS`, one work item per entry.

The theorems (the slots of a work item, what a slot stores, independence, `StoreKernel.InPlace`) are in
`Lib/GerRowsLemmas.lean`, proved in `Lib/Internal/GerRows.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The rank-one update in place, by rows**: the work item `i` stores the `J` entries of its row,
`A[ao + i ar + s ac] := (alpha * x[xo + i xs]) * y[yo + s ys] + A[ao + i ar + s ac]`, fused, for the slots
`s < J`; `alpha * x[xo + i xs]` is computed once. Buffers: `A`, `x`, `y`. -/
def gerRows : StoreKernel .real (some .real) where
  sig := { params := [.real, .int, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  -- the number of columns `J`
  count := .ret (.param (.there (.there (.there .here))))
  pre := (kernel% (slot loc : int) (alpha : real) (J xo xs yo ys ao ar ac : int) [A, x, y] =>
    return alpha * x[xo + gid * xs]).body
  -- the destination `ao + gid * ar + slot * ac`
  dest := .ret (.ibin .add
    (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
      (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
    (.ibin .mul (.param .here)
      (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))
  val := (kernel% (slot loc : int) (t : real) (alpha : real) (J xo xs yo ys ao ar ac : int) [A, x, y] =>
    return fma(t, y[yo + slot * ys], A[loc])).body

/-- **The rank-one update in place, by columns**: the work item `j` stores the `I` entries of its column,
`A[ao + s ar + j ac] := (alpha * x[xo + s xs]) * y[yo + j ys] + A[ao + s ar + j ac]`, fused, for the slots
`s < I`; `y[yo + j ys]` is read once. Buffers: `A`, `x`, `y`. -/
def gerCols : StoreKernel .real (some .real) where
  sig := { params := [.real, .int, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  -- the number of rows `I`
  count := .ret (.param (.there (.there (.there .here))))
  pre := (kernel% (slot loc : int) (alpha : real) (I xo xs yo ys ao ar ac : int) [A, x, y] =>
    return y[yo + gid * ys]).body
  -- the destination `ao + slot * ar + gid * ac`
  dest := .ret (.ibin .add
    (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
      (.ibin .mul (.param .here)
        (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
    (.ibin .mul .gid
      (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))
  val := (kernel% (slot loc : int) (t : real) (alpha : real) (I xo xs yo ys ao ar ac : int) [A, x, y] =>
    return fma(alpha * x[xo + slot * xs], t, A[loc])).body

/-- **The kernel of `gerRows`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gerRowsK : Kernel := gerRows.toKernel

/-- **The kernel of `gerCols`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gerColsK : Kernel := gerCols.toKernel

end NumLean.KernelLang
