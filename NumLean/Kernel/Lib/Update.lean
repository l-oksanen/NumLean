/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates in place through strided layouts

Store kernels whose first input buffer is the output (`StoreKernel.runInPlace`): the work item `i` updates one
entry of the output from the entry it holds.

* `scalS`: `y[yo + i ys] := a * y[yo + i ys]`;
* `gerS`: `A := alpha x yᵀ + A`, one work item per entry of a launch over the two axes of the matrix (its
  indices are the work item's own: nothing is divided), `A` with an offset and two strides.

The launches are independent when the layout of the destination is injective on the work items, and may store
into the buffer they read (`StoreKernel.InPlace`): a work item reads the output only at its own destination. The
theorems are in `Lib/UpdateLemmas.lean`. `Update.fmaSum` is the fused fold of the products, `Update.gerDest` the
destination of a work item of `gerS`.

`scalS.built`, `gerS.built` are the kernels of these store kernels (`StoreKernel.toKernel`) as constants, so that
a launch hands the backend the same kernel object every time (`Kernel/Run/Cached.lean`).

`Ops.scalAll` (`Kernel/Ops/Update.lean`) launches `scalS`, `Ops.gerByEntry` (`Kernel/Ops/Ger.lean`) launches `gerS`.
The updates through layouts of any rank are in `Lib/Update/Layout.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `y[yo + i ys] := a * y[yo + i ys]`. Buffer: `y`. -/
def scalS : StoreKernel where
  sig := { params := [.real, .int, .int], bufs := [.real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there .here))))
    (.ibin .mul .gid (.param (.there (.there (.there (.there .here)))))))
  val := (kernel% (slot loc : int) (a : real) (yo ys : int) [y] => return a * y[loc]).body

/-- The fused sum of the first `n` products `f k * g k`, in the order of `k`, from `0`: the fold of the entries of
the products (`gemmBatch`, `gemmTileC`, the products of `Kernel/Ops/`). `Gemm.entry` (`Lib/Gemm.lean`) is the same
fold on two flat matrices (`Ops.Lemmas.entry_eq_fmaSum`, `Kernel/Ops/GemmLemmas.lean`). -/
def Update.fmaSum {R : Type} [ROps R] (f g : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => ROps.fma (f n) (g n) (Update.fmaSum f g n)

/-- The destination of the work item `g = i J + j` of `gerS` on a launch over `I x J`: `ao + i ar + j ac`. -/
def Update.gerDest (J : Nat) (ao ar ac : Int) (g : Nat) : Int :=
  ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac

/-- **The rank-one update in place**: `A[ao + i ar + j ac] := (alpha * x[xo + i xs]) * y[yo + j ys] +
A[ao + i ar + j ac]`, fused, for the work item `(i, j)` of a launch over the two axes `I x J` (`Expr.gaxis 2 0`,
`Expr.gaxis 2 1`: on a device the indices of the work item, nothing is divided). Buffers: `A`, `x`, `y`. -/
def gerS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  count := .ret (.litInt 1)
  -- the destination `ao + i ar + j ac`
  dest := .ret (.ibin .add (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there .here))))))))
      (.ibin .mul (.gaxis 2 0) (.param (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))
    (.ibin .mul (.gaxis 2 1)
      (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
  val := (kernel% (slot loc : int) (alpha : real) (xo xs yo ys ao ar ac : int) [A, x, y] @[i < _I, j < _J] =>
    return fma(alpha * x[xo + i * xs], y[yo + j * ys], A[loc])).body

/-! ### The kernels, built once

A launch is `X.runInPlace … (K := X.built)`, which is `X.runInPlace …` by `rfl`. -/

/-- **The kernel of `scalS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def scalS.built : Kernel := scalS.toKernel

/-- **The kernel of `gerS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gerS.built : Kernel := gerS.toKernel

end NumLean.KernelLang
