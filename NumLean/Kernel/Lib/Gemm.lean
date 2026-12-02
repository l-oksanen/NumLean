module

public import NumLean.Kernel.IR.Steps
public import NumLean.Kernel.Lib.Prim

/-!
# The matrix product: the specification side

The kernels of the matrix product, in `Lib/Gemm/`:

| file | kernels | written for | launched by |
|---|---|---|---|
| `Gemm/Tiled.lean` | `gemmTiled ts`: a work-group program, tiles in shared memory | a device | tests, examples |
| `Gemm/RegB.lean` | `gemmRegB`: register-blocked, a batch per launch | a device | `Ops.gemmNewD` |
| `Gemm/TileC.lean` | `gemmTileC tm tn`: a tile of the product per work item | the host | `Host/Ops/Gemm.lean` |
| `Gemm/Entry.lean` | `gemmBatch`, `gemmEntryA`: an entry per work item | both | `Ops.gemmNewR`, `Host/Ops/Gemm.lean` |

`Gemm/Entry.lean` also holds the launches on flat matrices `Gemm.entries` and `Gemm.tiledC`, the reference of the
compiled launches of the host.

Every entry of every kernel is the fold `acc + A[i, k] * B[k, j]` over `k = 0, …, K - 1` in order, each term added
by one fused multiply-add: `Gemm.entry` here, `Update.fmaSum` (`Lib/Update.lean`) for the kernels per entry and the
tiles of the host.

This file holds the functions of the specification that the kernels share: the positions of a work item in its
group and of a group in the grid (`Gemm.wty`, `Gemm.wtx`, `Gemm.ty`, `Gemm.tx`, `Gemm.gy`, `Gemm.gx`, `Gemm.row`,
`Gemm.col`), the positions of the entries of a work item of a register-blocked product (`Gemm.regRow`,
`Gemm.regCol`) and the fold `Gemm.entry`. The theorems are in `Lib/GemmLemmas.lean`, in the namespace
`Gemm.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Gemm

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The row of the work item `lid` in a work-group of `wy x wx` work items. -/
def wty (wy wx lid : Nat) : Nat := lid / wx % wy
/-- The column of the work item `lid` in a work-group of `wy x wx`. -/
def wtx (wx lid : Nat) : Nat := lid / 1 % wx
/-- The row of the work item `lid` in a square `ts x ts` group (`wty`). -/
def ty (ts lid : Nat) : Nat := wty ts ts lid
/-- The column of the work item `lid` in a square group (`wtx`). -/
def tx (ts lid : Nat) : Nat := wtx ts lid
/-- The row, inside the tile of its group, of the entry `m` of a work item in the row `ty` of a work-group with
`wy` rows: the entries come in contiguous groups of `v` rows. -/
def regRow (wy v ty m : Nat) : Nat := ty * v + (m / v * (v * wy) + m % v)
/-- The column, inside the tile, of the entry `n` of a work item in the column `tx`. -/
def regCol (wx v tx n : Nat) : Nat := tx * v + (n / v * (v * wx) + n % v)

/-- The row of the group `g` in a grid with `gyn` rows and `gxn` columns of groups: what the kernel reads
(`Expr.gaxis 2 0`), which is `g / gxn` (`Gemm.Internal.gy_eq`). It is below `gyn` for a group of the grid
(`Gemm.Internal.gy_lt`). -/
def gy (gyn gxn g : Nat) : Nat := axisIndex [gyn, gxn] g 2 0
/-- The column of the group `g` in the grid. -/
def gx (gxn g : Nat) : Nat := g / 1 % gxn
/-- The row of the output of the work item. -/
def row (ts gyn gxn g lid : Nat) : Nat := gy gyn gxn g * ts + ty ts lid
/-- The column of the output of the work item. -/
def col (ts gxn g lid : Nat) : Nat := gx gxn g * ts + tx ts lid

/-- The fold of the first `n` terms of the entry `(i, j)` of the product, in the order of `k`, from `0`: every term
`A[i, k] * B[k, j]` is added by one fused multiply-add (`ROps.fma`: one rounding on floats). Over `ℝ` it is the sum
of the terms (`Gemm.Lemmas.entry_real`). -/
def entry (A B : BufView R .real) (J K : Nat) (i j : Nat) : Nat → R
  | 0 => 0
  | n + 1 => ROps.fma (A.read (((i * K + n : Nat) : Int))) (B.read (((n * J + j : Nat) : Int))) (entry A B J K i j n)

end Gemm

end NumLean.KernelLang
