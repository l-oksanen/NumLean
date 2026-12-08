/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Steps
public import NumLean.Kernel.Lib.Prim

/-!
# The matrix product: the specification side

The kernels of the matrix product are in `Lib/Gemm/`. This docstring relates them; this file holds the functions
of the specification they share.

## An entry of the product

Every kernel computes an entry `(i, j)` the same way: **the terms `A[i, k] * B[k, j]` added in the order of `k`,
from `0`, each by one fused multiply-add**, then (where the kernel has `alpha`) one product by `alpha`. So all of
them give the same bits. The fold is written twice:

* `Gemm.entry A B J K i j n` (here): on two flat row-major matrices, for the work-group programs;
* `Update.fmaSum f g n` (`Lib/Update.lean`): on two functions `f k`, `g k`, for the kernels per entry and the
  tiles of the host.

`Ops.Lemmas.entry_eq_fmaSum` (`Kernel/Ops/GemmLemmas.lean`) says they are equal. Over `ℝ` the fold is the sum of
the terms (`Gemm.Lemmas.entry_real`).

## The reference

`gemmBatch` (`Gemm/Entry.lean`): a batch of products of row-major matrices, one work item per entry of the
output. `Ops.gemmNew` (`Kernel/Ops/Gemm.lean`) is one launch of it on the gathered operands: the plain product,
which the faster operations are proved equal to. Its entries are `Ops.Lemmas.getElem_gemmNew`
(`Kernel/Ops/GemmLemmas.lean`).

## The variants

Each computes the entries of the reference faster, for one backend.

| kernel | file | what distinguishes it | who runs it | equal to the reference by |
|---|---|---|---|---|
| `gemmEntryA` | `Gemm/Entry.lean` | one matrix, an entry per work item, the indices read from the launch (no division); the launch `Gemm.entries` | the host, for a matrix smaller than a tile (`Host.Ops.entries`) | `Gemm.Lemmas.getElem_entries` (`Gemm/EntryLemmas.lean`) |
| `gemmTileC tm tn` | `Gemm/TileC.lean` | a `tm x tn` tile of one product of a batch per work item, its sums in registers, no shared memory, the operands read through their offsets and strides (`B` in place or from panels); the launch `Gemm.tiledC` (`Gemm/Entry.lean`) | the host (`Host.Ops.tiledC`) | `Gemm.Lemmas.getElem_tiledC` (`Gemm/EntryLemmas.lean`) |
| `gemmPackB tn`, `gemmTileCP tm tn` | `Gemm/TileCP.lean` | `B` copied into panels first (every matrix of a batch, through any strides), the tiles of `gemmTileC` reading them, the rows of tiles in blocks; the launches `Gemm.packB`, `Gemm.tiledCP` (`Gemm/Packed.lean`) | the host, for large products and a `B` without consecutive columns (`Host.Ops.tiledCP`, `Host.Ops.tiledPanels`) | `Gemm.Lemmas.read_packB`, `getElem_tiledCP` (`Gemm/PackedLemmas.lean`) |
| `gemmRegB` | `Gemm/RegB.lean` | a work-group computes a block of the product, each work item several entries, the tiles of `A` and `B` staged in shared memory; a batch per launch, `alpha` in the kernel | a device, through the constants `gemmRegB128`, … of `Kernel/Ops/GemmBlocks.lean` (`Ops.gemmNewByBlocks`) | `Gemm.Lemmas.evalGroup_regB` (`Gemm/RegBLemmas.lean`) |
| `gemmPipe` | `Gemm/Pipe.lean` | `gemmRegB` with the loads of the next tile in the step that adds the terms of this one; only for launches that satisfy `Gemm.ExactOK` | a device, through `gemmPipe128`, `gemmPipe64` (`Ops.gemmNewByBlocks`) | `Gemm.Lemmas.evalGroup_pipe` (`Gemm/PipeLemmas.lean`) |
| `gemmTiled ts` | `Gemm/Tiled.lean` | the simplest work-group program: an entry per work item, tiles in shared memory, no batch and no `alpha` | no operation: an example and a test kernel | `Gemm.Lemmas.evalGroup_tiled` (`Gemm/TiledLemmas.lean`) |

The lemmas of the table give the entries of a kernel or of its launch as the fold above. The operations are
related to the reference by two theorems:

* the device: `Ops.gemmNewByBlocks` is `Ops.gemmNew` (`Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`,
  `Kernel/Ops/GemmLemmas.lean`);
* the host: `Host.gemmNewByTiles` is `Ops.gemmNew` (`Host.Lemmas.gemmNewByTiles_eq`,
  `Kernel/Host/Ops/GemmLemmas.lean`).

## This file

The functions of the specification that the work-group programs share:

* `Gemm.wty`, `Gemm.wtx`, `Gemm.ty`, `Gemm.tx`: the position of a work item in its group;
* `Gemm.gy`, `Gemm.gx`: the position of a group in the grid; `Gemm.row`, `Gemm.col`: the entry of a work item of
  `gemmTiled`;
* `Gemm.regRow`, `Gemm.regCol`: the positions of the entries of a work item of a register-blocked product;
* `Gemm.entry`: the fold.

The theorems are in `Lib/GemmLemmas.lean`, in the namespace `Gemm.Lemmas`.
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
of the terms (`Gemm.Lemmas.entry_real`). `Update.fmaSum` (`Lib/Update.lean`) is the same fold on two functions
(`Ops.Lemmas.entry_eq_fmaSum`, `Kernel/Ops/GemmLemmas.lean`). -/
def entry (A B : BufView R .real) (J K : Nat) (i j : Nat) : Nat → R
  | 0 => 0
  | n + 1 => ROps.fma (A.read (((i * K + n : Nat) : Int))) (B.read (((n * J + j : Nat) : Int))) (entry A B J K i j n)

end Gemm

end NumLean.KernelLang
