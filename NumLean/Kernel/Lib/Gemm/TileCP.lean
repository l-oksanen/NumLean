/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.TileC

/-!
# The matrix product on the host with `B` packed into panels

`gemmTileC` (`Lib/Gemm/TileC.lean`) reads, for every `k`, `tn` consecutive entries of a row of `B` that lies `J`
entries after the one before. For a large `B` that is a new page of memory at every `k`, which a CPU does not
follow, so the tiles read a copy of `B` in the order they use it (`docs/performance/host.md`):

* `gemmPackB tn`: `B` copied once into **panels**, for every matrix of a batch and through any offset and strides of
  `B` (a transposed `B` too). The panel `gx` of a matrix is the `K x tn` columns of the tile column `gx`, row-major,
  so a tile reads `tn K` consecutive scalars; the tiles of a batch read them through `gemmTileC`
  (`Gemm.Lemmas.readB_panels`);
* `gemmTileCP tm tn`: `gemmTileC tm tn` reading the panels, the rows of tiles in blocks;
* `Gemm.packStores`, `Gemm.tileCPStores`, `Gemm.packSig`: the specification side.

The terms and their order are those of `gemmTileC`: the same bits (`Gemm.Lemmas.getElem_tiledCP`,
`Lib/Gemm/PackedLemmas.lean`). The theorems are in `Lib/Gemm/TileCPLemmas.lean` (proved in
`Lib/Internal/Gemm/TileCP.lean`); the launches `Gemm.packB`, `Gemm.tiledCP` are in `Lib/Gemm/Packed.lean`. The
other kernels of the product are in `Lib/Gemm.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The kernels -/

/-- **The panels of a batch of matrices `B`**: the group `(b, k, gx)` stores the `tn` entries of the row `k` of the
matrix `b` in the tile column `gx`, from the column `start = min (J - tn) (gx tn)` (as in `gemmTileC`), at
`((b GX + gx) K + k) tn + n` of the panels (`GX` the extent of the last axis of the grid). The entry `(k, j)` of
the matrix `b` is read at `bo + b bb + k br + j bc`: `B` through any strides (a column-major `B` too). Over the grid
`[NB, K, ⌈J / tn⌉]`, for `tn ≤ J`. The host runs the grid as nested loops, so that no index is divided per scalar;
the column of tiles is the inner one, so that a row-major `B` is read in order. -/
def gemmPackB (tn : Nat) : Kernel :=
  kernel% (J K bo bb br bc : int) [B] -> [Bp] items [_tz < 1, _ty < 1, _tx < 1] groups [b, k, gx] =>
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    for% n in [0:tn] do
      Bp[((b * oextent(2) + gx) * K + k) * ↑(tn) + n] := B[bo + b * bb + k * br + (col0 + n) * bc]

derive_steps gemmPackB

/-- **`gemmTileC` on the panels of `B`** (`gemmPackB`), **the rows of tiles in blocks**: the tile `(gy, gx)` reads
the term `k` of its column `n` at `(gx K + k) tn + n` of the panels instead of at `k J + col0 + n` of `B`; the rest
is the text of `gemmTileC`. The grid is `[YB, GX, MB]`: the group `(yb, gx, yi)` is the tile in the row
`gy = yb MB + yi` and the column `gx` of tiles. The host runs the grid as three nested loops, so a block of `MB`
rows of tiles is multiplied by every panel before the next block: its rows of `A` stay in the cache while the
panels go by (with one block, `YB = 1`, the order of `gemmTileC`: every row of tiles for a panel, all of `A`
read once per panel). A tile beyond the last row (`gy tm ≥ I`, when `YB MB` is more than the rows of tiles)
stores nothing. -/
def gemmTileCP (tm tn : Nat) : Kernel :=
  kernel% (I J K : int) (alpha : real) [A, Bp] -> [C] items [_tz < 1, _ty < 1, _tx < 1] groups [yb, gx, yi] =>
    let row0 := min(I - ↑(tm), (yb * oextent(2) + yi) * ↑(tm))
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for k in [0:K] do
      acc := mat% m in [0:tm], n in [0:tn] => fma(A[(row0 + m) * K + k], Bp[(gx * K + k) * ↑(tn) + n], acc[m, n])
    if (yb * oextent(2) + yi) * ↑(tm) <= I - ↑(tm) && gx * ↑(tn) <= J - ↑(tn) then
      for% m in [0:tm] do
        for% n in [0:tn] do
          C[(row0 + m) * J + (col0 + n)] := alpha * acc[m, n]
    else
      for% m in [0:tm] do
        for% n in [0:tn] do
          if row0 + m >= (yb * oextent(2) + yi) * ↑(tm) && col0 + n >= gx * ↑(tn) then
            C[(row0 + m) * J + (col0 + n)] := alpha * acc[m, n]

derive_steps gemmTileCP

/-! ### The specification side -/

/-- **The stores of the tile `(gy, gx)` of `gemmTileCP`**: those of `Gemm.tileCStores`, the term `k` of the column
`n` read from the panels `Bp` at `(gx K + k) tn + n`. The specification side of `gemmTileCP`
(`Gemm.Lemmas.evalGroup_tileCP`). -/
def Gemm.tileCPStores {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (tm tn I J K : Nat) (alpha : R) (A Bp : BufView R .real) (gy gx : Nat) : List (Int × R) :=
  (List.finRange tm).flatMap fun m => (List.finRange tn).flatMap fun n =>
    if (gy : Int) * (tm : Int) ≤ Gemm.tileStart I tm gy + (m.val : Int)
        ∧ (gx : Int) * (tn : Int) ≤ Gemm.tileStart J tn gx + (n.val : Int) then
      [((Gemm.tileStart I tm gy + (m.val : Int)) * (J : Int) + (Gemm.tileStart J tn gx + (n.val : Int)),
        alpha * Update.fmaSum
          (fun k => A.read ((Gemm.tileStart I tm gy + (m.val : Int)) * (K : Int) + (k : Int)))
          (fun k => Bp.read (((gx : Int) * (K : Int) + (k : Int)) * (tn : Int) + (n.val : Int))) K)]
    else []

/-- The signature of `gemmTileCP`: `I`, `J`, `K`, `alpha`; `A` and the panels; `C`. -/
abbrev Gemm.tileCPSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.real], bufs := [Ty.real, Ty.real], outs := [Ty.real] }

/-- The signature of `gemmPackB`: `J`, `K`, the offset and the strides of `B` (`bo`, `bb`, `br`, `bc`); `B`; the
panels. -/
abbrev Gemm.packSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.int, Ty.int, Ty.int], bufs := [Ty.real], outs := [Ty.real] }

/-- **The stores of the group `(b, k, gx)` of `gemmPackB`** over a grid with `GX` columns of tiles: for every
`n < tn`, the entry `(k, start + n)` of the matrix `b`, read at `bo + b bb + k br + (start + n) bc`, at
`((b GX + gx) K + k) tn + n`. The specification side of `gemmPackB` (`Gemm.Lemmas.evalGroup_packB`). -/
def Gemm.packStores {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (tn J K GX : Nat) (bo bb br bc : Int) (B : BufView R .real) (b k gx : Nat) : List (Int × R) :=
  (List.finRange tn).map fun n =>
    (((((b : Int) * (GX : Int) + (gx : Int)) * (K : Int) + (k : Int)) * (tn : Int) + (n.val : Int)),
      B.read (bo + (b : Int) * bb + (k : Int) * br + (Gemm.tileStart J tn gx + (n.val : Int)) * bc))

end NumLean.KernelLang
