/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Steps
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Notation.Kernel

/-!
# The matrix product on the host: a tile of the product per work item

`gemmTileC tm tn`: a kernel without shared memory, one work item per group, written for one core of a CPU, where
a work item is an iteration of a loop and its small-array locals are registers. The other kernels of the product
are in `Lib/Gemm.lean`.

A work item computes a `tm x tn` tile of one matrix `C = A B` of a batch of products: every entry is the terms
`A[i, k] * B[k, j]` added in the order of `k`, from `0`, each by one fused multiply-add (the fold `Update.fmaSum`,
which is the fold of `Gemm.entry` and of `gemmBatch`), then one product by `alpha`. The `tm tn` sums of a work item
are independent chains, which a compiler computes side by side.

**The operands are read where they are, through their strides.** The entry `(i, k)` of the matrix `b` of `A` is at
`ao + b * ab + i * ar + k * ac`. The `tn` entries of `B` that a step of a tile reads are consecutive (they are one
or two vectors): the entry `k` of the column `n` of the tile `gx` of the matrix `b` of `B` is at
`bo + b * bb + gx * bg + k * br + col0 * bq + n` (`Gemm.readB`), which is

* `B` where it is, for a matrix whose columns have the stride `1`: `bg = 0`, `bq = 1`, so that the entry `(k, j)`
  is at `bo + b * bb + k * br + j` (`Gemm.Lemmas.readB_inPlace`);
* the panels of `B` (`gemmPackB`, `Lib/Gemm/TileCP.lean`), for any strides of `B`: `bo = 0`, `bb = ⌈J / tn⌉ K tn`,
  `bg = K tn`, `br = tn`, `bq = 0` (`Gemm.Lemmas.readB_panels`).

Row-major matrices from position `0` are `ao = 0`, `ab = I K`, `ar = K`, `ac = 1` and `bo = 0`, `bb = K J`,
`bg = 0`, `br = J`, `bq = 1`. The product is row-major: the entry `(i, j)` of the matrix `b` is at
`b * (I * J) + i * J + j`.

**The tiles at the end overlap their neighbours**: the tile `(gy, gx)` starts at the row `min (gy tm) (I - tm)`
and the column `min (gx tn) (J - tn)` (the picture is at `gemmTileC`). So for `I ≥ tm` and `J ≥ tn` a tile reads
entries of its matrices only, for every extent: nothing is tested and nothing is padded. A tile stores into the
row-major product the entries that no tile before it has, and a tile that is not moved inward stores all of them
without a test. So the launch is independent (`Kernel.Independent`: no two stores to one location, also of equal
values).

* `gemmTileC tm tn`: the kernel. Its launch is `Gemm.tiledC` (`Lib/Gemm/Entry.lean`); a matrix smaller than a tile
  takes `gemmEntryA` (`Gemm.entries`, the same file) or `gemmBatch`;
* `Gemm.tileStart`, `Gemm.tileCSig`, `Gemm.tileCStores`: the specification side.

The theorems are in `Lib/Gemm/TileCLemmas.lean`, in the namespace `Gemm.Lemmas`. The launches on NumLean's layouts
with compiled code are in `Kernel/Host/Ops/Gemm.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The tile `(gy, gx)` of `alpha` times the product `b` of a batch, stored into the row-major product**: the
`tm tn` sums of the tile (from the row `min (gy tm) (I - tm)` and the column `min (gx tn) (J - tn)`), and the
stores of the entries of the tile that no tile before it on an axis has: the entry `(m, n)` of the tile is stored,
at `b * (I * J) + (row0 + m) * J + (col0 + n)`, when `row0 + m ≥ gy tm` and `col0 + n ≥ gx tn`. A tile that is not
moved inward stores all its entries (the first branch: stores without a test, which a C compiler writes as
vectors). The operands are read through their strides (the module documentation): `A[b, i, k]` at
`ao + b * ab + i * ar + k * ac`, the term `k` of the column `n` of the tile at
`bo + b * bb + gx * bg + k * br + col0 * bq + n` of `B`.

The grid of groups is the batch, then the columns of tiles, then the rows of tiles (`groups [b, gx, gy]`: the
launch is over `[batch, ⌈J / tn⌉, ⌈I / tm⌉]`), so that the tiles that follow one another read the same columns of
`B`, and a team of threads shares the tiles of every matrix of the batch.

```
J = 10, tn = 4:   columns  0 1 2 3 4 5 6 7 8 9
tile 0 stores              x x x x
tile 1 stores                      x x x x
tile 2 (moved inward)                  . . x x      computes 6 to 9, stores 8 and 9
```

So no two work items store to one location (`Gemm.Lemmas.tileC_independent`), every entry is stored
(`Gemm.Lemmas.tileC_store_mem`), and for `I ≥ tm`, `J ≥ tn` every store is inside the product.

Two choices in the text are for the analysis of the bounds (`Kernel.boundsWhen`), which keeps three bounds of a
value, in the order of the program: the starts are written `min(I - tm, gy * tm)`, the bound by the extent first
(the bound of the position of a store that holds for every extent is the one by the two extents); and the test
of a tile that is not moved inward is written on the extents (`gy * tm ≤ I - tm`), not on the starts
(`row0 == gy * tm`, which the analysis would read as a bound of `row0`). -/
def gemmTileC (tm tn : Nat) : Kernel :=
  kernel% (I J K : int) (alpha : real) (ao ab ar ac bo bb bg br bq : int) [A, B] -> [C]
      items [_tb < 1, _ty < 1, _tx < 1] groups [b, gx, gy] =>
    let row0 := min(I - ↑(tm), gy * ↑(tm))
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for k in [0:K] do
      acc := mat% m in [0:tm], n in [0:tn] =>
        fma(A[ao + b * ab + (row0 + m) * ar + k * ac], B[bo + b * bb + gx * bg + k * br + col0 * bq + n],
          acc[m, n])
    if gy * ↑(tm) <= I - ↑(tm) && gx * ↑(tn) <= J - ↑(tn) then
      for% m in [0:tm] do
        for% n in [0:tn] do
          C[b * (I * J) + (row0 + m) * J + (col0 + n)] := alpha * acc[m, n]
    else
      for% m in [0:tm] do
        for% n in [0:tn] do
          if row0 + m >= gy * ↑(tm) && col0 + n >= gx * ↑(tn) then
            C[b * (I * J) + (row0 + m) * J + (col0 + n)] := alpha * acc[m, n]

derive_steps gemmTileC

/-- The first row (or column) of the tile number `a` of tiles of `t` along an axis of extent `ext`: `a t`, or
`ext - t` for the last tile, which overlaps the one before it. The specification side of `gemmTileC`. -/
def Gemm.tileStart (ext t a : Nat) : Int :=
  if (ext : Int) - (t : Int) < (a : Int) * (t : Int) then (ext : Int) - (t : Int) else (a : Int) * (t : Int)

/-- The signature of `gemmTileC`: `I`, `J`, `K`, `alpha`, the offset and the strides of `A` (`ao`, `ab`, `ar`,
`ac`) and of `B` (`bo`, `bb`, `bg`, `br`, `bq`); `A` and `B`; `C`. -/
abbrev Gemm.tileCSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.real, Ty.int, Ty.int, Ty.int, Ty.int, Ty.int, Ty.int, Ty.int, Ty.int,
      Ty.int],
    bufs := [Ty.real, Ty.real], outs := [Ty.real] }

/-- **Where the tiles of `tn` columns read the entry `(k, j)` of the matrix `b` of `B`**: in the column of tiles
`j / tn`, which starts at the column `Gemm.tileStart J tn (j / tn)`. The specification side of the loads of `B` of
`gemmTileC` and `gemmTileCP`; `Gemm.Lemmas.readB_inPlace` and `Gemm.Lemmas.readB_panels` are its two uses. -/
def Gemm.readB (tn J : Nat) (bo bb bg br bq : Int) (b k j : Nat) : Int :=
  bo + (b : Int) * bb + ((j / tn : Nat) : Int) * bg + (k : Int) * br + Gemm.tileStart J tn (j / tn) * bq
    + ((j : Int) - Gemm.tileStart J tn (j / tn))

/-- **The stores of the tile `(gy, gx)` of the product `b` of `gemmTileC`**, as pairs of a position of the
row-major product and a value: for every entry `(m, n)` of the tile that no tile before it has, `alpha` times the
fused fold of the `K` terms `A[b, row0 + m, k] * B[b, k, col0 + n]` (read through the strides of the operands), at
`b * (I * J) + (row0 + m) * J + (col0 + n)`. The specification side of `gemmTileC`
(`Gemm.Lemmas.evalGroup_tileC`). -/
def Gemm.tileCStores {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (tm tn I J K : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : BufView R .real) (b gy gx : Nat) :
    List (Int × R) :=
  (List.finRange tm).flatMap fun m => (List.finRange tn).flatMap fun n =>
    if (gy : Int) * (tm : Int) ≤ Gemm.tileStart I tm gy + (m.val : Int)
        ∧ (gx : Int) * (tn : Int) ≤ Gemm.tileStart J tn gx + (n.val : Int) then
      [((b : Int) * ((I : Int) * (J : Int)) + (Gemm.tileStart I tm gy + (m.val : Int)) * (J : Int)
          + (Gemm.tileStart J tn gx + (n.val : Int)),
        alpha * Update.fmaSum
          (fun k => A.read (ao + (b : Int) * ab + (Gemm.tileStart I tm gy + (m.val : Int)) * ar + (k : Int) * ac))
          (fun k => B.read (bo + (b : Int) * bb + (gx : Int) * bg + (k : Int) * br + Gemm.tileStart J tn gx * bq
            + (n.val : Int))) K)]
    else []

end NumLean.KernelLang
