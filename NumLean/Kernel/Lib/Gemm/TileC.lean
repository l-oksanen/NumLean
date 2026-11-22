module

public import NumLean.Kernel.IR.Steps
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Notation.Kernel

/-!
# The matrix product on the host: a tile of the product per work item

Kernels without shared memory, one work item per group, written for one core of a CPU, where a work item is an
iteration of a loop and its small-array locals are registers. A work item computes a `tm x tn` tile of `C = A B`:
every entry is the terms `A[i, k] * B[k, j]` added in the order of `k`, from `0`, each by one fused multiply-add
(the fold `Update.fmaSum`, which is the fold of `Gemm.entry` and of `gemmBatch`); the `tm tn` sums of a work item
are independent chains, which a compiler computes side by side.

**The tiles at the end overlap their neighbours**: the tile `(gy, gx)` starts at the row `min (gy tm) (I - tm)`
and the column `min (gx tn) (J - tn)`.

```
J = 10, tn = 4:   columns  0 1 2 3 4 5 6 7 8 9
tile 0                     x x x x
tile 1                             x x x x
tile 2 (moved inward)                  x x x x      the columns 6, 7 are computed twice: the same fold
```

So for `I ≥ tm` and `J ≥ tn` every load is inside its buffer for every extent: nothing is tested and nothing is
padded. The kernels:

* **`gemmTileC tm tn`** (what the host runs): the tile stores into the row-major product the entries that no
  tile before it has; a tile that is not moved inward stores all of them, without a test. So the launch is
  independent (`Kernel.Independent`: no two stores to one location, also of equal values), and gives the product,
  times `alpha`. The launch is `Gemm.tiledC` (`Lib/Gemm/Entry.lean`).
* `gemmEntryA` (`Lib/Gemm/Entry.lean`): one entry per work item, times `alpha`, for the matrices smaller than a tile
  (`Gemm.entries`).

`Gemm.tileStart`, `Gemm.tileCSig` and `Gemm.tileCStores` are the specification side. The theorems are in
`Lib/Gemm/TileCLemmas.lean`, in the namespace `Gemm.Lemmas`. The launches on NumLean's layouts with compiled code
are in `Kernel/Host/GemmFast.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The tile `(gy, gx)` of `alpha` times the product, stored into the row-major product**: the `tm tn` sums of
the tile (from the row `min (gy tm) (I - tm)` and the column `min (gx tn) (J - tn)`), and the stores of the
entries of the tile that no tile before it on an axis has: the entry `(m, n)` of the tile is stored, at
`(row0 + m) * J + (col0 + n)`, when `row0 + m ≥ gy tm` and `col0 + n ≥ gx tn`. A tile that is not moved inward
stores all its entries (the first branch: stores without a test, which a C compiler writes as vectors). The grid of
groups has the columns of tiles as its first axis (`groups [gx, gy]`: the launch is over `[⌈J / tn⌉, ⌈I / tm⌉]`),
so that the tiles that follow one another read the same columns of `B`.

```
J = 10, tn = 4:   columns  0 1 2 3 4 5 6 7 8 9
tile 0 stores              x x x x
tile 1 stores                      x x x x
tile 2 (moved inward)                  . . x x      computes 6 to 9, stores 8 and 9
```

So no two work items store to one location (`Gemm.Lemmas.tileC_independent`), every entry is stored
(`Gemm.Lemmas.tileC_store_mem`), and for `I ≥ tm`, `J ≥ tn` every load and store is in bounds.

Two choices in the text are for the analysis of the bounds (`Kernel.boundsWhen`), which keeps three bounds of a
value, in the order of the program: the starts are written `min(I - tm, gy * tm)`, the bound by the extent first
(the bound of the position of a store that holds for every extent is the one by the two extents); and the test
of a tile that is not moved inward is written on the extents (`gy * tm ≤ I - tm`), not on the starts
(`row0 == gy * tm`, which the analysis would read as a bound of `row0`). -/
def gemmTileC (tm tn : Nat) : Kernel :=
  kernel% (I J K : int) (alpha : real) [A, B] -> [C] items [_ty < 1, _tx < 1] groups [gx, gy] =>
    let row0 := min(I - ↑(tm), gy * ↑(tm))
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for k in [0:K] do
      acc := mat% m in [0:tm], n in [0:tn] => fma(A[(row0 + m) * K + k], B[k * J + (col0 + n)], acc[m, n])
    if gy * ↑(tm) <= I - ↑(tm) && gx * ↑(tn) <= J - ↑(tn) then
      for% m in [0:tm] do
        for% n in [0:tn] do
          C[(row0 + m) * J + (col0 + n)] := alpha * acc[m, n]
    else
      for% m in [0:tm] do
        for% n in [0:tn] do
          if row0 + m >= gy * ↑(tm) && col0 + n >= gx * ↑(tn) then
            C[(row0 + m) * J + (col0 + n)] := alpha * acc[m, n]

derive_steps gemmTileC

/-- The first row (or column) of the tile number `a` of tiles of `t` along an axis of extent `ext`: `a t`, or
`ext - t` for the last tile, which overlaps the one before it. The specification side of `gemmTileC`. -/
def Gemm.tileStart (ext t a : Nat) : Int :=
  if (ext : Int) - (t : Int) < (a : Int) * (t : Int) then (ext : Int) - (t : Int) else (a : Int) * (t : Int)

/-- The signature of `gemmTileC`: `I`, `J`, `K`, `alpha`; `A` and `B`; `C`. -/
abbrev Gemm.tileCSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.real], bufs := [Ty.real, Ty.real], outs := [Ty.real] }

/-- **The stores of the tile `(gy, gx)` of `gemmTileC`**, as pairs of a position of the row-major product and a
value: for every entry `(m, n)` of the tile that no tile before it has, `alpha` times the fused fold of the `K`
terms `A[row0 + m, k] * B[k, col0 + n]`, at `(row0 + m) * J + (col0 + n)`. The specification side of `gemmTileC`
(`Gemm.Lemmas.evalGroup_tileC`). -/
def Gemm.tileCStores {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (tm tn I J K : Nat) (alpha : R) (A B : BufView R .real) (gy gx : Nat) : List (Int × R) :=
  (List.finRange tm).flatMap fun m => (List.finRange tn).flatMap fun n =>
    if (gy : Int) * (tm : Int) ≤ Gemm.tileStart I tm gy + (m.val : Int)
        ∧ (gx : Int) * (tn : Int) ≤ Gemm.tileStart J tn gx + (n.val : Int) then
      [((Gemm.tileStart I tm gy + (m.val : Int)) * (J : Int) + (Gemm.tileStart J tn gx + (n.val : Int)),
        alpha * Update.fmaSum
          (fun k => A.read ((Gemm.tileStart I tm gy + (m.val : Int)) * (K : Int) + (k : Int)))
          (fun k => B.read ((k : Int) * (J : Int) + (Gemm.tileStart J tn gx + (n.val : Int)))) K)]
    else []

end NumLean.KernelLang
