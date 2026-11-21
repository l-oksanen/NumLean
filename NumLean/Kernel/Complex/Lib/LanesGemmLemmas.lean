module

public import NumLean.Kernel.Complex.Internal.LanesGemm

/-!
# The batched complex matrix product as a work-group program: what it computes

The theorems about `cgemmTiled conjA conjB ts` (`Complex/Lib/LanesGemm.lean`), in the namespace
`Cx.Tile.Lemmas`. They are proved in `Complex/Internal/LanesGemm.lean`; the ones to use, each in every model, for
the parameters `(I, J, K, alpha)`, the views `A`, `B` and a grid of `nb x gyn x gxn` groups:

* `evalGroup_tiled`: **what a group stores**: every work item whose entry `(row, col)` is inside the product
  stores, at `(b I + row) J + col`, `Cx.mul alpha (Cx.Tile.entry conjA conjB A B I J K b row col K)`: `alpha` times
  the left fold of the `K` unfused products `op(A[b, row, k]) * op(B[b, k, col])` in the order of `k`; the others
  store nothing;
* `outStores_tiled`: the stores of a launch to the flat output: the two parts of every such value at `2 p` and
  `2 p + 1`;
* `independent`: the launch is independent, for every tile size, extents, inputs, grid and output size: the
  proposition that `Kernel.runNew` demands;
* `stepsSafe`: every step of a group is safe (its stores to the shared tiles go to different slots);
* `store_mem`: every entry `(b, i, j)` of the product inside the grid of groups is stored by the launch;
* `dest_inj`, `dest_surj`: the destination of an entry determines the group and the work item; every entry inside
  the grid is the entry of a work item;
* `entry_succ`: one more term of the fold `Cx.Tile.entry` is one `Cx.muladd`;
* `gb_eq`, `gy_eq`, `gx_eq`: the batch element, the row and the column of the group `g` are `g / (gyn gxn)`,
  `g / gxn % gyn`, `g % gxn`.
-/
