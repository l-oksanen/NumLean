module

public import NumLean.Kernel.Lib.Internal.GemmTiled
public import NumLean.Kernel.Lib.Internal.GemmTiles

/-!
# The matrix product as a work-group program: what it computes

The theorems about `gemmTiled` (`Lib/Gemm.lean`), in the namespace `Gemm.Lemmas`. They are proved step by step in
`Lib/Internal/GemmTiled.lean`, and the arithmetic of the tiles of the register-blocked products in
`Lib/Internal/GemmTiles.lean`; the ones to use are

* `evalGroup_eq`: **what a group stores**, in every model: for every work item and every entry it owns inside the
  product, the fold `Gemm.entry A B J K i j K` (every term added by one fused multiply-add) at the row-major
  position of the entry;
* `independent`: the launch is independent, for every size, extents and grid of groups: the proposition that
  `Kernel.run` demands;
* `store_mem`: every entry of the product inside the grid of groups is stored by the launch;
* `dest_inj`, `dest_surj`: the destinations of the work items of a launch (the destination determines the group
  and the work item; every position inside the grid is a destination);
* `stepsSafe`: every step of a group is safe (its stores to the shared tiles go to different slots), which
  independence stands on;
* `entry_succ`, `entry_real`: one more term of the fold `Gemm.entry` is one fused multiply-add, and over `ℝ` the
  fold is the sum of the products;
* `gy_eq`, `gy_lt`: the row of a group is `g / gxn`, a row of the grid;
* `regRow_lt`, `regCol_lt`, `regRow_inj`, `regRow_surj`, `slot_lt`, `tile_lt`, `tiles_cover`: the arithmetic of
  the tiles of the register-blocked products (`Lib/GemmRegB.lean`).
-/
