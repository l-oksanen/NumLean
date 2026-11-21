module

public import NumLean.Kernel.Lib.Internal.GemmTile

/-!
# The matrix product by tiles: what it computes

The theorems about the kernels and the launches of `Lib/GemmTile.lean`. They are proved in
`Lib/Internal/GemmTile.lean`; the ones to use:

* `gemmTile.Lemmas.evalAt_get`: **what a work item of `gemmTile` computes**, in every model: the entry `(m, n)` of
  its tile is the fused fold over `k` (`Update.fmaSum`) of the products of the entries of the row `start + m` of
  `A` and the column `start + n` of `B`, with `start = gemmTile.start` of its tile on each axis;
* `untile.Lemmas.evalAt_eq`, `untileA.Lemmas.evalAt_eq`: the scalar of the tiles that the work item `(i, j)` of
  `untile` reads (`untileA`: times `alpha`);
* `gemmEntry.Lemmas.evalAt_eq`, `gemmEntryA.Lemmas.evalAt_eq`: the work item `(i, j)` computes the fused fold over
  `k` (times `alpha`);
* `Gemm.Lemmas.getElem_tiles`: the scalars of `Gemm.tiles` (the launch of `gemmTile`), for every extent;
* **`Gemm.Lemmas.getElem_tiled`**: in every model, for `0 < tm ≤ I` and `0 < tn ≤ J`, the entry `(i, j)` of
  `Gemm.tiled tm tn I J K alpha A B` is `alpha * Update.fmaSum (A[i K + k]) (B[k J + j]) K`: the fold of
  `gemmBatch` (`Ops.Lemmas.getElem_gemmNewR`) and of `Gemm.entry` (`Ops.Lemmas.entry_eq_fmaSum`), overlapping
  tiles included;
* **`Gemm.Lemmas.getElem_entries`**: the same for `Gemm.entries`, for every extent;
* `gemmTile.Lemmas.start_eq`, `gemmTile.Lemmas.tile_of`: for a tile that fits its axis the start is
  `min (a t) (ext - t)`, and the tile `i / t` of an index `i` starts at or before `i`, less than `t` before it;
* `gemmTile.Lemmas.axisIndex_pair`: the indices of the work item `i J + j` of a launch over `I x J`;
* `gemmTile.Lemmas.forLoop_mat`: a loop that adds one fused term to every entry of a matrix of sums.

**Independence.** The launches are launches of per-element kernels (`ElemKernel.runFlat`, `ElemKernel.run`): a
work item stores its element at its own position, and `ElemKernel.Lemmas.independent_toKernel` is the proof,
which the launch takes by itself. The overlapping tiles are different elements of the output of `gemmTile`; no
location is stored twice.
-/
