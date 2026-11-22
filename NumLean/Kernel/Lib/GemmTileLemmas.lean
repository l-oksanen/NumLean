module

public import NumLean.Kernel.Lib.Internal.GemmTile
public import NumLean.Kernel.Lib.Internal.GemmTileC
public import NumLean.Kernel.Lib.Internal.GemmTileRun

/-!
# The matrix product by tiles: what it computes

The theorems about the kernels and the launches of `Lib/GemmTile.lean` and `Lib/GemmTileRun.lean`. They are proved
in `Lib/Internal/GemmTile.lean`, `Lib/Internal/GemmTileC.lean` and `Lib/Internal/GemmTileRun.lean`; the ones to
use:

**The tiles stored into the product** (`gemmTileC`, `Gemm.tiledC`; namespace `Gemm.Lemmas`):

* **`getElem_tiledC`**: in every model, for `0 < tm ≤ I` and `0 < tn ≤ J`, the entry of
  `Gemm.tiledC tm tn I J K alpha A B` at `i * J + j` is `alpha * Update.fmaSum (A[i K + k]) (B[k J + j]) K`: the
  fold of `gemmBatch` (`Ops.Lemmas.getElem_gemmNewR`) and of `Gemm.entry` (`Ops.Lemmas.entry_eq_fmaSum`);
* **`tileC_independent`**: the launch of `gemmTileC` is independent, for every size of tile, extents, inputs,
  grid of groups and output size: the proposition that `Kernel.run` demands. Overlapping tiles do not store the
  entries they share twice: a tile stores an entry only if no tile before it on an axis has it;
* `evalGroup_tileC`, `outStores_tileC`: what a group and a launch store (`Gemm.tileCStores`), in every model;
* `tileC_store_mem`: every entry of the product is stored by the launch over `⌈J / tn⌉ x ⌈I / tm⌉` groups.

**The entries** (`gemmEntryA`, `Gemm.entries`) and the helpers (namespace `Gemm.Lemmas`):

* `gemmEntryA.Lemmas.evalAt_eq`: the work item `(i, j)` computes `alpha` times the fused fold over `k`;
* **`Gemm.Lemmas.getElem_entries`**: in every model, for every extent, the entry `(i, j)` of
  `Gemm.entries I J K alpha A B` is `alpha * Update.fmaSum (A[i K + k]) (B[k J + j]) K`;
* `Gemm.Lemmas.tileStart_eq`, `Gemm.Lemmas.tile_of`: for a tile that fits its axis the start is
  `min (a t) (ext - t)`, and the tile `i / t` of an index `i` starts at or before `i`, less than `t` before it;
* `Gemm.Lemmas.axisIndex_pair`: the indices of the work item `i J + j` of a launch over `I x J`;
* `Gemm.Lemmas.forLoop_mat`: a loop that adds one fused term to every entry of a matrix of sums.

**Independence of the per-element launch.** `Gemm.entries` is a launch of a per-element kernel (`ElemKernel.run`):
a work item stores its element at its own position, and `ElemKernel.Lemmas.independent_toKernel` is the proof,
which the launch takes by itself.
-/
