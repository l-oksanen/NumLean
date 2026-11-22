module

public import NumLean.Kernel.Lib.Internal.GemmRegB

/-!
# The register-blocked product of a batch: what it computes

The theorems about `gemmRegB` (`Lib/GemmRegB.lean`), in the namespace `GemmB.Lemmas`. They are proved step by
step in `Lib/Internal/GemmRegB.lean`; the ones to use are

* `evalGroup_regB`: **what a group stores**, in every model: for every work item and every entry it owns inside
  the product of its batch element `gyb`, `alpha * Gemm.entry (batA …) (batB …) J K i j K` (every term added by
  one fused multiply-add, then one product by `alpha`) at `gyb (I J) + i J + j`;
* `regB_independent`: the launch is independent, for every size, extents, `alpha` and grid of groups: the
  proposition that `Kernel.run` demands;
* `regB_store_mem`: every entry of every batch element inside the grid of groups is stored by the launch (a grid
  of `NB * GY` rows of groups);
* `regB_covers`: so every position of an output of `NB` batch elements is stored, when the groups cover the
  product: the hypothesis of `Kernel.runNewCovered`;
* `regB_dest_inj`, `regB_dest_surj`: the destinations of the work items of a launch (the destination determines
  the group and the work item; every position of every batch element inside the grid is a destination);
* `read_drop`: a load from the matrix of a batch element is a load from the buffer at its offset.

With the aligned loads (`al = true`) every theorem from the loads up takes `al = true → K % v = 0 ∧ J % v = 0`:
the launch is made with `al = true` only then (`Ops.gemmNewD`).
-/
