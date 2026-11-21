module

public import NumLean.Kernel.Lib.Internal.ReduceChunk

/-!
# Reductions for the host: what they compute

The theorems about `sumChunkN`, `dotChunkN`, `gemvChunkN` (`Lib/ReduceChunk.lean`), in the namespace
`Reduce.Lemmas`. They are declared and proved in `Lib/Internal/ReduceChunk.lean`; the ones to use are

* `sumChunkN_group`, `dotChunkN_group`, `gemvChunkN_group`: **what a group stores**, in every model: at its own
  position, the halving tree `Reduce.tree` over the values of its `2 ^ lg` lanes, the lane `v` being
  `Reduce.laneSumF`, `Reduce.laneDotF` (the entries at the row-major positions `v, v + 2 ^ lg, …` of the layouts,
  added in this order from `0`) or `Reduce.rowLane` (the columns `v, v + 2 ^ lg, …` of the row of the group);
  together with the fact that in every step its stores to the shared array go to different locations
  (`Prog.RaceFree`);
* `outStores_sumChunkN`, `outStores_dotChunkN`, `outStores_gemvChunkN`: the stores of a launch: for every group
  `g` of the grid, its value at `(g : Int)`;
* `sumChunkN_independent`, `dotChunkN_independent`, `gemvChunkN_independent`: the launch is independent, the
  proposition that `Kernel.run` demands;
* `outStores_gemvChunkN_eq`: a launch of `gemvChunkN lg r` stores what a launch of `gemvLanesN lg r` stores;
* `chunkBody_group`: the same for any program `Reduce.chunkBody` (a loop of the group whose step updates the sum
  of every work item, a step for the block that is not whole, the tree, the store), from which the three are
  proved; with `chunk_loop`, `chunk_tail`, `tree_out` (its parts) and `laneCount_chunk` (the number of entries of
  a lane is the number of whole blocks, and one more when its entry in the last block exists);
* `fastIf_eval`, `fastIf_writes`, `unitPos_eval`, `unitStride_eval`: a statement with a second form for contiguous
  layouts (`Reduce.fastIf`) means its general form.
-/
