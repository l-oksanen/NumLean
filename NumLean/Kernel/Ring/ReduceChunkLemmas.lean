module

public import NumLean.Kernel.Ring.Internal.ReduceChunk

/-!
# The reductions in the order of the host: the rounding laws

The bounds of `LawfulRoundingTensorRingOps` (`NumLean/Rounding/Interface.lean`) for the operations by chunks of
`Ops/Reduce.lean` and `Ops/Gemv.lean`, each with the statement of the field of the class, about the operation. They are proved in
`Ring/Internal/ReduceChunk.lean`, in the namespace `Ops.Internal`, for a real scalar with `LawfulRoundingROps`
where adding a zero is exact (`AddZeroExact`, `Ring/ReduceBound.lean`: IEEE floats and the exact models,
`Lemmas.addZeroExact_of_ieeeBinary`, `Lemmas.addZeroExact_of_unitRoundoff_eq_zero` of
`Ring/TensorRingOpsLemmas.lean`).

| field | theorem | the entry the kernel stores |
|---|---|---|
| `tensorSum_error_le` | `sumByChunks_error_le` | `16` lanes `acc + x`, the tree, one launch |
| `tensorDot_error_le` | `dotByChunks_error_le` | `16` lanes `fma x y acc`, the tree, one launch |
| `tensorGemv_error_le` | `gemvByChunksRef_error_le` (with `Ops.Internal.gemvByChunks_eq`) | `α * row` or `fma β y (α * row)`, `row` the tree of `16` fused lanes |
| `tensorGemvNew_error_le` | `gemvNewByChunksRef_error_le` (with `Ops.Internal.gemvNewByChunks_eq`) | `α * row` |

Behind them: `gemvRowsByChunks_dotBound` (a row of `gemvRowsByChunks` has the invariant `Reduce.DotBound` of its
products), the
invariants of a lane (`laneSumF_bound`, `laneDotF_bound`, `rowLane_bound` of `Ring/Internal/RoundingReduce.lean`:
the lanes are those of `sumRef`, `dotRef`, `gemvRowsRef` with the stride `16`), and
`Reduce.Internal.lanes_tree_bound` (the tree over the lanes of all the entries, for every number of lanes).

`AddZeroExact` is needed as for `sumRef`: with fewer than `16` entries a lane is empty and the tree adds zeros, so a
value goes through more additions than the `N - 1` that the bound of the class counts.
-/
