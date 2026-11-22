# Open gaps of the library

Things that NumLean cannot do yet and that code works around. Each entry says where the workaround is.

## A bound on the size of an `Array` or `Buffer` in the logic

An operation on an array of `n` entries that reads positions as `USize` needs `n < USize.size` for `i.toUSize` to
be exact. Lean's runtime guarantees it (an array cannot have `USize.size` elements), but the logic has no lemma
`a.size < USize.size` for `Array`, and none can be proved for `Buffer` (the logic does not bound
`ByteArray.size`). So every operation of `IndexArray` compares `n` with `USize.size` once per call and keeps a cold
branch with the meaning of the operation for the case that cannot happen (`Internal.withStorage`,
`NumLean/Storage/Internal/IndexArray/WithStorage.lean`, "The size rule"), and the lemmas that read a size as a
`USize` take the bound as a hypothesis (`IndexInteger.toNat_usize`). A lemma
`Buffer.size_lt_usize_size (xs : Buffer K) : xs.size < USize.size` would remove the test and the cold branches; it
would be a new trusted fact, so it is not added. (The tensor reads make the same assumption at run time instead,
through `fitsWord`: `AGENTS.md`, "Trusted run-time code".)

## `SmallTensor.matVecMul` at a concrete scalar and a variable shape

Specialised to `Float64` at a shape that is a variable, the unrolled sums of `SmallTensor.matVecMul` and
`SmallTensor.transpose` (`unrolledSum`, a match on the length; `NumLean/SmallTensor/LinAlg.lean`,
`NumLean/SmallTensor/Internal/Generate.lean`) are inlined into every caller, and the code generator ran out of
heartbeats (`LCNF simp`) in the block products of the sparse merge. The block products work around it: their
kernels are `@[inline]`, so that the literal shape of the caller reaches the loop (where the small tensors fold to
straight-line code), and their formulas, the cold branches of the dispatch, are `@[nospecialize]`
(`segmentGatherBlockMatVecFormula` in `NumLean/SmallTensor/Internal/Ragged/BlockDispatch.lean`, the scatter form in
`BlockScatterDispatch.lean`), compiled once for a generic scalar. The tests call the products at literal shapes
(`Tests/Sparse/BlockProductRun.lean`, `BlockProductKernelsRun.lean`). A loop form of `matVecMul` for symbolic
lengths would lift the condition.
