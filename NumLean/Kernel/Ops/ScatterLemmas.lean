module

public import NumLean.Kernel.Ops.Internal.Scatter

/-!
# Scattering a row-major tensor into a destination given by a NumLean layout: what it computes

The theorems about `scatterOpt` (`Ops/Scatter.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Scatter.lean`; the ones to use:

* `getElem_scatterOpt`: **every entry of the result, in every model**: inside the range of the layout the new value
  `newVal beta P[t] C[idx]` for the index `t` that goes to `idx` (`P` is read at the row-major position of `t`),
  outside it `C[idx]`;
* `getElem_scatterOpt_dest`, `getElem_scatterOpt_other`: the same by work item (the entry at the position of the
  work item `i`, and an entry no work item stores at).
-/
