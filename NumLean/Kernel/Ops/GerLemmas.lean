module

public import NumLean.Kernel.Ops.Internal.Ger

/-!
# The rank-one update through NumLean's layouts of any rank: what it computes

The theorems about `gerR` (`Ops/Ger.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Ger.lean`; the ones to use:

* `getElem_gerR`: **every entry of the result, in every model, in the form of NumLean's `getElem_tensorGer`** with
  the fused product: inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for
  the index `(i, j)` that goes to `idx`, outside it `A[idx]`;
* `getElem_gerR_dest`, `getElem_gerR_other`: the same by index (the entry at the position of the index `(i, j)`,
  and an entry no index goes to);
* `gerR_eq_tensorGer`: **over `ℝ`, `gerR` is NumLean's `tensorGer`**, for layouts of any rank;
* `ger_posA`, `ger_posA_inj` (in `Ops/Ger.lean`): the position the kernel computes for the work item `i` is the
  entry the layout of `A` sends the index `fromFin i` to, and an injective layout sends different work items to
  different positions.
-/
