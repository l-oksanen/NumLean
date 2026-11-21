module

public import NumLean.Kernel.Ops.Internal.GerRows

/-!
# The rank-one update of a matrix by rows or by columns: the theorems

The theorems about `gerD`, `gerMat`, `gerRowsL` and `gerColsL` (`Ops/GerRows.lean`), in the namespace
`Ops.Lemmas`, proved in `Ops/Internal/GerRows.lean`:

* **`gerD_eq`**: `gerD alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha`, in every model and
  through any `KernelOps`. Every theorem about `gerR` holds for `gerD` through it: `gerR_eq_tensorGer` (over `ℝ`
  it is NumLean's `tensorGer`), `Ops.Internal.atLayout_gerR` (the entries the rounding laws read);
* `gerMat_eq`, `gerRowsL_eq`, `gerColsL_eq`: for a matrix, the one launch (by rows, by columns) is `gerR`;
* `getElem_gerRowsL`, `getElem_gerColsL`: every entry of a launch, in the form of `getElem_gerR`;
  `getElem_gerRowsL_dest`, `getElem_gerRowsL_other`, `getElem_gerColsL_dest`, `getElem_gerColsL_other`: the two
  cases;
* `pos_leaf`, `pos_mat` (the second in `Ops/GerRows.lean`): the entry of an index in a layout of one axis and of
  a matrix, as the offset plus the strides.
-/
