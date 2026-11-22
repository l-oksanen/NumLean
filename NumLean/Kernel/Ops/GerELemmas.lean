module

public import NumLean.Kernel.Ops.Internal.GerE

/-!
# The rank-one update of a matrix, one work item per entry: the theorems

The theorems about `gerDE` and `gerEL` (`Ops/GerE.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/GerE.lean`:

* **`gerDE_eq`**: `gerDE alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha`, in every model and
  through any `KernelOps`. Every theorem about `gerR` holds for `gerDE` through it: `gerR_eq_tensorGer` (over `ℝ`
  it is NumLean's `tensorGer`), `Ops.Internal.atLayout_gerR` (the entries the rounding laws read);
  `gerDE_eq_gerD`: it is also `gerD`;
* `gerEL_eq`, `gerEL_eq_gerRowsL`: for a matrix, the launch over the entries is `gerR`, and `gerRowsL`;
* `getElem_gerEL`: every entry of the launch, in the form of `getElem_gerR`; `getElem_gerEL_dest`,
  `getElem_gerEL_other`: the two cases;
* `gerE_dest_inj` (in `Ops/GerE.lean`): an injective layout of a matrix sends different work items to different
  entries.
-/
