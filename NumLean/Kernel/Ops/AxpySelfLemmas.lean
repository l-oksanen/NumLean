module

public import NumLean.Kernel.Ops.Internal.AxpySelf

/-!
# `tensorAxpySelf` as one launch in place: the theorems

The theorems about `axpySelfD` (`Ops/AxpySelf.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/AxpySelf.lean`:

* **`axpySelfD_eq`**: `axpySelfD a data srcMap dstMap hd h = axpySelfR a data srcMap dstMap hd`, in every model
  and through any `KernelOps`. Every theorem about `axpySelfR` holds for `axpySelfD` through it:
  `axpySelfR_eq_tensorAxpySelf` (over `ℝ` it is NumLean's `tensorAxpySelf`), `Ops.Internal.atLayout_axpySelfR`
  (the entries the rounding laws read);
* `getElem_axpySelfD`: every entry of the result, in the form of NumLean's `getElem_tensorAxpySelf` with the
  fused product; `getElem_axpySelfD_dest`, `getElem_axpySelfD_other`: the two cases;
* `getElem_axpySelfR`: every entry of `axpySelfR`, in the same form.
-/
