module

public import NumLean.Kernel.Ops.Internal.Axpy

/-!
# `y := a x + y` through NumLean's layouts of any rank: what it computes

The theorems about `axpyR` (`Ops/Axpy.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Axpy.lean`; the ones to use:

* `getElem_axpyR`: **every entry of the result, in every model, in the form of NumLean's `getElem_tensorAxpy`**
  with the fused product: inside the range of the destination layout `fma a xs[xmap t] ys[idx]` for the index `t`
  that goes to `idx`, outside it `ys[idx]`;
* `getElem_axpyR_dest`, `getElem_axpyR_other`: the same by work item (the entry at the position of the work item
  `i`, and an entry no work item stores at);
* `axpyR_eq_tensorAxpy`: **`axpyR` is NumLean's `tensorAxpy`** whenever the fused product is `y + a * x`;
* `axpyR_eq_tensorAxpy_real`: over `ℝ`;
* `axpy_posX`, `axpy_posY`, `axpy_posY_inj` (in `Ops/Axpy.lean`): the positions the kernel computes for the work
  item `i` are the entries the layouts send the index `fromFin i` to, and an injective layout sends different work
  items to different positions.
-/
