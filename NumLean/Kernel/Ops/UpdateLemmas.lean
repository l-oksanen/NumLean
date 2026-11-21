module

public import NumLean.Kernel.Ops.Internal.Update

/-!
# `tensorScal`, `tensorMul` and `tensorAxpySelf` through NumLean's layouts of any rank: what they compute

The theorems about `scatterOp`, `scalR`, `mulR` and `axpySelfR` (`Ops/Update.lean`), in the namespace `Ops.Lemmas`.
They are proved in `Ops/Internal/Update.lean`; the ones to use:

* `getElem_scatterOp`: **every entry of `scatterOp`, in every model**: inside the range of the layout the update
  `op.eval c C[idx] P[t]` for the index `t` that goes to `idx` (the operand is read at the row-major position of
  `t`), outside it `C[idx]`;
* `getElem_mulR`: **every entry of `mulR`, in every model, in the form of NumLean's `getElem_tensorMul`**;
* `getElem_scatterOp_dest`, `getElem_scatterOp_other`, `getElem_mulR_dest`, `getElem_mulR_other`: the same by work
  item;
* `scalR_eq_tensorScal`, `mulR_eq_tensorMul`, `axpySelfR_eq_tensorAxpySelf`: **over `ℝ`, `scalR`, `mulR` and
  `axpySelfR` are NumLean's `tensorScal`, `tensorMul` and `tensorAxpySelf`**.
-/
