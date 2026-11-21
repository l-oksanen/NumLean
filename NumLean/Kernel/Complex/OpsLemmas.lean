module

public import NumLean.Kernel.Complex.Internal.Ops

/-!
# Complex operations through NumLean's layouts of any rank: what they compute

The theorems about the operations of `Complex/Ops.lean`, in the namespace `Ops.Lemmas`. They are proved in
`Complex/Internal/Ops.lean`; the ones to use:

* `getElem_cupdFlat_dest`, `getElem_cupdFlat_other`: the scalars of the flat storage after `cupdFlat`;
* `getElem_cupdK_dest`, `getElem_cupdK_other`, `getElem_cupdK`, `getElem_cupdK_noX`: **every entry of `cupdK`, in
  every model**, in terms of the update on pairs (`Cx.Op.eval`, the arithmetic of the kernel functions on
  `real[2]`): inside the range of the destination layout
  `Cx.ofPair (op.eval (toPair a) (toPair ys[idx]) P[xmap t])`, outside it `ys[idx]`;
* `getElem_caxpyR`, `getElem_cmulR`, `getElem_cscalR`: every entry in the form of NumLean's
  `getElem_tensorAxpy`, `getElem_tensorMul`, `getElem_tensorScal`, for every complex scalar that computes on
  pairs (`ComplexPairArith`);
* `caxpyR_eq_tensorAxpy`, `cmulR_eq_tensorMul`, `cscalR_eq_tensorScal`: **the operations are NumLean's
  `TensorRingOps` methods**, for every complex scalar that computes on pairs and every lawful instance: over `ℂ`
  (the exact model), and on `Complex64` and `Complex32` (bit for bit: nothing is fused).
-/
