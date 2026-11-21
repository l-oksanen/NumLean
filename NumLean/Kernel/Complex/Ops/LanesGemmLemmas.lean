module

public import NumLean.Kernel.Complex.Internal.LanesGemmOps

/-!
# The batched complex matrix product by tiles through NumLean's layouts: what it computes

The theorems about the operations of `Complex/Ops/LanesGemm.lean`. They are proved in
`Complex/Internal/LanesGemmOps.lean`; the ones to use, **each in every model** (no hypothesis on the scalars:
floats included) **and for every backend**:

* `Cx.Tile.Lemmas.tiled_eq`: the launch `Cx.tiled` of `cgemmTiled16` is the launch of the per-element kernel
  `cgemmK` (`ElemKernel.runArr`), for `N ≤ nb I J`: the same tensor of pairs;
* `Ops.Lemmas.cgemmNewLP_eq_cgemmNewP`: the fresh product as a buffer of `real[2]`;
* `Ops.Lemmas.cgemmNewL_eq_cgemmNewR`: **`cgemmNewL conjA conjB alpha A amap B bmap
  = cgemmNewR conjA conjB alpha A amap B bmap`**;
* `Ops.Lemmas.cgemmL_eq_cgemmR`: **`cgemmL conjA conjB alpha beta A amap B bmap C cmap hc
  = cgemmR conjA conjB alpha beta A amap B bmap C cmap hc`**.

So every theorem about `cgemmNewR` and `cgemmR` (`Complex/Ops/ProductsLemmas.lean`: the entries `cgemmEntry`, the
`Vector` specifications, the equalities with `TensorRingOps` over `ℂ`) holds for `cgemmNewL` and `cgemmL` by
rewriting.
-/
