module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Instance
public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.Entries
public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Complex.Internal.LanesBound
public import NumLean.Kernel.Complex.Internal.LanesGemm
public import NumLean.Kernel.Complex.Internal.LanesGemmOps
public import NumLean.Kernel.Complex.Internal.LanesInstance
public import NumLean.Kernel.Complex.Internal.LanesOps
public import NumLean.Kernel.Complex.Internal.LanesRounding
public import NumLean.Kernel.Complex.Internal.Lib
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Internal.PairStorage
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec
public import NumLean.Kernel.Complex.Internal.Strip
public import NumLean.Kernel.Complex.Internal.VUpdate
public import NumLean.Kernel.Complex.Lanes
public import NumLean.Kernel.Complex.LanesBound
public import NumLean.Kernel.Complex.LanesBoundLemmas
public import NumLean.Kernel.Complex.LanesLemmas
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Lib.DenseLemmas
public import NumLean.Kernel.Complex.Lib.Lanes
public import NumLean.Kernel.Complex.Lib.LanesGemm
public import NumLean.Kernel.Complex.Lib.LanesGemmLemmas
public import NumLean.Kernel.Complex.Lib.LanesLemmas
public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.Lib.StripLemmas
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.LanesGemm
public import NumLean.Kernel.Complex.Ops.LanesGemmLemmas
public import NumLean.Kernel.Complex.Ops.LanesLemmas
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Complex.Ops.ProductsLemmas
public import NumLean.Kernel.Complex.OpsLemmas
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Complex.VUpdate
public import NumLean.Kernel.Complex.VUpdateLemmas

/-!
# Complex: complex scalars as `real[2]` in kernels

The kernel language has no complex type: a complex number is the small array `real[2]` of its parts. The
arithmetic on pairs in every model (`Pair`: `Cx.mul`, `Cx.muladd`, `ComplexPairArith`), as expressions of the IR
(`Expr`) and as kernel functions (`Fn`: `cmul`, `cmuladd`, …); complex tensors read as tensors of `real[2]` on
the same storage (`Repr`: `PairStorage`, `Cx.toPairs`, `Cx.ofPairs`); kernels that update one small array per
work item (`VUpdate`); the complex kernels (`Lib`: `cupdN`; `Lib/Dense`: `cgatherN`, `couterK`, `cgemvK`,
`cgemmK`) and the complex operations through NumLean's layouts (`Ops`: `caxpyR`, `cmulR`, `cscalR`;
`Ops/Products`: the products and reductions); and `Cx.tensorRingOps` with `Cx.lawfulTensorRingOps` (`Instance`):
`TensorRingOps` for a complex scalar that computes on pairs, with every law of `LawfulTensorRingOps`, unfused.
-/
