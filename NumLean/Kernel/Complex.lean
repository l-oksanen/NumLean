module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.FusedBound
public import NumLean.Kernel.Complex.Internal.GemmFused
public import NumLean.Kernel.Complex.Internal.GemmFusedOps
public import NumLean.Kernel.Complex.Internal.GemmRegB
public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Complex.Internal.LanesBound
public import NumLean.Kernel.Complex.Internal.LanesGemm
public import NumLean.Kernel.Complex.Internal.LanesGemmOps
public import NumLean.Kernel.Complex.Internal.LanesOps
public import NumLean.Kernel.Complex.Internal.LanesRounding
public import NumLean.Kernel.Complex.Internal.Lib
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Internal.PairStorage
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec
public import NumLean.Kernel.Complex.Internal.Strip
public import NumLean.Kernel.Complex.Internal.TensorRingOps
public import NumLean.Kernel.Complex.Internal.TensorRingOpsLanes
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Lib.DenseLemmas
public import NumLean.Kernel.Complex.Lib.GemmFused
public import NumLean.Kernel.Complex.Lib.GemmFusedLemmas
public import NumLean.Kernel.Complex.Lib.GemmRegB
public import NumLean.Kernel.Complex.Lib.GemmRegBLemmas
public import NumLean.Kernel.Complex.Lib.Lanes
public import NumLean.Kernel.Complex.Lib.LanesGemm
public import NumLean.Kernel.Complex.Lib.LanesGemmLemmas
public import NumLean.Kernel.Complex.Lib.LanesLemmas
public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.Lib.StripLemmas
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.GemmFused
public import NumLean.Kernel.Complex.Ops.GemmFusedLemmas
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
public import NumLean.Kernel.Complex.TensorRingOps
public import NumLean.Kernel.Complex.TensorRingOpsLemmas

/-!
# Complex: complex scalars as `real[2]` in kernels

The kernel language has no complex type: a complex number is the small array `real[2]` of its parts. The
arithmetic on pairs in every model (`Pair`: `Cx.mul`, `Cx.muladd`, `ComplexPairArith`), as expressions of the IR
(`Expr`) and as kernel functions (`Fn`: `cmul`, `cmuladd`, …); complex tensors read as tensors of `real[2]` on
the same storage (`Repr`: `PairStorage`, `Cx.toPairs`, `Cx.ofPairs`); the complex kernels (`Lib`: `cupdN`, a
store kernel of one `real[2]` per work item; `Lib/Dense`: `cgatherN`, `couterK`, `cgemvK`, `cgemmK`; `Lib/Lanes`:
the lane reductions and matrix-vector products; `Lib/LanesGemm`: the tiled matrix product with staged operands;
`Lib/GemmRegB`: the register-blocked matrix product, `4 x 4` entries per work item; `Lib/GemmFused`: the same with
four fused sums per entry;
`Lib/Strip`: the strip kernels of the host) and the complex operations through NumLean's layouts (`Ops`: `caxpyR`,
`cmulR`, `cscalR`; `Ops/Products`: the products and reductions in exact order; `Ops/Lanes`, `Ops/LanesGemm`: by
lanes and by tiles; `Ops/GemmFused`: the matrix products with fused sums, with their rounding bounds).

`TensorRingOps`: two structures `TensorRingOps` for a complex scalar that computes on pairs:
`Cx.tensorRingOps` (exact order, unfused, every law of `LawfulTensorRingOps`: `Cx.Lemmas.lawfulTensorRingOps`) and
`Cx.tensorRingOpsLanes` (the reductions and the matrix-vector products by lanes, the matrix products by tiles or
register-blocked:
the rounding law `LawfulRoundingComplexTensorRingOps`, and over `ℂ` every lawful structure);
`TensorRingOpsLemmas` has their laws, `Internal/` the proofs (`Internal/LanesBound`: the error of a complex lane
reduction).
-/
