/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.FusedBound
public import NumLean.Kernel.Complex.Internal.GemmFused
public import NumLean.Kernel.Complex.Internal.GemmFusedOps
public import NumLean.Kernel.Complex.Internal.GemmRegB
public import NumLean.Kernel.Complex.Internal.GemmTiled
public import NumLean.Kernel.Complex.Internal.GemmTiledOps
public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Complex.Internal.LanesBound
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
public import NumLean.Kernel.Complex.Internal.UpdateImpl
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Lib.DenseLemmas
public import NumLean.Kernel.Complex.Lib.GemmFused
public import NumLean.Kernel.Complex.Lib.GemmFusedLemmas
public import NumLean.Kernel.Complex.Lib.GemmRegB
public import NumLean.Kernel.Complex.Lib.GemmRegBLemmas
public import NumLean.Kernel.Complex.Lib.GemmTiled
public import NumLean.Kernel.Complex.Lib.GemmTiledLemmas
public import NumLean.Kernel.Complex.Lib.Lanes
public import NumLean.Kernel.Complex.Lib.LanesLemmas
public import NumLean.Kernel.Complex.Lib.RealAction
public import NumLean.Kernel.Complex.Lib.RealActionLemmas
public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.Lib.StripLemmas
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Gather
public import NumLean.Kernel.Complex.Ops.GemmFused
public import NumLean.Kernel.Complex.Ops.GemmFusedLemmas
public import NumLean.Kernel.Complex.Ops.GemmTiled
public import NumLean.Kernel.Complex.Ops.GemmTiledLemmas
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.LanesLemmas
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Complex.Ops.ProductsLemmas
public import NumLean.Kernel.Complex.Ops.Strips
public import NumLean.Kernel.Complex.Ops.StripsLemmas
public import NumLean.Kernel.Complex.OpsLemmas
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.Complex.PairMap
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Complex.TensorRingOps
public import NumLean.Kernel.Complex.TensorRingOpsLemmas

/-!
# Complex: complex scalars as `real[2]` in kernels

The kernel language has no complex type: a complex number is the small array `real[2]` of its parts. The map of
the folder, from the arithmetic upward. From the kernels on, every layer has two parts: the kernels and operations
**in the order of NumLean's specification**, which the host compiles, and those for a device backend, which
reorder sums or share work in a work-group. The consumer of the second part is the OpenCL backend, outside this
repository; in NumLean only tests run it (`Tests/Kernel/Complex/`).

* The arithmetic on pairs, three times.
  * `Pair`: the semantics, functions on `SmallTensor R h(2)` in every model (`Cx.mul`, `Cx.muladd`, …), and
    `ComplexPairArith R K`, a complex scalar that computes by these formulas. The two rules of the folder are
    stated there: nothing is fused, and the conjugation flags are Lean booleans.
  * `Expr`: the same operations as trees of the IR (`Expr.cmul`, …), for kernels that Lean functions build.
  * `Fn`: the same as `kernel_fn`s (`cmul`, `cmuladd`, …), for kernels written in `kernel%`.
* `Repr`: a complex tensor read as a tensor of `real[2]` on the same storage (`PairStorage`, `Cx.toPairs`,
  `Cx.ofPairs`); on `Buffer` the same bytes.
* The kernels.
  * Exact order: `Lib` (`cupdN op r`, the update in place through two layouts), `Lib/Dense` (`cgatherN`,
    `couterK`, `cgemvK`, `cgemmK`, `cdotK`, `csumK`: an entry of a fresh result per work item), `Lib/Strip`
    (`cgemmStrip`, `cgemvStrip`: several entries per work item, the same bits), `Lib/RealAction` (`scalFlatS`, `axpyFlatS`: a
    real number times the `2 n` scalars of a complex tensor).
  * For a device: `cgerS` of `Lib` (the rank-one update, a work item per entry), `Lib/Lanes` (`csumLanesN`,
    `cdotLanesN`, `cgemvLanesN`: lanes and a halving tree), `Lib/GemmTiled` (`cgemmTiled`: a tile per work-group),
    `Lib/GemmRegB` (`cgemmRegB`: several entries per work item), `Lib/GemmFused` (`cgemmRegBF`: the same with four
    fused sums per entry, the one kernel that fuses).
* The operations, with the argument lists of the methods of `TensorRingOps`.
  * Exact order: `Ops` (`Ops.caxpy`, `Ops.cmul`, `Ops.cscal`), `Ops/Products` (`Ops.caxpySelf`, `Ops.cdot`,
    `Ops.csum`, `Ops.cger`, `Ops.cgemvNew`, `Ops.cgemv`, `Ops.cgemmNew`, `Ops.cgemm`, and the specifications
    `Ops.cdotSpec`, `Ops.csumSpec`, `Ops.cgemvEntry`, `Ops.cgemmEntry`), `Ops/Gather` (`Cx.gather`), `Ops/Strips` (the products
    by strips: the same tensors).
  * For a device: `Ops.cgerByEntry` of `Ops/Products`, `Ops/Lanes` (`Ops.csumByLanes`, `Ops.cdotByLanes`,
    `Ops.cgemvNewByLanes`, `Ops.cgemvByLanes`), `Ops/GemmTiled` (`Ops.cgemmNewByTiles`, `Ops.cgemmByTiles`),
    `Ops/GemmFused` (`Ops.cgemmNewFused`, `Ops.cgemmFused`).
* `TensorRingOps`: the structures. `Cx.tensorRingOps` is the exact order (every law of
  `LawfulTensorRingOps`: `Cx.Lemmas.lawfulTensorRingOps`); `Cx.tensorRingOpsStrips` is equal to it, with the products by
  strips: what the host runs; `Cx.tensorRingOpsLanes` is for a device (the rounding
  law `LawfulRoundingComplexTensorRingOps`, and over `ℂ` equal to every lawful structure).

Every file `X` has its theorems in `XLemmas`; the longer proofs are in `Internal/`.

Names. A kernel is at the root of `KernelLang` with the prefix `c` (`cupdN`, `cgemmK`). The arithmetic on pairs,
the specifications on pairs and the launches on buffers of pairs are in the namespace `Cx` (`Cx.mul`, `Cx.mulSum`,
`Cx.gather`, `Cx.tiled`). An operation on tensors of the complex scalar is in the namespace `Ops`, with the name of
the method of `TensorRingOps` it implements (`Ops.cgemv` for `tensorGemv`). The suffixes: `Pairs`, the result as
a tensor of pairs before it is read as complex scalars; `ByLanes`, a reduction by lanes and a tree; `ByTiles`, a
matrix product by work-groups; `Fused`, a matrix product with fused sums.

## Reading one operation from the top: `tensorAxpy` at `Complex64`

1. `Interface/Host/Float.lean`: the instance is `instTensorRingOpsBufferComplex64`, the generic loops under a name.
2. `Kernel/Host/CsimpSwaps.lean`: the `@[csimp]` equation `Lemmas.instTensorRingOpsBufferComplex64_eq_code` makes
   its compiled code `Host.Cx.tensorRingOpsAuto64`.
3. `Kernel/Host/Complex/Auto.lean`: `Host.Cx.tensorRingOpsAuto64` is `Host.tensorRingOpsDispatch`: the generic loops for
   a small call, `Host.Cx.tensorRingOps64` otherwise.
4. `Kernel/Host/Complex/Ring.lean`: `Host.Cx.tensorRingOps64` is `Cx.tensorRingOpsStrips` with the strips of `Float64`, whose
   `tensorAxpy` is `Ops.caxpy`.
5. `Ops`: `Ops.caxpy` is the update `Cx.Op.axpy` on `Cx.toPairs xs`, one launch in the flat storage of the
   destination (`Cx.flatPairs`, `Ops.cupdFlat`; its run-time body is `Ops.Internal.cupdImpl`).
6. `Lib`: the kernel is `cupdN .axpy r`. A work item stores `Cx.Op.expr` of the parameter, the old entry and the
   entry of the operand, which for `axpy` is `Expr.cmuladd`.

What the method means: `Ops.Lemmas.caxpy_eq_tensorAxpy` (`OpsLemmas`), it is the method of every lawful instance.

## Reading one operation from the top: `tensorDot` at `Complex64`

1. The steps 1 to 4 above; `tensorDot` is `Ops.cdot`.
2. `Ops/Products`: `Ops.cdot` takes each operand row-major (`Cx.gather` of `Ops/Gather`: the operand itself
   for a plain layout, else a launch of `cgatherN`) and launches `cdotK` for one work item.
3. `Lib/Dense`: the kernel `cdotK` is the left fold from `0` of `cmuladd(acc, cconj(x[e]), y[e])`.

What the method means is its specification on the complex scalar, `Ops.cdotSpec`: `Ops.Lemmas.cdot_eq_spec`
(`Ops/ProductsLemmas`).
-/
