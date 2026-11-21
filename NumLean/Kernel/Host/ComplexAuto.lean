module

public import NumLean.Interface.Host.Complex64.TensorAlgebra
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Kernel.Host.ComplexRing

/-!
# `TensorRingOps` of a complex scalar on the host, by size: the loops for small operands, the compiled kernels for large ones

A launch of a compiled kernel has a fixed cost (the test of the launch, the numbers of the layouts, the call),
and NumLean's loops have none; a compiled kernel is faster per entry for the methods where the C compiler has
something to vectorise. So the structure for a program chooses per call:

* `Host.Cx.Cutoffs`: one number per method of `TensorRingOps`. A call whose **size** is below the number of its
  method runs the loops, a call from that size on runs the compiled kernel. The size of a call is the number of
  entries of its shape: `shape.numel` for the methods over one shape, `rows.numel * cols.numel` for `tensorGemv`,
  `tensorGemvNew` and `tensorGer`, `bs.numel * is.numel * js.numel * ks.numel` for `tensorGemm` and
  `tensorGemmNew`. A matrix product also needs `gemmCols` columns for the compiled kernel;
* `Host.Cx.choose c small big : TensorRingOps Ks K`: every method is the method of `small` below the cutoff and
  the method of `big` from it on;
* `Host.Cx.cutoffs32`, `Host.Cx.cutoffs64`: the cutoffs measured on the host (`Tests/Kernel/Host/ComplexBench.lean`);
* `Host.Cx.tensorRingOpsAuto32 : TensorRingOps (Buffer Complex32) Complex32`: NumLean's generic loops below the
  cutoffs, `Host.Cx.tensorRingOps32` from them on;
* `Host.Cx.tensorRingOpsAuto64 : TensorRingOps (Buffer Complex64) Complex64`: the present instance of
  `Complex64` (the generic loops, and the native C for `dot`, `gemv`, `gemm`) below the cutoffs,
  `Host.Cx.tensorRingOps64` from them on.

**The choice changes no bit**: both branches compute the `Vector` specification of the method (the compiled
kernels are lawful, `Host.Cx.Lemmas.lawfulTensorRingOps`), so the two structures are NumLean's generic instance
(`Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic`, `tensorRingOpsAuto64_eq_generic`, in
`Host/ComplexAutoLemmas.lean`), whatever the cutoffs.

They are definitions, not instances. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx

open NumLean.Tensor

/-- **The sizes from which a call runs the compiled kernel**, one per method of `TensorRingOps` (see the module
documentation for the size of a call). -/
structure Cutoffs where
  /-- `tensorSum`. -/
  sum : Nat
  /-- `tensorDot`. -/
  dot : Nat
  /-- `tensorAxpy`. -/
  axpy : Nat
  /-- `tensorAxpySelf`. -/
  axpySelf : Nat
  /-- `tensorScal`. -/
  scal : Nat
  /-- `tensorMul`. -/
  mul : Nat
  /-- `tensorGemv`. -/
  gemv : Nat
  /-- `tensorGer`. -/
  ger : Nat
  /-- `tensorGemm`. -/
  gemm : Nat
  /-- `tensorGemvNew`. -/
  gemvNew : Nat
  /-- `tensorGemmNew`. -/
  gemmNew : Nat
  /-- The columns that a matrix product needs for the compiled kernel (`js.numel`), besides its size: the width
  of the narrowest strip (`Host/ComplexOps.lean`) when only the product by strips is faster than the loops, `0`
  when the compiled product is faster entry by entry too. -/
  gemmCols : Nat

variable {Ks K : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- **A `TensorRingOps` that chooses by the size of the call**: every method is the method of `small` when the
size of the call is below the cutoff of the method, and the method of `big` otherwise. Not an instance. -/
@[instance_reducible, inline] def choose (c : Cutoffs) (small big : TensorRingOps Ks K) : TensorRingOps Ks K where
  tensorSum {_ _ shape} xs xmap :=
    if shape.numel < c.sum then small.tensorSum xs xmap else big.tensorSum xs xmap
  tensorAxpy {_ _ _ shape} a xs xmap ys ymap hymap :=
    if shape.numel < c.axpy then small.tensorAxpy a xs xmap ys ymap hymap else big.tensorAxpy a xs xmap ys ymap hymap
  tensorAxpySelf {_ _ shape} a data srcMap dstMap hdst h :=
    if shape.numel < c.axpySelf then small.tensorAxpySelf a data srcMap dstMap hdst h
    else big.tensorAxpySelf a data srcMap dstMap hdst h
  tensorScal {_ _ shape} a xs xmap hxmap :=
    if shape.numel < c.scal then small.tensorScal a xs xmap hxmap else big.tensorScal a xs xmap hxmap
  tensorDot {_ _ _ shape} xs xmap ys ymap :=
    if shape.numel < c.dot then small.tensorDot xs xmap ys ymap else big.tensorDot xs xmap ys ymap
  tensorMul {_ _ _ shape} xs xmap ys ymap hymap :=
    if shape.numel < c.mul then small.tensorMul xs xmap ys ymap hymap else big.tensorMul xs xmap ys ymap hymap
  tensorGemv {_ _ _ _ _ rows cols} conjA alpha beta A amap x xmap y ymap hymap :=
    if rows.numel * cols.numel < c.gemv then small.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
    else big.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
  tensorGer {_ _ _ _ _ rows cols} alpha x xmap y ymap A amap hamap :=
    if rows.numel * cols.numel < c.ger then small.tensorGer alpha x xmap y ymap A amap hamap
    else big.tensorGer alpha x xmap y ymap A amap hamap
  tensorGemm {_ _ _ _ _ _ _ bs is js ks} conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    if bs.numel * is.numel * js.numel * ks.numel < c.gemm ∨ js.numel < c.gemmCols then
      small.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
    else big.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew {_ _ _ _ rows cols} conjA alpha A amap x xmap :=
    if rows.numel * cols.numel < c.gemvNew then small.tensorGemvNew conjA alpha A amap x xmap
    else big.tensorGemvNew conjA alpha A amap x xmap
  tensorGemmNew {_ _ _ _ _ _ bs is js ks} conjA conjB alpha A amap B bmap :=
    if bs.numel * is.numel * js.numel * ks.numel < c.gemmNew ∨ js.numel < c.gemmCols then
      small.tensorGemmNew conjA conjB alpha A amap B bmap
    else big.tensorGemmNew conjA conjB alpha A amap B bmap

/-- A cutoff that no call reaches (the number of entries of a storage is below `2 ^ 63`): the method always runs
the loops. For a method where the compiled kernel was not measured faster at any size. -/
def Cutoffs.never : Nat := 2 ^ 63

/-- **The cutoffs of `Complex32` on the host**, measured against NumLean's generic loops
(`Tests/Kernel/Host/ComplexBench.lean`, on a CPU with AVX-512; times of the compiled kernel and of the loops):

* `dot`: 505 ns against 600 ns at `n = 1000`, 130 ns against 50 ns at `n = 64`;
* `axpy`, `scal`, `mul`: 0.57 to 0.76 us against 0.76 to 0.86 us at `n = 1000`, 0.23 us against 0.05 us at
  `n = 64`;
* `gemv`: 2.0 us against 2.6 to 4.7 us for `64 x 64`, 0.57 us against 0.35 us for `16 x 16`; `gemvNew`: 0.28 us
  against 0.40 us for `16 x 16`;
* `gemm`, `gemmNew` (by strips from 16 columns on): 2.7 us and 1.9 us against 4 to 5 us for `16 x 16 x 16`;
* `sum`, `axpySelf`, `ger`: the compiled kernels were not faster at any size (`sum` is the same serial fold;
  `axpySelf` gathers its source; `ger` computes the outer product into a buffer of its own first). -/
def cutoffs32 : Cutoffs where
  sum := Cutoffs.never
  dot := 512
  axpy := 512
  axpySelf := Cutoffs.never
  scal := 512
  mul := 512
  gemv := 2048
  ger := Cutoffs.never
  gemm := 2048
  gemvNew := 256
  gemmNew := 1024
  gemmCols := 0

/-- **The cutoffs of `Complex64` on the host**, measured against the present instance of `Complex64` (the generic
loops, and the native C of `c/complex64_tensor_ops.c` for `dot`, `gemv`, `gemm`):

* `dot`: 0.51 us against 0.80 us at `n = 1000`, 0.13 us against 0.09 us at `n = 64`;
* `axpy`: 0.63 us against 0.68 us at `n = 1000`; `scal`, `mul`: 37 us against 49 us at `n = 10^5`, 0.62 us against
  0.49 us at `n = 1000`;
* `gemm`, `gemmNew`, **by strips only** (`gemmCols = 16`): 55 to 60 us against 81 us for `64 x 64 x 64`, 2.2 to
  3.1 us against 1.7 us for `16 x 16 x 16`; entry by entry the compiled product is 2.3 times slower than the
  native C;
* `gemv`, `gemvNew`: 32 us against 25 us for `288 x 288`: the native C is faster at every size;
* `sum`, `axpySelf`, `ger`: as for `Complex32`. -/
def cutoffs64 : Cutoffs where
  sum := Cutoffs.never
  dot := 256
  axpy := 1024
  axpySelf := Cutoffs.never
  scal := 4096
  mul := 4096
  gemv := Cutoffs.never
  ger := Cutoffs.never
  gemm := 32768
  gemvNew := Cutoffs.never
  gemmNew := 16384
  gemmCols := 16

/-- **The tensor algebra interface of `Complex32` on `Buffer Complex32`, by size**: NumLean's generic loops below
the cutoffs `Host.Cx.cutoffs32`, the compiled kernels `Host.Cx.tensorRingOps32` from them on. The same bits as
either (`Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic`). Not an instance. -/
@[instance_reducible] def tensorRingOpsAuto32 : TensorRingOps (Buffer Complex32) Complex32 :=
  choose cutoffs32 instTensorRingOpsOfArrayType tensorRingOps32

/-- **The tensor algebra interface of `Complex64` on `Buffer Complex64`, by size**: the present instance of
`Complex64` below the cutoffs `Host.Cx.cutoffs64`, the compiled kernels `Host.Cx.tensorRingOps64` from them on.
The same bits as either (`Host.Cx.Lemmas.tensorRingOpsAuto64_eq_generic`). Not an instance. -/
@[instance_reducible] def tensorRingOpsAuto64 : TensorRingOps (Buffer Complex64) Complex64 :=
  choose cutoffs64 instTensorRingOpsBufferComplex64 tensorRingOps64

end NumLean.KernelLang.Host.Cx
