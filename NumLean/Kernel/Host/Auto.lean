module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Kernel.Host.Ring

/-!
# The size-aware tensor algebra of the host: a dispatch between NumLean's loops and the compiled kernels

A launch of a compiled kernel has a fixed cost (the test of the launch, the call of the C: some tens of
nanoseconds), and NumLean's generic loop over four entries takes two. So the structure that is to be the
`TensorRingOps` of `Float32` and `Float64` is **a dispatch on the size of the problem**:

* `Host.Thresholds`: one number per method of `TensorRingOps`, **the work below which the generic loop runs**;
  `Host.thresholds32`, `Host.thresholds64` are the measured values (the crossover table is in
  `ai/notes/kernel_host_benchmarks.md`);
* `Host.tensorRingOpsDispatch thr small big : TensorRingOps Rs R`: every method is
  `if work < threshold then small.method … else big.method …`. The work of a call is read from the shapes, which
  are arguments of the method (`Host.work1`, `work2`, `work4`): the entries of the shape for the operations on
  vectors, `rows * cols` for `tensorGemv`, `tensorGemvNew` and `tensorGer`, `batch * i * j * k` (the number of
  multiply-adds) for `tensorGemm` and `tensorGemmNew`. The test is one comparison of machine words for a shape of
  one axis;
* `Host.tensorRingOpsAuto thr T C X`: the dispatch between **NumLean's generic instance**
  (`instTensorRingOpsOfArrayType`, the loops of `NumLean/Interface/Host/`) below the threshold and **the compiled
  kernels** `Host.tensorRingOps T C X` (`Host/Ring.lean`) from it on;
* `Host.tensorRingOpsAutoModel thr`: the same with the model `Host.tensorRingOpsModel` (the launches of
  `KernelOps`) in the place of the compiled kernels: what `Host.tensorRingOpsAuto` is equal to;
* **`Host.tensorRingOpsAuto32 : TensorRingOps (Buffer Float32) Float32`** and
  **`Host.tensorRingOpsAuto64 : TensorRingOps (Buffer Float64) Float64`**.

**The bits of a result depend on the size class.** The two branches are different programs: the generic loop adds
in the order of the entries and does not fuse; the compiled kernels fuse (`fma`) and sum in the order of the
host's chunks. On floats a sum of 100 entries and the same sum as part of a call above the threshold may differ in
their last bits. This is within the contract of the class on floats: **only the rounding laws are promised**
(`LawfulRoundingTensorRingOps`: every method within its error bound of the exact real result), not the bits, and
both branches satisfy them, so the dispatch does (`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`). A given
call (the same shapes) always takes the same branch, so a result is reproducible. Over `ℝ` nothing depends on the
branch: the dispatch is every lawful `TensorRingOps` (`Host.Lemmas.tensorRingOpsAutoModel_real_eq`).

They are **definitions, not instances**. The theorems are in `Host/AutoLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

/-- **The work below which the generic loop runs**, one number per method of `TensorRingOps` (see the module
documentation for the unit of each). `0` sends every call to the compiled kernels. -/
structure Thresholds where
  /-- `tensorSum`: entries. -/
  sum : Nat
  /-- `tensorAxpy`: entries. -/
  axpy : Nat
  /-- `tensorAxpySelf`: entries. -/
  axpySelf : Nat
  /-- `tensorScal`: entries. -/
  scal : Nat
  /-- `tensorDot`: entries. -/
  dot : Nat
  /-- `tensorMul`: entries. -/
  mul : Nat
  /-- `tensorGemv`: `rows * cols`. -/
  gemv : Nat
  /-- `tensorGer`: `rows * cols`. -/
  ger : Nat
  /-- `tensorGemm`: `batch * i * j * k`. -/
  gemm : Nat
  /-- `tensorGemvNew`: `rows * cols`. -/
  gemvNew : Nat
  /-- `tensorGemmNew`: `batch * i * j * k`. -/
  gemmNew : Nat
  deriving Repr, DecidableEq

/-- The work of an operation on the entries of a shape: their number. -/
@[inline] def work1 {r : Rank} (shape : Shape r) : Nat := shape.numel

/-- The work of an operation on a matrix of `rows x cols`: the number of its entries. -/
@[inline] def work2 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) : Nat := rows.numel * cols.numel

/-- The work of a batched matrix product: the number of its multiply-adds, `batch * i * j * k`. -/
@[inline] def work4 {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk) : Nat :=
  bs.numel * is.numel * js.numel * ks.numel

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **A `TensorRingOps` that chooses between two by the size of the problem**: every method runs `small` when the
work of the call is below its threshold, and `big` otherwise (see the module documentation). Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsDispatch (thr : Thresholds) (small big : TensorRingOps Rs R) :
    TensorRingOps Rs R where
  tensorSum {_ _ shape} xs xmap :=
    if work1 shape < thr.sum then small.tensorSum xs xmap else big.tensorSum xs xmap
  tensorAxpy {_ _ _ shape} a xs xmap ys ymap hymap :=
    if work1 shape < thr.axpy then small.tensorAxpy a xs xmap ys ymap hymap
    else big.tensorAxpy a xs xmap ys ymap hymap
  tensorAxpySelf {_ _ shape} a data srcMap dstMap hdst h :=
    if work1 shape < thr.axpySelf then small.tensorAxpySelf a data srcMap dstMap hdst h
    else big.tensorAxpySelf a data srcMap dstMap hdst h
  tensorScal {_ _ shape} a xs xmap hxmap :=
    if work1 shape < thr.scal then small.tensorScal a xs xmap hxmap else big.tensorScal a xs xmap hxmap
  tensorDot {_ _ _ shape} xs xmap ys ymap :=
    if work1 shape < thr.dot then small.tensorDot xs xmap ys ymap else big.tensorDot xs xmap ys ymap
  tensorMul {_ _ _ shape} xs xmap ys ymap hymap :=
    if work1 shape < thr.mul then small.tensorMul xs xmap ys ymap hymap else big.tensorMul xs xmap ys ymap hymap
  tensorGemv {_ _ _ _ _ rows cols} conjA alpha beta A amap x xmap y ymap hymap :=
    if work2 rows cols < thr.gemv then small.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
    else big.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
  tensorGer {_ _ _ _ _ rows cols} alpha x xmap y ymap A amap hamap :=
    if work2 rows cols < thr.ger then small.tensorGer alpha x xmap y ymap A amap hamap
    else big.tensorGer alpha x xmap y ymap A amap hamap
  tensorGemm {_ _ _ _ _ _ _ bs is js ks} conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    if work4 bs is js ks < thr.gemm then small.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
    else big.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew {_ _ _ _ rows cols} conjA alpha A amap x xmap :=
    if work2 rows cols < thr.gemvNew then small.tensorGemvNew conjA alpha A amap x xmap
    else big.tensorGemvNew conjA alpha A amap x xmap
  tensorGemmNew {_ _ _ _ _ _ bs is js ks} conjA conjB alpha A amap B bmap :=
    if work4 bs is js ks < thr.gemmNew then small.tensorGemmNew conjA conjB alpha A amap B bmap
    else big.tensorGemmNew conjA conjB alpha A amap B bmap

/-- **The size-aware tensor algebra over the model**: NumLean's generic instance below the thresholds, the model
`Host.tensorRingOpsModel` (the launches of `KernelOps`) from them on. What `Host.tensorRingOpsAuto` is equal to
(`Host.Lemmas.tensorRingOpsAuto_eq`). Not an instance. -/
@[instance_reducible] def tensorRingOpsAutoModel [KernelOps R] (thr : Thresholds) : TensorRingOps Rs R :=
  tensorRingOpsDispatch thr instTensorRingOpsOfArrayType tensorRingOpsModel

/-- **The size-aware tensor algebra of a real scalar on the host**: NumLean's generic instance below the
thresholds `thr`, the compiled kernels `Host.tensorRingOps T C X` from them on. Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsAuto [Direct R] (thr : Thresholds) (T : TileCodes R)
    (C : ChunkCodes R) (X : XCodes R) : TensorRingOps Rs R :=
  tensorRingOpsDispatch thr instTensorRingOpsOfArrayType (tensorRingOps T C X)

/-- **The thresholds of `Float32`**: the measured work below which the generic loop is faster than the compiled
kernel, with a margin (`ai/notes/kernel_host_benchmarks.md` has the crossover table and how it was read). -/
def thresholds32 : Thresholds where
  sum := 2000
  axpy := 1000
  axpySelf := 1000
  scal := 1000
  dot := 2000
  mul := 1000
  gemv := 16000
  ger := 16000
  gemm := 200000
  gemvNew := 16000
  gemmNew := 200000

/-- **The thresholds of `Float64`** (see `Host.thresholds32`). -/
def thresholds64 : Thresholds where
  sum := 2000
  axpy := 1000
  axpySelf := 1000
  scal := 1000
  dot := 2000
  mul := 1000
  gemv := 16000
  ger := 16000
  gemm := 200000
  gemvNew := 16000
  gemmNew := 200000

/-- **The size-aware tensor algebra of `Float32` on `Buffer Float32`**: NumLean's loops below
`Host.thresholds32`, the compiled kernels from them on. Not an instance. Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto32`. -/
@[instance_reducible] def tensorRingOpsAuto32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOpsAuto thresholds32 tiles32 chunkCodes32 xcodes32

/-- **The size-aware tensor algebra of `Float64` on `Buffer Float64`**: NumLean's loops below
`Host.thresholds64`, the compiled kernels from them on. Not an instance. Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto64`. -/
@[instance_reducible] def tensorRingOpsAuto64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOpsAuto thresholds64 tiles64 chunkCodes64 xcodes64

end NumLean.KernelLang.Host
