module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Kernel.Host.Ring

/-!
# The size-aware tensor algebra of the host: a dispatch between NumLean's loops and the compiled kernels

A launch of a compiled kernel has a fixed cost (the test of the launch, the call of the C: some tens of
nanoseconds), and NumLean's generic loop over four entries takes two. So the structure that is the
`TensorRingOps` of `Float32` and `Float64` is **a dispatch on the size of the problem**:

* `Host.Thresholds`: one number per method of `TensorRingOps`, **the work below which the generic loop runs**
  (the entries of the shape for the operations on vectors, `rows * cols` for `tensorGemv`, `tensorGemvNew` and
  `tensorGer`, `i * j * k`, the number of multiply-adds, for `tensorGemm` and `tensorGemmNew`);
* `Host.Choice`: one decision per method, a function of the shapes and of the layouts of a call (they are
  arguments of the method); `Host.Choice.ofThresholds one strided many` are the decisions of the host. **The
  size is compared first** (for a shape of one axis: one comparison of machine words), and below the thresholds
  `one` the generic loop runs without a look at the layout. From them on the layout is classified by a walk over
  its strides that builds nothing (`Host.rowMajor`, `Layout.plain`): consecutive memory runs the compiled
  kernel; an update through a strided layout of one axis runs it from the thresholds `strided` on, the other
  calls that a compiled kernel serves well from the thresholds `many` on; and **the layouts where the compiled
  kernels are slower at every size always run the generic loop** (a sum, a dot product or an entry-wise product
  through strides, entries of a shape of several axes that are not consecutive memory, a rank-one update that is
  not of a matrix, a batch of matrix products);
* `Host.thresholds32`, `Host.thresholdsStrided32`, `Host.thresholdsMany32` and the three of `Float64`: the
  measured values
  (the crossover table is in `ai/notes/kernel_host_benchmarks.md`);
* `Host.choice32`, `Host.choice64`: the decisions of the two scalars. They are the same in a compiled program and
  under the interpreter of Lean (`#eval`): the interpreter calls the compiled code of the library
  (`precompileLibrary` in `lakefile.lean`), so `#eval` runs the compiled kernels above the thresholds;
* `Host.tensorRingOpsDispatch ch small big : TensorRingOps Rs R`: every method is
  `if decision then small.method … else big.method …`;
* `Host.tensorRingOpsAuto ch T C X`: the dispatch between **NumLean's generic instance**
  (`instTensorRingOpsOfArrayType`, the loops of `NumLean/Interface/Host/`) and **the compiled
  kernels** `Host.tensorRingOps T C X` (`Host/Ring.lean`);
* `Host.tensorRingOpsAutoModel ch`: the same with the model `Host.tensorRingOpsModel` (the launches of
  `KernelOps`) in the place of the compiled kernels: what `Host.tensorRingOpsAuto` is equal to;
* **`Host.tensorRingOpsAuto32 : TensorRingOps (Buffer Float32) Float32`** and
  **`Host.tensorRingOpsAuto64 : TensorRingOps (Buffer Float64) Float64`**: **the instances** of the two float
  scalars (the last lines of this file; default priority, so they are chosen over the generic instance, which has
  a low one).

**The bits of a result depend on the size class and on the class of the layout.** The two branches are different programs: the generic loop adds
in the order of the entries and does not fuse; the compiled kernels fuse (`fma`) and sum in the order of the
host's chunks. On floats a sum of 100 entries and the same sum as part of a call above the threshold may differ in
their last bits. This is within the contract of the class on floats: **only the rounding laws are promised**
(`LawfulRoundingTensorRingOps`: every method within its error bound of the exact real result), not the bits, and
both branches satisfy them, so the dispatch does (`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`). A given
call (the same shapes and layouts) always takes the same branch, in a compiled program and under `#eval` alike, so
a result is reproducible. Over `ℝ` nothing depends on the
branch: the dispatch is every lawful `TensorRingOps` (`Host.Lemmas.tensorRingOpsAutoModel_real_eq`).

**A module below this one sees only the generic instance at the floats.** So no module below this one may
resolve `TensorRingOps (Buffer Float64) Float64` or `TensorRingOps (Buffer Float32) Float32` by instance search
(it would get a different structure from the one of its importers); the modules of `NumLean/Kernel/` name the
structure they mean. `Tests/Scalar/FloatTensorRingOpsDiamonds.lean` checks that the library has no such use, and
that the instance, the parent of `RealModelOps` (`Scalar/Model/Float.lean`) and the structure of the rounding
instance (`Rounding/Instances.lean`) are one. The theorems are in `Host/AutoLemmas.lean`.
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

/-- **Which of two implementations a call runs**, one decision per method of `TensorRingOps`, from the shapes and
the layouts of the call: `true` runs the first (`small`) of `Host.tensorRingOpsDispatch`. Any decisions give a
lawful structure (`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`); `Host.Choice.ofThresholds` are the ones of
the host. -/
structure Choice where
  /-- `tensorSum`. -/
  sum : {r : Rank} → {n : Nat} → {shape : Shape r} → Layout shape h(n) → Bool
  /-- `tensorAxpy`. -/
  axpy : {r : Rank} → {m n : Nat} → {shape : Shape r} → Layout shape h(n) → Layout shape h(m) → Bool
  /-- `tensorAxpySelf`. -/
  axpySelf : {r : Rank} → {n : Nat} → {shape : Shape r} → Layout shape h(n) → Layout shape h(n) → Bool
  /-- `tensorScal`. -/
  scal : {r : Rank} → {n : Nat} → {shape : Shape r} → Layout shape h(n) → Bool
  /-- `tensorDot`. -/
  dot : {r : Rank} → {m n : Nat} → {shape : Shape r} → Layout shape h(n) → Layout shape h(m) → Bool
  /-- `tensorMul`. -/
  mul : {r : Rank} → {m n : Nat} → {shape : Shape r} → Layout shape h(n) → Layout shape h(m) → Bool
  /-- `tensorGemv`. -/
  gemv : {an xn yn : Nat} → {ra rc : Rank} → {rows : Shape ra} → {cols : Shape rc} →
    Layout (.prod rows cols) h(an) → Layout cols h(xn) → Layout rows h(yn) → Bool
  /-- `tensorGer`. -/
  ger : {an xn yn : Nat} → {rr rc : Rank} → {rows : Shape rr} → {cols : Shape rc} →
    Layout rows h(xn) → Layout cols h(yn) → Layout (.prod rows cols) h(an) → Bool
  /-- `tensorGemm`. -/
  gemm : {an bn cn : Nat} → {rb ri rj rk : Rank} → {bs : Shape rb} → {is : Shape ri} → {js : Shape rj} →
    {ks : Shape rk} → Layout (.prod bs (.prod is ks)) h(an) → Layout (.prod bs (.prod ks js)) h(bn) →
    Layout (.prod bs (.prod is js)) h(cn) → Bool
  /-- `tensorGemvNew`. -/
  gemvNew : {an xn : Nat} → {ra rc : Rank} → {rows : Shape ra} → {cols : Shape rc} →
    Layout (.prod rows cols) h(an) → Layout cols h(xn) → Bool
  /-- `tensorGemmNew`. -/
  gemmNew : {an bn : Nat} → {rb ri rj rk : Rank} → {bs : Shape rb} → {is : Shape ri} → {js : Shape rj} →
    {ks : Shape rk} → Layout (.prod bs (.prod is ks)) h(an) → Layout (.prod bs (.prod ks js)) h(bn) → Bool

/-- **The layout has the row-major strides of its shape** (from any offset): its entries are consecutive memory
in the order of the indices. A walk over the strides (`Layout.rowGo`); nothing is built. -/
@[inline] def rowMajor {r : Rank} {shape : Shape r} {n : Nat} (l : Layout shape h(n)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0

/-- The decision of an operation on the entries of a shape. **The size is compared first**: below `one` the
generic loop runs and the layout is not looked at. From `one` on: for one axis, the compiled kernel when the
entries are consecutive memory (`rm ()`), and through strides the compiled kernel from `strided` entries on when
the operation has a kernel that serves strides well (`stridedOK`), else the generic loop; for a shape of more
axes, the compiled kernel from `many` entries on when the entries are consecutive memory, else the generic
loop. -/
@[inline] def vecSmall {r : Rank} (shape : Shape r) (one strided many : Nat) (stridedOK : Bool) (rm : Unit → Bool) :
    Bool :=
  match shape with
  | .leaf e =>
    if e < one then true
    else if rm () then false
    else if stridedOK then decide (e < strided) else true
  | s =>
    if s.numel < one then true
    else if rm () then decide (s.numel < many) else true

/-- The decision of a matrix-vector product. The size is compared first: below `one` the generic loop runs. From
`one` on: for a matrix (`rows` and `cols` of one axis), the compiled kernel when the matrix and the vector are
consecutive memory (`rm ()`) and from `rows * cols = many` on otherwise; for other shapes, the compiled kernel
from `many` on when the matrix is consecutive memory (`rmA ()`), else the generic loop. -/
@[inline] def matSmall {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (one many : Nat) (rm rmA : Unit → Bool) :
    Bool :=
  match rows, cols with
  | .leaf I, .leaf J =>
    if I * J < one then true
    else if rm () then false else decide (I * J < many)
  | rows, cols =>
    if rows.numel * cols.numel < one then true
    else if rmA () then decide (rows.numel * cols.numel < many) else true

/-- The decision of a matrix product: always the generic loop with a batch; without one, the generic loop below
`i * j * k = one`, and from there on the compiled kernels when the operands are row-major from position `0`
(`plain ()`: nothing is gathered), and from `i * j * k = many` on otherwise. -/
@[inline] def mulSmall {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (one many : Nat) (plain : Unit → Bool) : Bool :=
  if bs.numel = 1 then
    (if is.numel * js.numel * ks.numel < one then true
     else if plain () then false
     else decide (is.numel * js.numel * ks.numel < many))
  else true

/-- **The decisions of the host**, from three sets of thresholds: `one` for the calls that the launches on the
operands serve at their best (consecutive memory through a shape of one axis; a matrix of consecutive memory),
`strided` for the updates through a strided layout of one axis, `many` for the other calls that a compiled kernel
serves well. A call whose layout the compiled kernels serve worse than the generic loop at every size (a sum, a
dot product or an entry-wise product through strides; entries of a shape of several axes that are not
consecutive memory; a rank-one update that is not of a matrix; a batch of products) always runs the generic
loop. -/
@[inline] def Choice.ofThresholds (one strided many : Thresholds) : Choice where
  sum {_ _ shape} xmap := vecSmall shape one.sum strided.sum many.sum false fun _ => rowMajor xmap
  axpy {_ _ _ shape} xmap ymap :=
    vecSmall shape one.axpy strided.axpy many.axpy true fun _ => rowMajor xmap && rowMajor ymap
  axpySelf {_ _ shape} src dst :=
    vecSmall shape one.axpySelf strided.axpySelf many.axpySelf true fun _ => rowMajor src && rowMajor dst
  scal {_ _ shape} xmap := vecSmall shape one.scal strided.scal many.scal true fun _ => rowMajor xmap
  dot {_ _ _ shape} xmap ymap :=
    vecSmall shape one.dot strided.dot many.dot false fun _ => rowMajor xmap && rowMajor ymap
  mul {_ _ _ shape} xmap ymap :=
    vecSmall shape one.mul strided.mul many.mul false fun _ => rowMajor xmap && rowMajor ymap
  gemv {_ _ _ _ _ rows cols} amap xmap _ :=
    matSmall rows cols one.gemv many.gemv (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  ger {_ _ _ _ _ rows cols} _ _ _ :=
    match rows, cols with
    | .leaf I, .leaf J => decide (I * J < one.ger)
    | _, _ => true
  gemm {_ _ _ _ _ _ _ bs is js ks} amap bmap cmap :=
    mulSmall bs is js ks one.gemm many.gemm fun _ => Layout.plain amap && Layout.plain bmap && Layout.plain cmap
  gemvNew {_ _ _ _ rows cols} amap xmap :=
    matSmall rows cols one.gemvNew many.gemvNew (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  gemmNew {_ _ _ _ _ _ bs is js ks} amap bmap :=
    mulSmall bs is js ks one.gemmNew many.gemmNew fun _ => Layout.plain amap && Layout.plain bmap

/-- **A `TensorRingOps` that chooses between two by the shapes and the layouts of the call**: every method runs
`small` when the decision `ch` of the method is `true`, and `big` otherwise (see the module documentation). For
any scalar (real or complex) and any storage. Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsDispatch {Rs R : Type} [RingOps R] [Star R] [ArrayType Rs R]
    [HasDefaultFlatRepr R Rs] (ch : Choice) (small big : TensorRingOps Rs R) : TensorRingOps Rs R where
  tensorSum xs xmap := if ch.sum xmap then small.tensorSum xs xmap else big.tensorSum xs xmap
  tensorAxpy a xs xmap ys ymap hymap :=
    if ch.axpy xmap ymap then small.tensorAxpy a xs xmap ys ymap hymap
    else big.tensorAxpy a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst h :=
    if ch.axpySelf srcMap dstMap then small.tensorAxpySelf a data srcMap dstMap hdst h
    else big.tensorAxpySelf a data srcMap dstMap hdst h
  tensorScal a xs xmap hxmap :=
    if ch.scal xmap then small.tensorScal a xs xmap hxmap else big.tensorScal a xs xmap hxmap
  tensorDot xs xmap ys ymap :=
    if ch.dot xmap ymap then small.tensorDot xs xmap ys ymap else big.tensorDot xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap :=
    if ch.mul xmap ymap then small.tensorMul xs xmap ys ymap hymap else big.tensorMul xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap :=
    if ch.gemv amap xmap ymap then small.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
    else big.tensorGemv conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap :=
    if ch.ger xmap ymap amap then small.tensorGer alpha x xmap y ymap A amap hamap
    else big.tensorGer alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    if ch.gemm amap bmap cmap then small.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
    else big.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap :=
    if ch.gemvNew amap xmap then small.tensorGemvNew conjA alpha A amap x xmap
    else big.tensorGemvNew conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap :=
    if ch.gemmNew amap bmap then small.tensorGemmNew conjA conjB alpha A amap B bmap
    else big.tensorGemmNew conjA conjB alpha A amap B bmap

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The size-aware tensor algebra over the model**: NumLean's generic instance below the thresholds, the model
`Host.tensorRingOpsModel` (the launches of `KernelOps`) from them on. What `Host.tensorRingOpsAuto` is equal to
(`Host.Lemmas.tensorRingOpsAuto_eq`). Not an instance. -/
@[instance_reducible] def tensorRingOpsAutoModel [KernelOps R] (ch : Choice) : TensorRingOps Rs R :=
  tensorRingOpsDispatch ch instTensorRingOpsOfArrayType tensorRingOpsModel

/-- **`ops` with every operation on vectors split on the shape of the call**: a shape of one axis and the others,
each case the method of `ops` (`Host.Lemmas.leafSplit_eq`: it is `ops`). Compiled code: inlined at a call whose
shape is not known when it is compiled, the case of one axis is compiled with the shape known, and so builds
nothing that only a shape of several axes needs (NumLean's loops otherwise build the closure of the walk over
the axes, the scalar boxed in it, before they look at the shape). -/
@[instance_reducible, inline] def leafSplit {Rs R : Type} [RingOps R] [Star R] [ArrayType Rs R]
    [HasDefaultFlatRepr R Rs] (ops : TensorRingOps Rs R) : TensorRingOps Rs R where
  tensorSum {r _ shape} xs xmap :=
    match r, shape, xmap with
    | _, .leaf _, xmap => ops.tensorSum xs xmap
    | _, _, xmap => ops.tensorSum xs xmap
  tensorAxpy {r _ _ shape} a xs xmap ys ymap hymap :=
    match r, shape, xmap, ymap, hymap with
    | _, .leaf _, xmap, ymap, hymap => ops.tensorAxpy a xs xmap ys ymap hymap
    | _, _, xmap, ymap, hymap => ops.tensorAxpy a xs xmap ys ymap hymap
  tensorAxpySelf {r _ shape} a data srcMap dstMap hdst h :=
    match r, shape, srcMap, dstMap, hdst, h with
    | _, .leaf _, srcMap, dstMap, hdst, h => ops.tensorAxpySelf a data srcMap dstMap hdst h
    | _, _, srcMap, dstMap, hdst, h => ops.tensorAxpySelf a data srcMap dstMap hdst h
  tensorScal {r _ shape} a xs xmap hxmap :=
    match r, shape, xmap, hxmap with
    | _, .leaf _, xmap, hxmap => ops.tensorScal a xs xmap hxmap
    | _, _, xmap, hxmap => ops.tensorScal a xs xmap hxmap
  tensorDot {r _ _ shape} xs xmap ys ymap :=
    match r, shape, xmap, ymap with
    | _, .leaf _, xmap, ymap => ops.tensorDot xs xmap ys ymap
    | _, _, xmap, ymap => ops.tensorDot xs xmap ys ymap
  tensorMul {r _ _ shape} xs xmap ys ymap hymap :=
    match r, shape, xmap, ymap, hymap with
    | _, .leaf _, xmap, ymap, hymap => ops.tensorMul xs xmap ys ymap hymap
    | _, _, xmap, ymap, hymap => ops.tensorMul xs xmap ys ymap hymap
  tensorGemv := ops.tensorGemv
  tensorGer := ops.tensorGer
  tensorGemm := ops.tensorGemm
  tensorGemvNew := ops.tensorGemvNew
  tensorGemmNew := ops.tensorGemmNew

/-- **The size-aware tensor algebra of a real scalar on the host**: NumLean's generic instance below the
thresholds `thr`, the compiled kernels `Host.tensorRingOps T C X` from them on, the operations on vectors split on
the shape (`Host.leafSplit`). Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsAuto [Direct R] (ch : Choice) (T : TileCodes R)
    (C : ChunkCodes R) (X : XCodes R) : TensorRingOps Rs R :=
  leafSplit (tensorRingOpsDispatch ch instTensorRingOpsOfArrayType (tensorRingOps T C X))

/-- **The thresholds of `Float32` for the calls that the launches on the operands serve** (a shape of one axis,
a matrix of consecutive memory): the measured work below which the generic loop is faster than the compiled
kernel, with a margin (`ai/notes/kernel_host_benchmarks.md` has the crossover table and how it was read). -/
def thresholds32 : Thresholds where
  sum := 320
  axpy := 128
  axpySelf := 128
  scal := 160
  dot := 384
  mul := 256
  gemv := 10000
  ger := 256
  gemm := 6000
  gemvNew := 5000
  gemmNew := 1000

/-- **The thresholds of `Float32` for the other calls that a compiled kernel serves** (consecutive memory through
a shape of several axes; a matrix through strides): these launches normalise the axes of their layouts, gather an
operand or walk it by strides. -/
def thresholdsMany32 : Thresholds where
  sum := 4000
  axpy := 2000
  axpySelf := 2000
  scal := 2000
  dot := 7000
  mul := 2000
  gemv := 150000
  ger := 0
  gemm := 60000
  gemvNew := 150000
  gemmNew := 60000

/-- **The thresholds of `Float64`** for the calls that the launches on the operands serve (see
`Host.thresholds32`). -/
def thresholds64 : Thresholds where
  sum := 320
  axpy := 128
  axpySelf := 128
  scal := 160
  dot := 384
  mul := 256
  gemv := 10000
  ger := 256
  gemm := 6000
  gemvNew := 5000
  gemmNew := 1000

/-- **The thresholds of `Float64`** for the other calls that a compiled kernel serves (see
`Host.thresholdsMany32`). -/
def thresholdsMany64 : Thresholds where
  sum := 4000
  axpy := 2000
  axpySelf := 2000
  scal := 2000
  dot := 7000
  mul := 2000
  gemv := 150000
  ger := 0
  gemm := 60000
  gemvNew := 150000
  gemmNew := 60000

/-- **The thresholds of `Float32` for the updates through a strided layout of one axis** (`tensorAxpy`,
`tensorAxpySelf`, `tensorScal`; the other fields are not read: those operations run the generic loop through
strides, or have their own rule). -/
def thresholdsStrided32 : Thresholds where
  sum := 0
  axpy := 512
  axpySelf := 512
  scal := 384
  dot := 0
  mul := 0
  gemv := 0
  ger := 0
  gemm := 0
  gemvNew := 0
  gemmNew := 0

/-- **The thresholds of `Float64` for the updates through a strided layout of one axis** (`tensorAxpy`,
`tensorAxpySelf`, `tensorScal`; the other fields are not read: those operations run the generic loop through
strides, or have their own rule). -/
def thresholdsStrided64 : Thresholds where
  sum := 0
  axpy := 512
  axpySelf := 512
  scal := 384
  dot := 0
  mul := 0
  gemv := 0
  ger := 0
  gemm := 0
  gemvNew := 0
  gemmNew := 0

/-- **The decisions of `Float32`**: `Host.Choice.ofThresholds` of its three sets of thresholds. -/
@[inline] def choice32 : Choice := Choice.ofThresholds thresholds32 thresholdsStrided32 thresholdsMany32

/-- **The decisions of `Float64`**: `Host.Choice.ofThresholds` of its three sets of thresholds. -/
@[inline] def choice64 : Choice := Choice.ofThresholds thresholds64 thresholdsStrided64 thresholdsMany64

/-- **The size-aware tensor algebra of `Float32` on `Buffer Float32`**: NumLean's loops below
the thresholds of `Host.choice32`, the compiled kernels from them on. **The instance
`TensorRingOps (Buffer Float32) Float32`** (below). Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto32`, the instance in `Rounding/Instances.lean`. -/
@[instance_reducible] def tensorRingOpsAuto32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOpsAuto choice32 tiles32 chunkCodes32 xcodes32

/-- **The size-aware tensor algebra of `Float64` on `Buffer Float64`**: NumLean's loops below
the thresholds of `Host.choice64`, the compiled kernels from them on. **The instance
`TensorRingOps (Buffer Float64) Float64`** (below). Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto64`, the instance in `Rounding/Instances.lean`. -/
@[instance_reducible] def tensorRingOpsAuto64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOpsAuto choice64 tiles64 chunkCodes64 xcodes64

/-! ### The instances of the float scalars

Default priority: chosen over the generic `instTensorRingOpsOfArrayType`, which has a low one. -/

attribute [instance] tensorRingOpsAuto32 tensorRingOpsAuto64

end NumLean.KernelLang.Host
