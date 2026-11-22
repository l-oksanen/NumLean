module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Host.Tuning

/-!
# The size-aware tensor algebra of the host: a dispatch between NumLean's loops and the compiled kernels

A launch of a compiled kernel has a fixed cost (the test of the launch, the call of the C: some tens of
nanoseconds), and NumLean's generic loop over four entries takes two. So the structure that is the
`TensorRingOps` of `Float32` and `Float64` is **a dispatch on the size of the problem**:

* `Host.Choice`: one decision per method, a function of the shapes and of the layouts of a call (they are
  arguments of the method); `Host.Choice.ofTable t` are **the decisions of a tuning table** `t`
  (`Host.Tuning.Table`, `Host/Tuning.lean`): the variant of the table for the method, **the class of the layouts**
  (`Host.Tuning.Cls`: one axis or several, consecutive memory or not) and **the work** of the call. **The work is
  compared first** with the floor of the method (for a shape of one axis: one comparison of machine words), and
  below it the generic loop runs without a look at the layouts. From it on the layouts are classified by a walk
  over their strides that builds nothing (`Host.rowMajor`, `Layout.plain`);
* `Host.choice32`, `Host.choice64`: the decisions of the two scalars, **from the tuning of this run**
  (`Host.Tuning.current`: the default tables, made from the measured thresholds `Host.thresholds32`, …, or the
  tables of a tuning file, chosen by the environment variable `NUMLEAN_TUNING_HOST` or `NUMLEAN_TUNING` when the
  program starts). They are the same in a compiled program and under the interpreter of Lean (`#eval`): the
  interpreter calls the compiled code of the library (`precompileLibrary` in `lakefile.lean`);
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

/-- **Which of two implementations a call runs**, one decision per method of `TensorRingOps`, from the shapes and
the layouts of the call: `true` runs the first (`small`) of `Host.tensorRingOpsDispatch`. Any decisions give a
lawful structure (`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`); `Host.Choice.ofTable` are the ones of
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

/-- The class of the layouts of a call on the entries of a shape (`Host.Tuning.Cls`): one axis or several, and
whether every operand is consecutive memory (`rm ()`). -/
@[inline] def vecCls {r : Rank} (shape : Shape r) (rm : Unit → Bool) : Tuning.Cls :=
  match shape with
  | .leaf _ => if rm () then .fast else .strided
  | _ => if rm () then .many else .other

/-- **The decision of a call from a tuning table**: `true` (the generic loop) when the variant of the table for
the method `op`, the class `cls ()` and the work `work` is `0`. **The work is compared with the floor of the method
first**: below it the generic loop runs and the layouts are not looked at (`cls` is not called). -/
@[inline] def decideBy (t : Tuning.Table) (op : Tuning.Op) (work : Nat) (cls : Unit → Tuning.Cls) : Bool :=
  if t.below op work then true else t.generic op (cls ()) work

/-- The decision of an operation on the entries of a shape (`Host.Tuning.Cls` has the classes). -/
@[inline] def vecSmall {r : Rank} (t : Tuning.Table) (op : Tuning.Op) (shape : Shape r) (rm : Unit → Bool) :
    Bool :=
  let work := match shape with
    | .leaf e => e
    | s => s.numel
  decideBy t op work fun _ => vecCls shape rm

/-- The decision of a matrix-vector product: the work is `rows * cols`; a matrix (`rows` and `cols` of one axis)
is of the class `fast` when the matrix and the vector are consecutive memory (`rm ()`), `strided` otherwise; other
shapes are `many` when the matrix is consecutive memory (`rmA ()`), `other` otherwise. -/
@[inline] def matSmall {rr rc : Rank} (t : Tuning.Table) (op : Tuning.Op) (rows : Shape rr) (cols : Shape rc)
    (rm rmA : Unit → Bool) : Bool :=
  match rows, cols with
  | .leaf I, .leaf J => decideBy t op (I * J) fun _ => if rm () then .fast else .strided
  | rows, cols => decideBy t op (rows.numel * cols.numel) fun _ => if rmA () then .many else .other

/-- The decision of a matrix product: the work is `i * j * k` without a batch, of the class `fast` when the
operands are row-major from position `0` (`plain ()`: nothing is gathered) and `strided` otherwise; with a batch
the work is `batch * i * j * k` and the class `other`. -/
@[inline] def mulSmall {rb ri rj rk : Rank} (t : Tuning.Table) (op : Tuning.Op) (bs : Shape rb) (is : Shape ri)
    (js : Shape rj) (ks : Shape rk) (plain : Unit → Bool) : Bool :=
  if bs.numel = 1 then
    decideBy t op (is.numel * js.numel * ks.numel) fun _ => if plain () then .fast else .strided
  else
    decideBy t op (bs.numel * (is.numel * js.numel * ks.numel)) fun _ => .other

/-- **The decisions of a tuning table** (`Host.Tuning.Table`, whose `Cls` documents the classes of every
method). Every decision is lawful (`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`), so the table may be any
value: `Host.Tuning.current` is read when the program starts. -/
@[inline] def Choice.ofTable (t : Tuning.Table) : Choice where
  sum {_ _ shape} xmap := vecSmall t .sum shape fun _ => rowMajor xmap
  axpy {_ _ _ shape} xmap ymap := vecSmall t .axpy shape fun _ => rowMajor xmap && rowMajor ymap
  axpySelf {_ _ shape} src dst := vecSmall t .axpySelf shape fun _ => rowMajor src && rowMajor dst
  scal {_ _ shape} xmap := vecSmall t .scal shape fun _ => rowMajor xmap
  dot {_ _ _ shape} xmap ymap := vecSmall t .dot shape fun _ => rowMajor xmap && rowMajor ymap
  mul {_ _ _ shape} xmap ymap := vecSmall t .mul shape fun _ => rowMajor xmap && rowMajor ymap
  gemv {_ _ _ _ _ rows cols} amap xmap _ :=
    matSmall t .gemv rows cols (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  ger {_ _ _ _ _ rows cols} _ _ _ :=
    match rows, cols with
    | .leaf I, .leaf J => decideBy t .ger (I * J) fun _ => .fast
    | rows, cols => decideBy t .ger (rows.numel * cols.numel) fun _ => .other
  gemm {_ _ _ _ _ _ _ bs is js ks} amap bmap cmap :=
    mulSmall t .gemm bs is js ks fun _ => Layout.plain amap && Layout.plain bmap && Layout.plain cmap
  gemvNew {_ _ _ _ rows cols} amap xmap :=
    matSmall t .gemvNew rows cols (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  gemmNew {_ _ _ _ _ _ bs is js ks} amap bmap :=
    mulSmall t .gemmNew bs is js ks fun _ => Layout.plain amap && Layout.plain bmap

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

/-- **The size-aware tensor algebra over the model**: NumLean's generic instance where `ch` says so, the model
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

/-- **The size-aware tensor algebra of a real scalar on the host**: NumLean's generic instance where `ch` says
so, the compiled kernels `Host.tensorRingOps T C X` otherwise, the operations on vectors split on the shape
(`Host.leafSplit`). Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsAuto [Direct R] (ch : Choice) (T : TileCodes R)
    (C : ChunkCodes R) (X : XCodes R) : TensorRingOps Rs R :=
  leafSplit (tensorRingOpsDispatch ch instTensorRingOpsOfArrayType (tensorRingOps T C X))

/-- **The decisions of `Float32`**: `Host.Choice.ofTable` of its table in the tuning of this run
(`Host.Tuning.current`). -/
@[inline] def choice32 : Choice := Choice.ofTable Tuning.current.f32

/-- **The decisions of `Float64`**: `Host.Choice.ofTable` of its table in the tuning of this run
(`Host.Tuning.current`). -/
@[inline] def choice64 : Choice := Choice.ofTable Tuning.current.f64

/-- **The size-aware tensor algebra of `Float32` on `Buffer Float32`**: NumLean's loops below
the tuning of `Host.choice32`, the compiled kernels from them on. **The instance
`TensorRingOps (Buffer Float32) Float32`** (below). Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto32`, the instance in `Rounding/Instances.lean`. -/
@[instance_reducible] def tensorRingOpsAuto32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOpsAuto choice32 tiles32 chunkCodes32 xcodes32

/-- **The size-aware tensor algebra of `Float64` on `Buffer Float64`**: NumLean's loops below
the tuning of `Host.choice64`, the compiled kernels from them on. **The instance
`TensorRingOps (Buffer Float64) Float64`** (below). Its rounding laws:
`Host.Lemmas.lawfulRoundingTensorRingOpsAuto64`, the instance in `Rounding/Instances.lean`. -/
@[instance_reducible] def tensorRingOpsAuto64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOpsAuto choice64 tiles64 chunkCodes64 xcodes64

/-! ### The instances of the float scalars

Default priority: chosen over the generic `instTensorRingOpsOfArrayType`, which has a low one. -/

attribute [instance] tensorRingOpsAuto32 tensorRingOpsAuto64

end NumLean.KernelLang.Host
