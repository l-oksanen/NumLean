module

public import NumLean.Kernel.Host.Dispatch
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Ring

/-!
# The size-aware tensor algebra of the host: a dispatch between NumLean's loops and the compiled kernels

The `TensorRingOps` of `Float32` and `Float64` is **a dispatch on the size of the problem** (`Host/Dispatch.lean`)
between NumLean's generic loops and the compiled kernels:

* `Host.choice32`, `Host.choice64`: the decisions of the two scalars, `Host.Choice.ofTable` of their tables **in
  the tuning of this build** (`Host.Tuning.current`: the default tables, or the tables of a tuning file, chosen by
  the setting `NUMLEAN_TUNING_HOST` or `NUMLEAN_TUNING` when NumLean is built). They are the same
  in a compiled program and under the interpreter of Lean (`#eval`): the interpreter calls the compiled code of
  the library (`precompileLibrary` in `lakefile.lean`);
* `Host.tensorRingOpsAuto ch T C X`: the dispatch between **NumLean's generic instance**
  (`instTensorRingOpsOfArrayType`, the loops of `NumLean/Interface/Host/`) and **the compiled
  kernels** `Host.tensorRingOps T C X` (`Host/Ring.lean`), the operations on vectors split on the shape
  (`Host.leafSplit`);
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
that the instance, the parent of `RealModelOps` (`Kernel/Host/Model.lean`) and the structure of the rounding
instance (`Rounding/Instances.lean`) are one. The theorems are in `Host/AutoLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The size-aware tensor algebra over the model**: NumLean's generic instance where `ch` says so, the model
`Host.tensorRingOpsModel` (the launches of `KernelOps`) from them on. What `Host.tensorRingOpsAuto` is equal to
(`Host.Lemmas.tensorRingOpsAuto_eq`). Not an instance. -/
@[instance_reducible] def tensorRingOpsAutoModel [KernelOps R] (ch : Choice) : TensorRingOps Rs R :=
  tensorRingOpsDispatch ch instTensorRingOpsOfArrayType tensorRingOpsModel

/-- **The size-aware tensor algebra of a real scalar on the host**: NumLean's generic instance where `ch` says
so, the compiled kernels `Host.tensorRingOps T C X` otherwise, the operations on vectors split on the shape
(`Host.leafSplit`). Not an instance. -/
@[instance_reducible, inline] def tensorRingOpsAuto [Direct R] (ch : Choice) (T : TileCodes R)
    (C : ChunkCodes R) (X : XCodes R) : TensorRingOps Rs R :=
  leafSplit (tensorRingOpsDispatch ch instTensorRingOpsOfArrayType (tensorRingOps T C X))

/-- **The decisions of `Float32`**: `Host.Choice.ofTable` of its table in the tuning of this build
(`Host.Tuning.current`). -/
@[inline] def choice32 : Choice := Choice.ofTable Tuning.current.f32

/-- **The decisions of `Float64`**: `Host.Choice.ofTable` of its table in the tuning of this build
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
