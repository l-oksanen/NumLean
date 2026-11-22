module

public import NumLean.Kernel.Host.RingLemmas
public import NumLean.Kernel.Ring.ReduceChunkLemmas

/-!
# `TensorRingOps` with the reductions in the order of the host: the axioms

`Host.tensorRingOpsModel` (`NumLean/Kernel/Host/Ring.lean`) is `tensorRingOpsOfKernels`
(`NumLean/Kernel/Ring/TensorRingOps.lean`) with four methods replaced by the operations of
`NumLean/Kernel/Ops/Reduce.lean`:

| method | operation |
|---|---|
| `tensorSum` | `Ops.sumByChunks`, entry `0` of the result |
| `tensorDot` | `Ops.dotByChunks`, entry `0` of the result |
| `tensorGemv` | `Ops.gemvByChunksRef` |
| `tensorGemvNew` | `Ops.gemvNewByChunksRef` |

Its theorems are in `NumLean/Kernel/Host/RingLemmas.lean`: over `ℝ` it is every lawful `TensorRingOps`
(`Host.Lemmas.tensorRingOpsModel_real_eq`), and `LawfulRoundingTensorRingOps` holds for it
(`Host.Lemmas.lawfulRoundingTensorRingOpsModel`). Here: these and the theorems of the kernels of the reductions
(`Reduce.Lemmas.sumChunkN_group`, `dotChunkN_group`, `gemvChunkN_group`) depend on Lean's three axioms at most. The
compiled structure is run in `Tests/Kernel/Host/RingRun.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.RingReduceChunk

/-! ### Axioms -/

/--
info: 'NumLean.KernelLang.Reduce.Lemmas.sumChunkN_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Reduce.Lemmas.sumChunkN_group

/--
info: 'NumLean.KernelLang.Reduce.Lemmas.dotChunkN_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Reduce.Lemmas.dotChunkN_group

/--
info: 'NumLean.KernelLang.Reduce.Lemmas.gemvChunkN_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Reduce.Lemmas.gemvChunkN_group

/--
info: 'NumLean.KernelLang.Host.Lemmas.tensorRingOpsModel_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.tensorRingOpsModel_real_eq

/--
info: 'NumLean.KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsModel

end NumLean.Tests.KernelLang.RingReduceChunk
