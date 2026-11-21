module

public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.ReduceFastLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Host.RingLemmas
public import NumLean.Kernel.Ring.ReduceChunkLemmas
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# `TensorRingOps` with the reductions in the order of the host: the laws hold

`tensorRingOpsOfKernels` (`NumLean/Kernel/Ring/TensorRingOps.lean`) with four methods replaced by the operations
of `NumLean/Kernel/Ops/ReduceChunk.lean`:

| method | operation |
|---|---|
| `tensorSum` | `Ops.sumC`, entry `0` of the result |
| `tensorDot` | `Ops.dotC`, entry `0` of the result |
| `tensorGemv` | `Ops.gemvC` |
| `tensorGemvNew` | `Ops.gemvNewC` |

Stated and proved here, as the check that the replacement keeps every theorem about the structure:

* `chunkRing`: the structure; `hostChunkRing L C`: the same with every operation compiled
  (`Host.tensorRingOps` with the four methods replaced by the operations of `Host/ReduceFast.lean`);
* `chunkRing_real_eq`: **over `ℝ` the structure is every lawful `TensorRingOps`**;
* `chunkRing_lawfulRounding`: **`LawfulRoundingTensorRingOps` holds for it**, every field as the class states it,
  for a real scalar with `LawfulRoundingROps` where adding a zero is exact;
* `hostChunkRing_eq`: the compiled structure is the structure, through any instance of `KernelOps`;
  `hostChunkRing_lawfulRounding32`, `hostChunkRing_lawfulRounding64`: the rounding laws of the compiled
  structures at `Float32` and `Float64`;
* the theorems depend on Lean's three axioms at most.

The proofs are the proofs of `Ring/Internal/Exact.lean`, `Ring/Internal/Lawful.lean` and `Host/RingLemmas.lean`
with the lines of the four methods replaced.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.RingReduceChunk

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Ops

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `tensorRingOpsOfKernels` with `tensorSum`, `tensorDot`, `tensorGemv` and `tensorGemvNew` by the reductions
in the order of the host. -/
@[instance_reducible] def chunkRing : TensorRingOps Rs R where
  tensorSum xs xmap := (sumC xs xmap (zeros 1))[(0 : Fin 1)]
  tensorAxpy a xs xmap ys ymap hymap := axpyR a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := axpySelfR a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := scalR a xs xmap hxmap
  tensorDot xs xmap ys ymap := (dotC xs xmap ys ymap (zeros 1))[(0 : Fin 1)]
  tensorMul xs xmap ys ymap hymap := mulR xs xmap ys ymap hymap
  tensorGemv _ alpha beta A amap x xmap y ymap hymap := gemvC alpha beta A amap x xmap y ymap hymap (zeros _)
  tensorGer alpha x xmap y ymap A amap hamap := gerR alpha x xmap y ymap A amap hamap
  tensorGemm _ _ alpha beta A amap B bmap C cmap hcmap := gemmR alpha beta A amap B bmap C cmap hcmap (zeros _)
  tensorGemvNew _ alpha A amap x xmap := gemvNewC alpha A amap x xmap (zeros _)
  tensorGemmNew _ _ alpha A amap B bmap := gemmNew alpha A amap B bmap (zeros _)

end

section

open NumLean.KernelLang.Ops.Lemmas

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the structure is every lawful `TensorRingOps`**: equal to it, field by field. -/
theorem chunkRing_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (chunkRing : TensorRingOps Rs ℝ) = inst := by
  have hstar : ∀ x : ℝ, star x = x := fun _ => rfl
  refine TensorRingOps.Internal.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact sumC_eq_tensorSum xs xmap _
  · funext r m n shape a xs xmap ys ymap hymap
    exact axpyR_eq_tensorAxpy_real a xs xmap ys ymap hymap
  · funext r n shape a data srcMap dstMap hdst h
    exact axpySelfR_eq_tensorAxpySelf a data srcMap dstMap hdst h
  · funext r n shape a xs xmap hxmap
    exact scalR_eq_tensorScal a xs xmap hxmap
  · funext r m n shape xs xmap ys ymap
    exact dotC_eq_tensorDot hstar xs xmap ys ymap _
  · funext r m n shape xs xmap ys ymap hymap
    exact mulR_eq_tensorMul xs xmap ys ymap hymap
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact (gemvC_eq_tensorGemv alpha beta A amap x xmap y ymap hymap _).trans
      (TensorRingOps.tensorGemv_conj_eq hstar conjA alpha beta A amap x xmap y ymap hymap).symm
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact gerR_eq_tensorGer alpha x xmap y ymap A amap hamap
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (gemmR_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap _).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact gemvNewC_eq_tensorGemvNew conjA alpha A amap x xmap _
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (gemmNew_eq alpha A amap B bmap _).trans ((gemmNewR_eq_tensorGemmNew alpha A amap B bmap).trans
      (TensorRingOps.tensorGemmNew_conj_eq hstar conjA conjB alpha A amap B bmap).symm)

end

section

open NumLean.KernelLang.Ops.Internal NumLean.KernelLang.Internal

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the structure**, as the class states them, for a real scalar with
`LawfulRoundingROps` where adding a zero is exact. -/
theorem chunkRing_lawfulRounding (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ chunkRing :=
  letI : TensorRingOps Rs R := chunkRing
  { tensorSum_error_le := fun xs xmap => sumC_error_le h0 xs xmap _
    tensorDot_error_le := fun xs xmap ys ymap => dotC_error_le h0 xs xmap ys ymap _
    tensorScal_error_le := fun a xs xmap hxmap i => scalR_error_le a xs xmap hxmap i
    tensorMul_error_le := fun xs xmap ys ymap hymap i => mulR_error_le xs xmap ys ymap hymap i
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => axpyR_error_le a xs xmap ys ymap hymap i
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst _ i => axpySelfR_error_le a data srcMap dstMap hdst i
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j =>
      gerR_error_le alpha x xmap y ymap A amap hamap i j
    tensorGemv_error_le := fun _ alpha beta A amap x xmap y ymap hymap i =>
      gemvC_error_le h0 alpha beta A amap x xmap y ymap hymap _ i
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap b i j =>
      gemmR_error_le alpha beta A amap B bmap C cmap hcmap _ b i j
    tensorGemvNew_error_le := fun _ alpha A amap x xmap i => gemvNewC_error_le h0 alpha A amap x xmap _ i
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap b i j => gemmNew_error_le alpha A amap B bmap _ b i j }

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- `Host.tensorRingOps L` with `tensorSum`, `tensorDot`, `tensorGemv` and `tensorGemvNew` by the compiled
reductions in the order of the host, over the codes `C`. -/
@[instance_reducible] def hostChunkRing (L : Host.LibCodes R) (C : Host.ChunkCodes R) : TensorRingOps Rs R where
  tensorSum xs xmap := (Host.Ops.sumC C xs xmap (zeros 1))[(0 : Fin 1)]
  tensorAxpy a xs xmap ys ymap hymap := Host.Ops.axpyR L a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Host.Ops.axpySelfR L a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Host.Ops.scalR L a xs xmap hxmap
  tensorDot xs xmap ys ymap := (Host.Ops.dotC C xs xmap ys ymap (zeros 1))[(0 : Fin 1)]
  tensorMul xs xmap ys ymap hymap := Host.Ops.mulR L xs xmap ys ymap hymap
  tensorGemv _ alpha beta A amap x xmap y ymap hymap :=
    Host.Ops.gemvC L C alpha beta A amap x xmap y ymap hymap (zeros _)
  tensorGer alpha x xmap y ymap A amap hamap := Host.Ops.gerR L alpha x xmap y ymap A amap hamap
  tensorGemm _ _ alpha beta A amap B bmap Cm cmap hcmap :=
    Host.Ops.gemmR L alpha beta A amap B bmap Cm cmap hcmap (zeros _)
  tensorGemvNew _ alpha A amap x xmap := Host.Ops.gemvNewC L C alpha A amap x xmap (zeros _)
  tensorGemmNew _ _ alpha A amap B bmap := Host.Ops.gemmNew L alpha A amap B bmap (zeros _)

/-- **The compiled structure is the structure**, for any codes and through any instance of `KernelOps R`. -/
theorem hostChunkRing_eq [ops : KernelOps R] (L : Host.LibCodes R) (C : Host.ChunkCodes R) :
    (hostChunkRing L C : TensorRingOps Rs R) = chunkRing := by
  simp only [hostChunkRing, chunkRing, Host.Ops.Lemmas.sumC_eq, Host.Ops.Lemmas.dotC_eq, Host.Ops.Lemmas.axpyR_eq,
    Host.Ops.Lemmas.axpySelfR_eq, Host.Ops.Lemmas.scalR_eq, Host.Ops.Lemmas.mulR_eq, Host.Ops.Lemmas.gemvC_eq,
    Host.Ops.Lemmas.gerR_eq, Host.Ops.Lemmas.gemmR_eq, Host.Ops.Lemmas.gemvNewC_eq, Host.Ops.Lemmas.gemmNew_eq]

end

/-- **The rounding laws of the compiled structure on `Float32`.** -/
theorem hostChunkRing_lawfulRounding32 :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ (hostChunkRing Host.codes32 Host.chunkCodes32) :=
  hostChunkRing_eq (ops := instKernelOpsDefault) Host.codes32 Host.chunkCodes32 ▸
    chunkRing_lawfulRounding (KernelLang.Lemmas.addZeroExact_of_ieeeBinary)

/-- **The rounding laws of the compiled structure on `Float64`.** -/
theorem hostChunkRing_lawfulRounding64 :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ (hostChunkRing Host.codes64 Host.chunkCodes64) :=
  hostChunkRing_eq (ops := instKernelOpsDefault) Host.codes64 Host.chunkCodes64 ▸
    chunkRing_lawfulRounding (KernelLang.Lemmas.addZeroExact_of_ieeeBinary)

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
info: 'NumLean.Tests.KernelLang.RingReduceChunk.chunkRing_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms chunkRing_real_eq

/--
info: 'NumLean.Tests.KernelLang.RingReduceChunk.chunkRing_lawfulRounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms chunkRing_lawfulRounding

/--
info: 'NumLean.Tests.KernelLang.RingReduceChunk.hostChunkRing_lawfulRounding32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hostChunkRing_lawfulRounding32

/--
info: 'NumLean.Tests.KernelLang.RingReduceChunk.hostChunkRing_lawfulRounding64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hostChunkRing_lawfulRounding64

end NumLean.Tests.KernelLang.RingReduceChunk
