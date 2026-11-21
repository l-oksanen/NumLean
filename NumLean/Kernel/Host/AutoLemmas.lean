module

public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.RingLemmas
public import NumLean.Rounding.Internal.Host

/-!
# The size-aware tensor algebra of the host: the laws

* `Host.Lemmas.tensorRingOpsDispatch_self`: a dispatch between a structure and itself is that structure;
* `Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`: **a dispatch between two structures that satisfy the
  rounding laws satisfies them**, for any thresholds (every call runs one of the two, on the arguments of the
  call);
* `Host.Lemmas.tensorRingOpsAuto_eq`: the dispatch over the compiled kernels is the dispatch over the model,
  through any instance of `KernelOps R`; `tensorRingOpsAuto32_eq`, `tensorRingOpsAuto64_eq`;
* `Host.Lemmas.tensorRingOpsAutoModel_real_eq`: **over `ℝ` the dispatch is every lawful `TensorRingOps`** whose
  storage has the generic instance lawful (the two branches are then the same function);
  `tensorRingOpsDispatch_real_eq` is the form for any two branches that are lawful;
* `Host.Lemmas.lawfulRoundingTensorRingOpsAutoModel`, `lawfulRoundingTensorRingOpsAuto`: the rounding laws of
  the dispatch over the model and over the compiled kernels, for a real scalar with `LawfulRoundingROps` where
  adding a zero is exact;
* **`Host.Lemmas.lawfulRoundingTensorRingOpsAuto32`, `lawfulRoundingTensorRingOpsAuto64`**: the rounding laws of
  `Host.tensorRingOpsAuto32` and `Host.tensorRingOpsAuto64`, for any thresholds in particular the measured ones.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Lemmas

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **A dispatch between a structure and itself is that structure.** -/
theorem tensorRingOpsDispatch_self (thr : Thresholds) (a : TensorRingOps Rs R) :
    tensorRingOpsDispatch thr a a = a := by
  refine TensorRingOps.Internal.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · funext
      exact ite_self _

/-- A dispatch between two equal structures is that structure. -/
theorem tensorRingOpsDispatch_eq_of_eq (thr : Thresholds) {small big a : TensorRingOps Rs R} (hs : small = a)
    (hb : big = a) : tensorRingOpsDispatch thr small big = a := by
  subst hs
  subst hb
  exact tensorRingOpsDispatch_self thr _

variable [ToReal R]

/-- **A dispatch between two structures that satisfy the rounding laws satisfies them**, for any thresholds:
every call runs the method of one of the two on its own arguments, and the laws are stated call by call. -/
theorem lawfulRoundingTensorRingOpsDispatch (thr : Thresholds) {small big : TensorRingOps Rs R}
    (hs : @LawfulRoundingTensorRingOps Rs R _ _ _ _ small) (hb : @LawfulRoundingTensorRingOps Rs R _ _ _ _ big) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsDispatch thr small big) :=
  @LawfulRoundingTensorRingOps.mk Rs R _ _ _ _ (tensorRingOpsDispatch thr small big)
    (fun {_ _ shape} xs xmap => by
      have e : (tensorRingOpsDispatch thr small big).tensorSum xs xmap
          = if work1 shape < thr.sum then small.tensorSum xs xmap else big.tensorSum xs xmap := rfl
      rw [e]
      split
      · exact hs.tensorSum_error_le xs xmap
      · exact hb.tensorSum_error_le xs xmap)
    (fun {_ _ _ shape} xs xmap ys ymap => by
      have e : (tensorRingOpsDispatch thr small big).tensorDot xs xmap ys ymap
          = if work1 shape < thr.dot then small.tensorDot xs xmap ys ymap else big.tensorDot xs xmap ys ymap := rfl
      rw [e]
      split
      · exact hs.tensorDot_error_le xs xmap ys ymap
      · exact hb.tensorDot_error_le xs xmap ys ymap)
    (fun {_ _ shape} a xs xmap hxmap i => by
      have e : (tensorRingOpsDispatch thr small big).tensorScal a xs xmap hxmap
          = if work1 shape < thr.scal then small.tensorScal a xs xmap hxmap else big.tensorScal a xs xmap hxmap := rfl
      rw [e]
      split
      · exact hs.tensorScal_error_le a xs xmap hxmap i
      · exact hb.tensorScal_error_le a xs xmap hxmap i)
    (fun {_ _ _ shape} xs xmap ys ymap hymap i => by
      have e : (tensorRingOpsDispatch thr small big).tensorMul xs xmap ys ymap hymap
          = if work1 shape < thr.mul then small.tensorMul xs xmap ys ymap hymap else big.tensorMul xs xmap ys ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorMul_error_le xs xmap ys ymap hymap i
      · exact hb.tensorMul_error_le xs xmap ys ymap hymap i)
    (fun {_ _ _ shape} a xs xmap ys ymap hymap i => by
      have e : (tensorRingOpsDispatch thr small big).tensorAxpy a xs xmap ys ymap hymap
          = if work1 shape < thr.axpy then small.tensorAxpy a xs xmap ys ymap hymap else big.tensorAxpy a xs xmap ys ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorAxpy_error_le a xs xmap ys ymap hymap i
      · exact hb.tensorAxpy_error_le a xs xmap ys ymap hymap i)
    (fun {_ _ shape} a data srcMap dstMap hdst h i => by
      have e : (tensorRingOpsDispatch thr small big).tensorAxpySelf a data srcMap dstMap hdst h
          = if work1 shape < thr.axpySelf then small.tensorAxpySelf a data srcMap dstMap hdst h else big.tensorAxpySelf a data srcMap dstMap hdst h := rfl
      rw [e]
      split
      · exact hs.tensorAxpySelf_error_le a data srcMap dstMap hdst h i
      · exact hb.tensorAxpySelf_error_le a data srcMap dstMap hdst h i)
    (fun {_ _ _ _ _ rows cols} alpha x xmap y ymap A amap hamap i j => by
      have e : (tensorRingOpsDispatch thr small big).tensorGer alpha x xmap y ymap A amap hamap
          = if work2 rows cols < thr.ger then small.tensorGer alpha x xmap y ymap A amap hamap else big.tensorGer alpha x xmap y ymap A amap hamap := rfl
      rw [e]
      split
      · exact hs.tensorGer_error_le alpha x xmap y ymap A amap hamap i j
      · exact hb.tensorGer_error_le alpha x xmap y ymap A amap hamap i j)
    (fun {_ _ _ _ _ rows cols} conjA alpha beta A amap x xmap y ymap hymap i => by
      have e : (tensorRingOpsDispatch thr small big).tensorGemv conjA alpha beta A amap x xmap y ymap hymap
          = if work2 rows cols < thr.gemv then small.tensorGemv conjA alpha beta A amap x xmap y ymap hymap else big.tensorGemv conjA alpha beta A amap x xmap y ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorGemv_error_le conjA alpha beta A amap x xmap y ymap hymap i
      · exact hb.tensorGemv_error_le conjA alpha beta A amap x xmap y ymap hymap i)
    (fun {_ _ _ _ _ _ _ bs is js ks} conjA conjB alpha beta A amap B bmap C cmap hcmap b i j => by
      have e : (tensorRingOpsDispatch thr small big).tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
          = if work4 bs is js ks < thr.gemm then small.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap else big.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap := rfl
      rw [e]
      split
      · exact hs.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j
      · exact hb.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j)
    (fun {_ _ _ _ rows cols} conjA alpha A amap x xmap i => by
      have e : (tensorRingOpsDispatch thr small big).tensorGemvNew conjA alpha A amap x xmap
          = if work2 rows cols < thr.gemvNew then small.tensorGemvNew conjA alpha A amap x xmap else big.tensorGemvNew conjA alpha A amap x xmap := rfl
      rw [e]
      split
      · exact hs.tensorGemvNew_error_le conjA alpha A amap x xmap i
      · exact hb.tensorGemvNew_error_le conjA alpha A amap x xmap i)
    (fun {_ _ _ _ _ _ bs is js ks} conjA conjB alpha A amap B bmap b i j => by
      have e : (tensorRingOpsDispatch thr small big).tensorGemmNew conjA conjB alpha A amap B bmap
          = if work4 bs is js ks < thr.gemmNew then small.tensorGemmNew conjA conjB alpha A amap B bmap else big.tensorGemmNew conjA conjB alpha A amap B bmap := rfl
      rw [e]
      split
      · exact hs.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j
      · exact hb.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j)

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The size-aware tensor algebra over the compiled kernels is the one over the model**, for any thresholds and
codes and through any instance of `KernelOps R`. -/
theorem tensorRingOpsAuto_eq [KernelOps R] [Direct R] (thr : Thresholds) (T : TileCodes R) (C : ChunkCodes R)
    (X : XCodes R) : (tensorRingOpsAuto thr T C X : TensorRingOps Rs R) = tensorRingOpsAutoModel thr := by
  unfold tensorRingOpsAuto tensorRingOpsAutoModel
  rw [tensorRingOps_eq]

variable [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the size-aware tensor algebra over the model**, for any thresholds, for a real scalar
with `LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOpsAutoModel [KernelOps R] (h0 : AddZeroExact R) (thr : Thresholds) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsAutoModel thr) :=
  lawfulRoundingTensorRingOpsDispatch thr ArrayType.lawfulRoundingTensorRingOps
    (lawfulRoundingTensorRingOpsModel h0)

/-- **The rounding laws of the size-aware tensor algebra of the host**, for any thresholds and codes:
`LawfulRoundingTensorRingOps Rs R` for `Host.tensorRingOpsAuto thr T C X`. -/
theorem lawfulRoundingTensorRingOpsAuto [Direct R] (h0 : AddZeroExact R) (thr : Thresholds) (T : TileCodes R)
    (C : ChunkCodes R) (X : XCodes R) : @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsAuto thr T C X) :=
  lawfulRoundingTensorRingOpsDispatch thr ArrayType.lawfulRoundingTensorRingOps
    (lawfulRoundingTensorRingOps h0 T C X)

end

/-- **`Host.tensorRingOpsAuto32` is the dispatch over the model on `Float32`**, for every `KernelOps Float32`. -/
theorem tensorRingOpsAuto32_eq (ops : KernelOps Float32) :
    tensorRingOpsAuto32 = @tensorRingOpsAutoModel Float32 (Buffer Float32) _ _ _ _ _ ops thresholds32 :=
  tensorRingOpsAuto_eq thresholds32 tiles32 chunkCodes32 xcodes32

/-- **`Host.tensorRingOpsAuto64` is the dispatch over the model on `Float64`**, for every `KernelOps Float64`. -/
theorem tensorRingOpsAuto64_eq (ops : KernelOps Float64) :
    tensorRingOpsAuto64 = @tensorRingOpsAutoModel Float64 (Buffer Float64) _ _ _ _ _ ops thresholds64 :=
  tensorRingOpsAuto_eq thresholds64 tiles64 chunkCodes64 xcodes64

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` a dispatch between two lawful structures is every lawful `TensorRingOps`**: a lawful structure is
determined by its laws, so the two branches are the same function. Here the branch for the big problems is the
model. -/
theorem tensorRingOpsDispatch_real_eq (thr : Thresholds) (small : TensorRingOps Rs ℝ)
    (hs : @LawfulTensorRingOps Rs ℝ _ _ _ _ small) [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    tensorRingOpsDispatch thr small tensorRingOpsModel = inst := by
  have e1 : (tensorRingOpsModel : TensorRingOps Rs ℝ) = inst := tensorRingOpsModel_real_eq
  have e2 : (tensorRingOpsModel : TensorRingOps Rs ℝ) = small :=
    @tensorRingOpsModel_real_eq Rs Rt _ _ _ _ small hs
  exact tensorRingOpsDispatch_eq_of_eq thr (e2.symm.trans e1) e1

/-- **Over `ℝ` the size-aware tensor algebra is every lawful `TensorRingOps`**, on a storage where the generic
instance is lawful (`Array ℝ`): nothing depends on the size class. -/
theorem tensorRingOpsAutoModel_real_eq (thr : Thresholds)
    (hg : @LawfulTensorRingOps Rs ℝ _ _ _ _ instTensorRingOpsOfArrayType) [inst : TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] : (tensorRingOpsAutoModel thr : TensorRingOps Rs ℝ) = inst :=
  tensorRingOpsDispatch_real_eq thr _ hg

end Real

/-- **The rounding laws of the size-aware tensor algebra of `Float32`.** -/
theorem lawfulRoundingTensorRingOpsAuto32 :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ tensorRingOpsAuto32 :=
  lawfulRoundingTensorRingOpsAuto KernelLang.Lemmas.addZeroExact_of_ieeeBinary thresholds32 tiles32 chunkCodes32 xcodes32

/-- **The rounding laws of the size-aware tensor algebra of `Float64`.** -/
theorem lawfulRoundingTensorRingOpsAuto64 :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ tensorRingOpsAuto64 :=
  lawfulRoundingTensorRingOpsAuto KernelLang.Lemmas.addZeroExact_of_ieeeBinary thresholds64 tiles64 chunkCodes64 xcodes64

end NumLean.KernelLang.Host.Lemmas
