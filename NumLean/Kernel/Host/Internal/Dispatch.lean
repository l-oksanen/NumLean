/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Dispatch
public import NumLean.Rounding.Interface

/-!
# The dispatch of the host: the proof of the rounding laws of a dispatch

The proof of `Host.Lemmas.lawfulRoundingTensorRingOpsDispatch` (`Host/DispatchLemmas.lean`): every field of
`LawfulRoundingTensorRingOps` for `Host.tensorRingOpsDispatch ch small big`, by cases on the decision of the
method.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [ToReal R]

/-- **A dispatch between two structures that satisfy the rounding laws satisfies them**, for any decisions:
every call runs the method of one of the two on its own arguments, and the laws are stated call by call. -/
theorem Internal.lawfulRoundingTensorRingOpsDispatch (ch : Choice) {small big : TensorRingOps Rs R}
    (hs : @LawfulRoundingTensorRingOps Rs R _ _ _ _ small) (hb : @LawfulRoundingTensorRingOps Rs R _ _ _ _ big) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsDispatch ch small big) :=
  @LawfulRoundingTensorRingOps.mk Rs R _ _ _ _ (tensorRingOpsDispatch ch small big)
    (fun {_ _ shape} xs xmap => by
      have e : (tensorRingOpsDispatch ch small big).tensorSum xs xmap
          = if ch.sum xmap then small.tensorSum xs xmap else big.tensorSum xs xmap := rfl
      rw [e]
      split
      · exact hs.tensorSum_error_le xs xmap
      · exact hb.tensorSum_error_le xs xmap)
    (fun {_ _ _ shape} xs xmap ys ymap => by
      have e : (tensorRingOpsDispatch ch small big).tensorDot xs xmap ys ymap
          = if ch.dot xmap ymap then small.tensorDot xs xmap ys ymap else big.tensorDot xs xmap ys ymap := rfl
      rw [e]
      split
      · exact hs.tensorDot_error_le xs xmap ys ymap
      · exact hb.tensorDot_error_le xs xmap ys ymap)
    (fun {_ _ shape} a xs xmap hxmap i => by
      have e : (tensorRingOpsDispatch ch small big).tensorScal a xs xmap hxmap
          = if ch.scal xmap then small.tensorScal a xs xmap hxmap else big.tensorScal a xs xmap hxmap := rfl
      rw [e]
      split
      · exact hs.tensorScal_error_le a xs xmap hxmap i
      · exact hb.tensorScal_error_le a xs xmap hxmap i)
    (fun {_ _ _ shape} xs xmap ys ymap hymap i => by
      have e : (tensorRingOpsDispatch ch small big).tensorMul xs xmap ys ymap hymap
          = if ch.mul xmap ymap then small.tensorMul xs xmap ys ymap hymap else big.tensorMul xs xmap ys ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorMul_error_le xs xmap ys ymap hymap i
      · exact hb.tensorMul_error_le xs xmap ys ymap hymap i)
    (fun {_ _ _ shape} a xs xmap ys ymap hymap i => by
      have e : (tensorRingOpsDispatch ch small big).tensorAxpy a xs xmap ys ymap hymap
          = if ch.axpy xmap ymap then small.tensorAxpy a xs xmap ys ymap hymap else big.tensorAxpy a xs xmap ys ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorAxpy_error_le a xs xmap ys ymap hymap i
      · exact hb.tensorAxpy_error_le a xs xmap ys ymap hymap i)
    (fun {_ _ shape} a data srcMap dstMap hdst h i => by
      have e : (tensorRingOpsDispatch ch small big).tensorAxpySelf a data srcMap dstMap hdst h
          = if ch.axpySelf srcMap dstMap then small.tensorAxpySelf a data srcMap dstMap hdst h else big.tensorAxpySelf a data srcMap dstMap hdst h := rfl
      rw [e]
      split
      · exact hs.tensorAxpySelf_error_le a data srcMap dstMap hdst h i
      · exact hb.tensorAxpySelf_error_le a data srcMap dstMap hdst h i)
    (fun {_ _ _ _ _ rows cols} alpha x xmap y ymap A amap hamap i j => by
      have e : (tensorRingOpsDispatch ch small big).tensorGer alpha x xmap y ymap A amap hamap
          = if ch.ger xmap ymap amap then small.tensorGer alpha x xmap y ymap A amap hamap else big.tensorGer alpha x xmap y ymap A amap hamap := rfl
      rw [e]
      split
      · exact hs.tensorGer_error_le alpha x xmap y ymap A amap hamap i j
      · exact hb.tensorGer_error_le alpha x xmap y ymap A amap hamap i j)
    (fun {_ _ _ _ _ rows cols} conjA alpha beta A amap x xmap y ymap hymap i => by
      have e : (tensorRingOpsDispatch ch small big).tensorGemv conjA alpha beta A amap x xmap y ymap hymap
          = if ch.gemv amap xmap ymap then small.tensorGemv conjA alpha beta A amap x xmap y ymap hymap else big.tensorGemv conjA alpha beta A amap x xmap y ymap hymap := rfl
      rw [e]
      split
      · exact hs.tensorGemv_error_le conjA alpha beta A amap x xmap y ymap hymap i
      · exact hb.tensorGemv_error_le conjA alpha beta A amap x xmap y ymap hymap i)
    (fun {_ _ _ _ _ _ _ bs is js ks} conjA conjB alpha beta A amap B bmap C cmap hcmap b i j => by
      have e : (tensorRingOpsDispatch ch small big).tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
          = if ch.gemm amap bmap cmap then small.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap else big.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap := rfl
      rw [e]
      split
      · exact hs.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j
      · exact hb.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j)
    (fun {_ _ _ _ rows cols} conjA alpha A amap x xmap i => by
      have e : (tensorRingOpsDispatch ch small big).tensorGemvNew conjA alpha A amap x xmap
          = if ch.gemvNew amap xmap then small.tensorGemvNew conjA alpha A amap x xmap else big.tensorGemvNew conjA alpha A amap x xmap := rfl
      rw [e]
      split
      · exact hs.tensorGemvNew_error_le conjA alpha A amap x xmap i
      · exact hb.tensorGemvNew_error_le conjA alpha A amap x xmap i)
    (fun {_ _ _ _ _ _ bs is js ks} conjA conjB alpha A amap B bmap b i j => by
      have e : (tensorRingOpsDispatch ch small big).tensorGemmNew conjA conjB alpha A amap B bmap
          = if ch.gemmNew amap bmap then small.tensorGemmNew conjA conjB alpha A amap B bmap else big.tensorGemmNew conjA conjB alpha A amap B bmap := rfl
      rw [e]
      split
      · exact hs.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j
      · exact hb.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j)

end NumLean.KernelLang.Host
