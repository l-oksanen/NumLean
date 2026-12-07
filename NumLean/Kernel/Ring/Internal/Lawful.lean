/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# Two lawful `TensorRingOps` are equal; the generic instance is lawful on every storage

The facts about NumLean's interface that the complex structures of `Complex/TensorRingOps.lean` and
`Host/Complex/Ring.lean` are proved equal to the generic instance with (`Complex/Internal/TensorRingOps.lean`,
`Host/Complex/RingLemmas.lean`); they mention no kernel.

* `TensorRingOps.Internal.eq_of_lawful`: two structures `TensorRingOps Ks K` that both satisfy
  `LawfulTensorRingOps` are equal (each method is its `Vector` specification, and `Tensor.toVector` is
  injective);
* `TensorRingOps.Internal.lawfulOfArrayType`: NumLean's generic instance `instTensorRingOpsOfArrayType` satisfies
  `LawfulTensorRingOps` on every storage, also on the packed buffers of floats, where it is not registered as an
  instance (`Interface/Host/Internal/TensorAlgebra.lean` registers it at `Array` only).

Both are statements about `NumLean/Interface/`; they are here, below `Complex/` and `Host/`, because the kernel
structures are where they are used.
-/

@[expose] public section

namespace NumLean.TensorRingOps.Internal

open NumLean.Tensor

variable {Ks K : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- **Two lawful `TensorRingOps` are equal**: each method of both is its `Vector` specification. -/
theorem eq_of_lawful (a b : TensorRingOps Ks K) (ha : @LawfulTensorRingOps Ks K _ _ _ _ a)
    (hb : @LawfulTensorRingOps Ks K _ _ _ _ b) : a = b := by
  refine TensorRingOps.Lemmas.ext a b ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact (ha.tensorSum_eq_vector_tensorSum xs xmap).trans (hb.tensorSum_eq_vector_tensorSum xs xmap).symm
  · funext r m n shape a' xs xmap ys ymap hymap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorAxpy a' xs xmap ys ymap hymap).trans (hb.toVector_tensorAxpy a' xs xmap ys ymap hymap).symm)
  · funext r n shape a' data srcMap dstMap hdst h
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorAxpySelf a' data srcMap dstMap hdst h).trans
        (hb.toVector_tensorAxpySelf a' data srcMap dstMap hdst h).symm)
  · funext r n shape a' xs xmap hxmap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorScal a' xs xmap hxmap).trans (hb.toVector_tensorScal a' xs xmap hxmap).symm)
  · funext r m n shape xs xmap ys ymap
    exact (ha.tensorDot_eq_vector_tensorDot xs xmap ys ymap).trans
      (hb.tensorDot_eq_vector_tensorDot xs xmap ys ymap).symm
  · funext r m n shape xs xmap ys ymap hymap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorMul xs xmap ys ymap hymap).trans (hb.toVector_tensorMul xs xmap ys ymap hymap).symm)
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorGemv conjA alpha beta A amap x xmap y ymap hymap).trans
        (hb.toVector_tensorGemv conjA alpha beta A amap x xmap y ymap hymap).symm)
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorGer alpha x xmap y ymap A amap hamap).trans
        (hb.toVector_tensorGer alpha x xmap y ymap A amap hamap).symm)
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap).trans
        (hb.toVector_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap).symm)
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorGemvNew conjA alpha A amap x xmap).trans
        (hb.toVector_tensorGemvNew conjA alpha A amap x xmap).symm)
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact Tensor.Lemmas.toVector_injective
      ((ha.toVector_tensorGemmNew conjA conjB alpha A amap B bmap).trans
        (hb.toVector_tensorGemmNew conjA conjB alpha A amap B bmap).symm)

/-- **NumLean's generic `TensorRingOps` instance is lawful on every storage**: each of its loops computes its
`Vector` specification. -/
theorem lawfulOfArrayType :
    @LawfulTensorRingOps Ks K _ _ _ _ (instTensorRingOpsOfArrayType (Ks := Ks) (K := K)) :=
  letI : TensorRingOps Ks K := instTensorRingOpsOfArrayType
  { tensorSum_eq_vector_tensorSum := fun _ _ => ArrayType.tensorSum_eq_vector_tensorSum ..
    toVector_tensorAxpy := ArrayType.toVector_tensorAxpy
    toVector_tensorAxpySelf := ArrayType.toVector_tensorAxpySelf
    toVector_tensorScal := ArrayType.toVector_tensorScal
    tensorDot_eq_vector_tensorDot := ArrayType.tensorDot_eq_vector_tensorDot
    toVector_tensorMul := ArrayType.toVector_tensorMul
    toVector_tensorGemv := ArrayType.toVector_tensorGemv
    toVector_tensorGer := ArrayType.toVector_tensorGer
    toVector_tensorGemm := ArrayType.toVector_tensorGemm
    toVector_tensorGemvNew := ArrayType.toVector_tensorGemvNew
    toVector_tensorGemmNew := ArrayType.toVector_tensorGemmNew }

end NumLean.TensorRingOps.Internal
