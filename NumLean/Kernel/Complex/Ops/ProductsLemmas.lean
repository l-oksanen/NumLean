/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range.HTupleLemmas
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec

/-!
# Complex products and reductions through NumLean's layouts: what they compute

The theorems about the operations of `Complex/Ops/Products.lean`, stated with the specifications on the complex
scalar of that file (`Ops.cgemvEntry`, `Ops.cgemmEntry`, `Ops.cdotSpec`, `Ops.csumSpec`). They are proved in
`Complex/Internal/Products.lean` and `Complex/Internal/ProductsSpec.lean`:

In the namespace `Cx.Lemmas`:

* `getElem_gather`, `read_gather`: the entries of a gathered layout; `atLayout_eq_fin`: the entry a layout sends
  an index to; `getElem_outer`: the entries of the outer product.

In the namespace `Ops.Lemmas`, **in every model** (for every complex scalar that computes on pairs, floats
included):

* `getElem_cupdRow`, `getElem_cscatterOpt`: every entry of an update from a row-major operand;
* `getElem_caxpySelf`, `toVector_caxpySelf`, `caxpySelf_eq_tensorAxpySelf`: `caxpySelf` in the form of
  NumLean's `getElem_tensorAxpySelf`, as the `Vector` specification, and as NumLean's method for a lawful
  instance;
* `getElem_cger`, `toVector_cger`, `cger_eq_tensorGer`: the same for `cger`; `cgerByEntry_eq`: the launch
  over the entries of a matrix is `cger`;
* `getElem_cgemvNewPairs`, `getElem_cgemvNew`, `getElem_cgemv`: the entries of the matrix-vector product are
  `cgemvEntry` (`alpha` times the left fold of `op(A[amap (i, k)]) * x[xmap k]` over the columns in row-major
  order), plus `β * y[idx]` for `beta = some β`;
* `getElem_cgemmNewPairs`, `getElem_cgemmNew`, `getElem_cgemm`: the entries of the batched product are
  `cgemmEntry`;
* `cdot_eq_spec`, `csum_eq_spec`: the reductions are the left folds `cdotSpec`, `csumSpec`.

**The `Vector` specifications, in every model** (`Complex/Internal/ProductsSpec.lean`; these are the laws of
`LawfulTensorRingOps`, collected in `Cx.Lemmas.lawfulTensorRingOps`, `Complex/TensorRingOpsLemmas.lean`):

* `toVector_cgemv`, `toVector_cgemvNew`, `toVector_cgemm`, `toVector_cgemmNew`: the products compute
  `Vector.tensorGemv`, `tensorGemvNew`, `tensorGemm`, `tensorGemmNew`;
* `cdot_eq_vector_tensorDot`, `csum_eq_vector_tensorSum`: the reductions compute `Vector.tensorDot`,
  `Vector.tensorSum`. They are proved from the specifications as folds over the entries of NumLean's ranges (the
  entries of `0...ns` are in row-major order, so a left fold over them is the left fold over the row-major
  positions: `FinHTuple.Lemmas.foldl_entries_eq_fin_foldl`, `Loop/Range/HTupleLemmas.lean`).

**Over `ℂ`** (the exact model; the storages are any with `PairStorage ℝ ℂ Rs Ks`, the instance is `Array`):

* `cgemvEntry_eq_sum`, `cgemmEntry_eq_sum`: the specifications are the sums;
* `cgemvNew_eq_tensorGemvNew`, `cgemv_eq_tensorGemv`, `cgemmNew_eq_tensorGemmNew`, `cgemm_eq_tensorGemm`,
  `cdot_eq_tensorDot`, `csum_eq_tensorSum`: **the operations are NumLean's `TensorRingOps` methods**, for
  layouts of any rank, every conjugation flag, any batch, and `beta` given or not.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R] [ComplexPairArith R K]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

open Classical in
/-- **`cgemv` computes the `Vector` specification of `tensorGemv`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.toVector_tensorGemv` of an instance whose `tensorGemv` is
`cgemv`. -/
theorem toVector_cgemv {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    (cgemv conjA alpha beta A amap x xmap y ymap hy).toVector
      = Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap hy :=
  Internal.toVector_cgemv conjA alpha beta A amap x xmap y ymap hy

/-- **`cgemvNew` computes the `Vector` specification of `tensorGemvNew`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_cgemvNew {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    (cgemvNew conjA alpha A amap x xmap).toVector
      = Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap :=
  Internal.toVector_cgemvNew conjA alpha A amap x xmap

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

open Classical in
/-- **`cgemm` computes the `Vector` specification of `tensorGemm`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.toVector_tensorGemm` of an instance whose `tensorGemm` is
`cgemm`. -/
theorem toVector_cgemm {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    (cgemm conjA conjB alpha beta A amap B bmap C cmap hc).toVector
      = Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector cmap hc :=
  Internal.toVector_cgemm conjA conjB alpha beta A amap B bmap C cmap hc

/-- **`cgemmNew` computes the `Vector` specification of `tensorGemmNew`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_cgemmNew {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    (cgemmNew conjA conjB alpha A amap B bmap).toVector
      = Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap :=
  Internal.toVector_cgemmNew conjA conjB alpha A amap B bmap

end Gemm

section Reduce

variable {q : Rank} {shape : Shape q}

/-- **`cdot` computes the `Vector` specification of `tensorDot`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.tensorDot_eq_vector_tensorDot` of an instance whose
`tensorDot` is `cdot`. -/
theorem cdot_eq_vector_tensorDot {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    cdot xs xmap ys ymap = Vector.tensorDot xs.toVector xmap ys.toVector ymap :=
  Internal.cdot_eq_vector_tensorDot xs xmap ys ymap

/-- **`csum` computes the `Vector` specification of `tensorSum`**, for every complex scalar that computes on
pairs, floats included. -/
theorem csum_eq_vector_tensorSum {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csum xs xmap = Vector.tensorSum xs.toVector xmap :=
  Internal.csum_eq_vector_tensorSum xs xmap

end Reduce

end NumLean.KernelLang.Ops.Lemmas

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

open Cx.Lemmas

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- The entry of a gathered layout read at the row-major position of an index: the entry of the layout there. -/
theorem read_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (t : FinHTuple shape) :
    (AnyBuf.ofTensorArr (Cx.gather P xmap)).view.read (((IndexType.toFin t).val : Nat) : Int)
      = P.atLayout xmap t :=
  Internal.read_gather P xmap t

end Pairs

end Cx.Lemmas

namespace Ops.Lemmas

open Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Update

variable {q : Rank} {shape : Shape q}

variable [KernelOps R]

section Arith

variable [ComplexPairArith R K]

/-- **`caxpySelf` is NumLean's `tensorAxpySelf`**, for every complex scalar that computes on pairs. -/
theorem caxpySelf_eq_tensorAxpySelf [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] {n : Nat} (a : K)
    (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    caxpySelf a data srcMap dstMap hd = TensorRingOps.tensorAxpySelf (Ks := Ks) a data srcMap dstMap hd h :=
  Internal.caxpySelf_eq_tensorAxpySelf a data srcMap dstMap hd h

end Arith

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

/-- **`cger` is NumLean's `tensorGer`**, for every complex scalar that computes on pairs. -/
theorem cger_eq_tensorGer [ComplexPairArith R K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn))
    (ymap : Layout cols h(yn)) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) :
    cger alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Ks) alpha x xmap y ymap A amap ha :=
  Internal.cger_eq_tensorGer alpha x xmap y ymap A amap ha

/-- **`cgerByEntry` is `cger`**, in every model: for a matrix the one launch of `cgerS` over the entries stores
what the gathers, the outer product and the update store, entry by entry. -/
theorem cgerByEntry_eq {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) :
    cgerByEntry alpha x xmap y ymap A amap ha = cger alpha x xmap y ymap A amap ha :=
  Internal.cgerByEntry_eq alpha x xmap y ymap A amap ha

end Ger

section Reduce

variable {q : Rank} {shape : Shape q} [KernelOps R] [ComplexPairArith R K]

/-- **`cdot` computes its specification, in every model**: the left fold from `0` of
`star xs[xmap t] * ys[ymap t]` over the indices in row-major order. -/
theorem cdot_eq_spec {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : cdot xs xmap ys ymap = cdotSpec xs xmap ys ymap :=
  Internal.cdot_eq_spec xs xmap ys ymap

/-- **`csum` computes its specification, in every model**: the left fold from `0` of `xs[xmap t]` over the
indices in row-major order. -/
theorem csum_eq_spec {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csum xs xmap = csumSpec xs xmap :=
  Internal.csum_eq_spec xs xmap

end Reduce

section Exact

variable {Rs Ks : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [HasDefaultFlatRepr ℂ Ks] [ArrayType Ks ℂ] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ]
  [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

omit [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ] [SmallTensorOps ℝ Rt]
  [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] in
/-- Over `ℂ` the specification of an entry of the matrix-vector product is the sum over the columns. -/
theorem cgemvEntry_eq_sum {an xn : Nat} (conjA : Bool) (alpha : ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor ℂ (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) :
    cgemvEntry conjA alpha A amap x xmap i
      = alpha * ∑ j : FinHTuple cols, starIf conjA (A.atLayout amap (i.prod j)) * x.atLayout xmap j :=
  Internal.cgemvEntry_eq_sum conjA alpha A amap x xmap i

/-- **Over `ℂ`, `cgemvNew` is NumLean's `tensorGemvNew`**, for layouts over groups of axes of any rank and
either conjugation flag. -/
theorem cgemvNew_eq_tensorGemvNew {an xn : Nat} (conjA : Bool) (alpha : ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor ℂ (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNew conjA alpha A amap x xmap = TensorRingOps.tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap :=
  Internal.cgemvNew_eq_tensorGemvNew conjA alpha A amap x xmap

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

omit [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ] [SmallTensorOps ℝ Rt]
  [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] in
/-- Over `ℂ` the specification of an entry of the batched product is the sum over `k`. -/
theorem cgemmEntry_eq_sum {an bn : Nat} (conjA conjB : Bool) (alpha : ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor ℂ (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    cgemmEntry conjA conjB alpha A amap B bmap b i j
      = alpha * ∑ k : FinHTuple ks, starIf conjA (A.atLayout amap (b.prod (i.prod k)))
          * starIf conjB (B.atLayout bmap (b.prod (k.prod j))) :=
  Internal.cgemmEntry_eq_sum conjA conjB alpha A amap B bmap b i j

/-- **Over `ℂ`, `cgemmNew` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank, any
batch and every pair of conjugation flags. -/
theorem cgemmNew_eq_tensorGemmNew {an bn : Nat} (conjA conjB : Bool) (alpha : ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor ℂ (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNew conjA conjB alpha A amap B bmap
      = TensorRingOps.tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap :=
  Internal.cgemmNew_eq_tensorGemmNew conjA conjB alpha A amap B bmap

end Gemm

end Exact

end Ops.Lemmas

end NumLean.KernelLang

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [ROps R] [HasDefaultFlatRepr R Rs] in
/-- The entry of a tensor at the image of an index under a layout, with a `Fin` position. -/
theorem atLayout_eq_fin {X : Type} {nX : Nat} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX] {n : Nat}
    {q : Rank} {shape : Shape q} (xs : Tensor X (Fin n)) (m : Layout shape h(n)) (t : FinHTuple shape) :
    xs.atLayout m t
      = xs[(⟨(m.eval t.val).toScalar, FinHTupleMap.Lemmas.eval_toScalar_lt m _ t.isLt⟩ : Fin n)] :=
  Internal.atLayout_eq_fin xs m t

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- **The entries of a gathered layout**: the entry `e` is the entry of `P` the layout sends the index
`fromFin e` to. In every model, for a layout of any shape. -/
theorem getElem_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (e : Fin shape.numel) :
    (Cx.gather P xmap)[e] = P.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) e) :=
  Internal.getElem_gather P xmap e

/-- **The entries of the outer product**: the entry `g` is `(alpha * u[g / J]) * v[g % J]`. -/
theorem getElem_outer {I J : Nat} (alpha : SmallTensor R h(2)) (u : Tensor (SmallTensor R h(2)) (Fin I))
    (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) (g : Fin N) :
    (Cx.outer alpha u v N)[g]
      = Cx.mul (Cx.mul alpha ((AnyBuf.ofTensorArr u).view.read ((g.val / J : Nat) : Int)))
          ((AnyBuf.ofTensorArr v).view.read ((g.val % J : Nat) : Int)) :=
  Internal.getElem_outer alpha u v N g

end Pairs

end Cx.Lemmas

namespace Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Update

variable {q : Rank} {shape : Shape q}

variable [KernelOps R]

open Classical in
/-- **Every entry of `cupdRow`**: inside the range of the destination layout the complex scalar of the update on
pairs with the entry of the row-major operand at the index `t` that goes to `idx`; outside it `ys[idx]`. In every
model. -/
theorem getElem_cupdRow (op : Cx.Op) (hop : op.usesX = true) {m : Nat} (a : K)
    (P : Tensor (SmallTensor R h(2)) (Fin shape.numel)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (cupdRow op a P ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      Cx.ofPair (op.eval (Cx.toPair a) (Cx.toPair ys[idx]) P[IndexType.toFin (ymap.rangeNatInv idx hi)])
    else
      ys[idx] :=
  Internal.getElem_cupdRow op hop a P ys ymap hymap idx hidx

open Classical in
/-- **Every entry of `cscatterOpt`**: inside the range of the destination layout the entry of the row-major
operand (`beta = none`), or that entry plus `β` times the old entry (`beta = some β`), as the complex scalar of
the arithmetic on pairs; outside it `ys[idx]`. In every model. -/
theorem getElem_cscatterOpt {m : Nat} (beta : Option K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (cscatterOpt beta P ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      match beta with
      | none => Cx.ofPair P[IndexType.toFin (ymap.rangeNatInv idx hi)]
      | some β => Cx.ofPair (Cx.muladd P[IndexType.toFin (ymap.rangeNatInv idx hi)] (Cx.toPair β)
          (Cx.toPair ys[idx]))
    else
      ys[idx] :=
  Internal.getElem_cscatterOpt beta P ys ymap hymap idx hidx

section Arith

variable [ComplexPairArith R K]

open Classical in
/-- **Every entry of `caxpySelf`, in the form of NumLean's `getElem_tensorAxpySelf`.** -/
theorem getElem_caxpySelf {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (idx : Nat) (hidx : idx < n) :
    (caxpySelf a data srcMap dstMap hd)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx] + a * data.atLayout srcMap (dstMap.rangeNatInv idx hi)
    else
      data[idx] :=
  Internal.getElem_caxpySelf a data srcMap dstMap hd idx hidx

/-- **`caxpySelf` computes the `Vector` specification of `tensorAxpySelf`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_caxpySelf {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (caxpySelf a data srcMap dstMap hd).toVector
      = Vector.tensorAxpySelf a data.toVector srcMap dstMap hd h :=
  Internal.toVector_caxpySelf a data srcMap dstMap hd h

end Arith

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

open Classical in
/-- **Every entry of `cger`, in the form of NumLean's `getElem_tensorGer`**: inside the range of the layout of
`A`, `A[idx] + alpha * x[xmap i] * y[ymap j]` for the index `(i, j)` that goes to `idx`; outside it `A[idx]`. For
every complex scalar that computes on pairs. -/
theorem getElem_cger [ComplexPairArith R K] {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (cger alpha x xmap y ymap A amap ha)[idx]
    =
    if h : idx ∈ amap.rangeNat then
      A[idx] + alpha * x.atLayout xmap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1
        * y.atLayout ymap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2
    else
      A[idx] :=
  Internal.getElem_cger alpha x xmap y ymap A amap ha idx hidx

/-- **`cger` computes the `Vector` specification of `tensorGer`**, for every complex scalar that computes on
pairs, floats included. -/
theorem toVector_cger [ComplexPairArith R K] {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    (cger alpha x xmap y ymap A amap ha).toVector
      = Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap ha :=
  Internal.toVector_cger alpha x xmap y ymap A amap ha

end Ger

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R] [ComplexPairArith R K]

/-- The entries of the fresh matrix-vector product, on pairs. -/
theorem getElem_cgemvNewPairs {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) :
    (cgemvNewPairs (R := R) conjA alpha A amap x xmap)[IndexType.toFin i]
      = Cx.toPair (cgemvEntry conjA alpha A amap x xmap i) :=
  Internal.getElem_cgemvNewPairs conjA alpha A amap x xmap i

/-- **The entries of `cgemvNew`, in every model**: the entry at the row-major position of the row `i` is
`cgemvEntry`, `alpha` times the left fold of `op(A[amap (i, k)]) * x[xmap k]` over the columns. -/
theorem getElem_cgemvNew {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) :
    (cgemvNew conjA alpha A amap x xmap)[IndexType.toFin i] = cgemvEntry conjA alpha A amap x xmap i :=
  Internal.getElem_cgemvNew conjA alpha A amap x xmap i

open Classical in
/-- **Every entry of `cgemv`, in every model**: inside the range of the layout of `y` the entry `cgemvEntry` of
the product for the row that goes to `idx`, plus `β * y[idx]` when `beta = some β`; outside it `y[idx]`. -/
theorem getElem_cgemv {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (cgemv conjA alpha beta A amap x xmap y ymap hy)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      match beta with
      | some β => cgemvEntry conjA alpha A amap x xmap (ymap.rangeNatInv idx h) + β * y[idx]
      | none => cgemvEntry conjA alpha A amap x xmap (ymap.rangeNatInv idx h)
    else
      y[idx] :=
  Internal.getElem_cgemv conjA alpha beta A amap x xmap y ymap hy idx hidx

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk} [KernelOps R]
  [ComplexPairArith R K]

/-- The entries of the fresh batched product, on pairs. -/
theorem getElem_cgemmNewPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tb : FinHTuple bs) (ti : FinHTuple is) (tj : FinHTuple js) :
    (cgemmNewPairs (R := R) conjA conjB alpha A amap B bmap)[IndexType.toFin (tb.prod (ti.prod tj))]
      = Cx.toPair (cgemmEntry conjA conjB alpha A amap B bmap tb ti tj) :=
  Internal.getElem_cgemmNewPairs conjA conjB alpha A amap B bmap tb ti tj

/-- **The entries of `cgemmNew`, in every model**: the entry at the row-major position of `(b, i, j)` is
`cgemmEntry`, `alpha` times the left fold of `op(A[amap (b, i, k)]) * op(B[bmap (b, k, j)])` over `k`. -/
theorem getElem_cgemmNew {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tb : FinHTuple bs) (ti : FinHTuple is) (tj : FinHTuple js) :
    (cgemmNew conjA conjB alpha A amap B bmap)[IndexType.toFin (tb.prod (ti.prod tj))]
      = cgemmEntry conjA conjB alpha A amap B bmap tb ti tj :=
  Internal.getElem_cgemmNew conjA conjB alpha A amap B bmap tb ti tj

open Classical in
/-- **Every entry of `cgemm`, in every model**: inside the range of the layout of `C` the entry `cgemmEntry` of
the product for the index `(b, i, j)` that goes to `idx`, plus `β * C[idx]` when `beta = some β`; outside it
`C[idx]`. -/
theorem getElem_cgemm {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (cgemm conjA conjB alpha beta A amap B bmap C cmap hc)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      match beta with
      | some β =>
        cgemmEntry conjA conjB alpha A amap B bmap
            (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).1
            (FinHTuple.prodEquiv is js (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).2).1
            (FinHTuple.prodEquiv is js (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).2).2
          + β * C[idx]
      | none =>
        cgemmEntry conjA conjB alpha A amap B bmap
          (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).1
          (FinHTuple.prodEquiv is js (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).2).1
          (FinHTuple.prodEquiv is js (FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)).2).2
    else
      C[idx] :=
  Internal.getElem_cgemm conjA conjB alpha beta A amap B bmap C cmap hc idx hidx

end Gemm

section Exact

variable {Rs Ks : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [HasDefaultFlatRepr ℂ Ks] [ArrayType Ks ℂ] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ]
  [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

open Classical in
/-- **Over `ℂ`, `cgemv` is NumLean's `tensorGemv`**, for layouts of any rank, either conjugation flag, and
`beta` given or not. -/
theorem cgemv_eq_tensorGemv {an xn yn : Nat} (conjA : Bool) (alpha : ℂ) (beta : Option ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor ℂ (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor ℂ (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    cgemv conjA alpha beta A amap x xmap y ymap hy
      = TensorRingOps.tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hy :=
  Internal.cgemv_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hy

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

open Classical in
/-- **Over `ℂ`, `cgemm` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch,
every pair of conjugation flags, and `beta` given or not. -/
theorem cgemm_eq_tensorGemm {an bn cn : Nat} (conjA conjB : Bool) (alpha : ℂ) (beta : Option ℂ)
    (A : Tensor ℂ (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor ℂ (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor ℂ (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    cgemm conjA conjB alpha beta A amap B bmap C cmap hc
      = TensorRingOps.tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hc :=
  Internal.cgemm_eq_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc

end Gemm

section Reduce

variable {q : Rank} {shape : Shape q}

/-- **Over `ℂ`, `cdot` is NumLean's `tensorDot`** (the sesquilinear dot product: the first argument is
conjugated), for layouts of any shape. -/
theorem cdot_eq_tensorDot {n m : Nat} (xs : Tensor ℂ (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor ℂ (Fin m))
    (ymap : Layout shape h(m)) :
    cdot xs xmap ys ymap = TensorRingOps.tensorDot (Ks := Ks) xs xmap ys ymap :=
  Internal.cdot_eq_tensorDot xs xmap ys ymap

/-- **Over `ℂ`, `csum` is NumLean's `tensorSum`**, for a layout of any shape. -/
theorem csum_eq_tensorSum {n : Nat} (xs : Tensor ℂ (Fin n)) (xmap : Layout shape h(n)) :
    csum xs xmap = TensorRingOps.tensorSum (Ks := Ks) xs xmap :=
  Internal.csum_eq_tensorSum xs xmap

end Reduce

end Exact

end Ops.Lemmas

end NumLean.KernelLang
