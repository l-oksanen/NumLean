/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorAlgebra

/-!
# Entry lemmas of `TensorRingOps`

The entry-wise lemmas of the tensor algebra classes of `NumLean/Interface/TensorAlgebra.lean`:
`getElem_tensorAxpy`, `getElem_tensorAxpySelf`, `getElem_tensorScal`, `getElem_tensorMul`,
`getElem_tensorGer` and their `_id` forms, the conjugation and `New` lemmas
(`tensorGemv_conj_eq`, `tensorGemm_conj_eq`, `tensorGemvNew_eq_tensorGemv`, …), and, over a Mathlib
`CommRing`, `tensorSum_eq_sum`, `tensorDot_eq_sum`, `tensorDot_id_eq_sum` and
`getElem_tensorGemv`, `getElem_tensorGemm`, `getElem_tensorGemvNew`, `getElem_tensorGemmNew`.
`TensorRingOps.Lemmas.ext`: two structures with the same methods are equal.

The exact lemmas sum over the index type `FinHTuple shape`, not over `Fin shape.numel`:
`tensorSum_eq_sum` is `∑ i : FinHTuple shape, xs[xmap i]` and `tensorDot_eq_sum` is
`∑ i : FinHTuple shape, star xs[xmap i] * ys[ymap i]`. `getElem_tensorGemv` sums over `FinHTuple cols`,
with the output index read through `ymap.rangeNatInv idx h`; `getElem_tensorGemm` reads the output index
through `cmap.rangeNatInv idx h`, splits it into the batch and the entry `(i, j)` by `FinHTuple.prodEquiv`,
sums over `FinHTuple ks` and reads a flagged operand with `starIf`. The summing fields of the rounding
classes are stated the same way. Only the forms at the identity layout (`tensorDot_id_eq_sum`,
`tensorDot_id_error_le`) and the matrix forms against Mathlib's `*ᵥ`, `*` and `dotProduct` sum over
`Fin N`; `IndexType.sum_fromFin` and `FinHTuple.Lemmas.sum_entries_zeroRange` move between the forms. No statement
carries a `(by …)` bound proof: `get_tensor_elem_tactic` closes the bounds.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace TensorRingOps

open Classical IndexType

variable {Ks : Type} {K : Type} {r : Rank}

section RingOps

/-! Entry-wise lemmas: they only use the scalar operations, so `[RingOps K]` suffices. -/

variable [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

theorem val_toFin_finHTuple {rk : Rank} {shape : Shape rk} (i : FinHTuple shape) :
    ((toFin i : Fin shape.numel) : Nat) = i.val.rowMajorIndex shape :=
  rfl

@[simp]
theorem getElem_tensorAxpy {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorAxpy (Ks := Ks) a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] + a * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpy]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorAxpy (a := a) (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem getElem_tensorAxpySelf {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (idx : Nat) (hidx : idx < n) :
    (tensorAxpySelf (Ks := Ks) a data srcMap dstMap hdst h)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx] + a * data[srcMap (dstMap.rangeNatInv idx hi)]
    else
      data[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpySelf]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorAxpySelf (a := a) (data := data.toVector) (srcMap := srcMap)
      (dstMap := dstMap) (hdst := hdst) (h := h) idx hidx)

@[simp]
theorem getElem_tensorScal {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorScal (Ks := Ks) a xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      a * xs[idx]
    else
      xs[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorScal]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorScal (a := a) (xs := xs.toVector) (xmap := xmap)
      (hxmap := hxmap) idx hidx)

@[simp]
theorem getElem_tensorMul {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorMul (Ks := Ks) xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorMul]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorMul (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem getElem_tensorGer {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (tensorGer (Ks := Ks) alpha x xmap y ymap A amap hamap)[idx]
    =
    if h : idx ∈ amap.rangeNat then
      let (i, j) := FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)
      A[idx] + alpha * x[xmap i] * y[ymap j]
    else
      A[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGer]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorGer (alpha := alpha) (x := x.toVector) (xmap := xmap)
      (y := y.toVector) (ymap := ymap) (A := A.toVector) (amap := amap)
      (hamap := hamap) idx hidx)

@[simp mid+1]
theorem getElem_tensorAxpy_id
    {n : Nat} (a : K)
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorAxpy (Ks := Ks)
      a xs (Layout.id h(n)) ys (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx]
    =
    ys[idx] + a * xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorScal_id
    {n : Nat} (a : K)
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorScal (Ks := Ks) a xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx]
    =
    a * xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorMul_id
    {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMul (Ks := Ks)
      xs (Layout.id h(n)) ys (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx]
    =
    ys[idx] * xs[idx] := by
  simp [hidx]

section Gemv

variable {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemv` changes nothing. -/
theorem tensorGemv_conj_eq
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) :
    tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hymap
    =
    tensorGemv (Ks := Ks) false alpha beta A amap x xmap y ymap hymap := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemv, LawfulTensorRingOps.toVector_tensorGemv]
  exact Vector.tensorGemv_conj_eq hstar conjA alpha beta A.toVector amap x.toVector xmap
    y.toVector ymap hymap

/-- The fresh-output `tensorGemv` is `tensorGemv` at `none` into any destination `y` with the
row-major layout. -/
theorem tensorGemvNew_eq_tensorGemv
    (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (y : Tensor K (Fin rows.numel)) :
    tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap
    =
    tensorGemv (Ks := Ks) conjA alpha none A amap x xmap y
      (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.Lemmas.injective_rowMajorMap rows) := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemvNew, LawfulTensorRingOps.toVector_tensorGemv]
  exact Vector.tensorGemvNew_eq_tensorGemv conjA alpha A.toVector amap x.toVector xmap y.toVector

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemvNew` changes nothing. -/
theorem tensorGemvNew_conj_eq
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap
    =
    tensorGemvNew (Ks := Ks) false alpha A amap x xmap := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemvNew, LawfulTensorRingOps.toVector_tensorGemvNew]
  exact Vector.tensorGemvNew_conj_eq hstar conjA alpha A.toVector amap x.toVector xmap

end Gemv

section Gemm

variable {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj}
  {ks : Shape rk}

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemm` change nothing. -/
theorem tensorGemm_conj_eq
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
    tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hcmap
    =
    tensorGemm (Ks := Ks) false false alpha beta A amap B bmap C cmap hcmap := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemm, LawfulTensorRingOps.toVector_tensorGemm]
  exact Vector.tensorGemm_conj_eq hstar conjA conjB alpha beta A.toVector amap B.toVector bmap
    C.toVector cmap hcmap

/-- The fresh-output `tensorGemm` is `tensorGemm` at `none` into any destination `C` with the
row-major layout. -/
theorem tensorGemmNew_eq_tensorGemm
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin (bs.prod (is.prod js)).numel)) :
    tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap
    =
    tensorGemm (Ks := Ks) conjA conjB alpha none A amap B bmap C
      (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
      (FinHTupleMap.Lemmas.injective_rowMajorMap _) := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemmNew, LawfulTensorRingOps.toVector_tensorGemm]
  exact Vector.tensorGemmNew_eq_tensorGemm conjA conjB alpha A.toVector amap B.toVector bmap
    C.toVector

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemmNew` change nothing. -/
theorem tensorGemmNew_conj_eq
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap
    =
    tensorGemmNew (Ks := Ks) false false alpha A amap B bmap := by
  apply Tensor.Lemmas.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemmNew, LawfulTensorRingOps.toVector_tensorGemmNew]
  exact Vector.tensorGemmNew_conj_eq hstar conjA conjB alpha A.toVector amap B.toVector bmap

end Gemm

end RingOps

section CommRing

/-! Lemmas with finite sums, stated over a Mathlib `CommRing`. -/

variable [CommRing K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
variable [LawfulTensorRingOps Ks K]

theorem tensorSum_eq_sum {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    tensorSum (Ks := Ks) xs xmap = ∑ i : FinHTuple shape, xs[xmap i] := by
  rw [LawfulTensorRingOps.tensorSum_eq_vector_tensorSum]
  simpa [Tensor.Lemmas.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorSum_eq_sum (xs := xs.toVector) xmap)

theorem tensorDot_eq_sum {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    tensorDot (Ks := Ks) xs xmap ys ymap = ∑ i : FinHTuple shape, star xs[xmap i] * ys[ymap i] := by
  rw [LawfulTensorRingOps.tensorDot_eq_vector_tensorDot]
  simpa [Tensor.Lemmas.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorDot_eq_sum (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap))

section Gemv

variable {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
  (conjA : Bool) (alpha : K)

@[simp]
theorem getElem_tensorGemv (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hymap)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      let i := ymap.rangeNatInv idx h
      let s := alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j]
      match beta with
      | some β => s + β * y[idx]
      | none => s
    else
      y[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemv]
  have h := (Vector.getElem_tensorGemv (conjA := conjA) (alpha := alpha) (beta := beta)
      (A := A.toVector)
      (amap := amap) (x := x.toVector) (xmap := xmap) (y := y.toVector)
      (ymap := ymap) (hymap := hymap) idx hidx)
  simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] at h ⊢
  convert h using 0

/-- Entry `i` of `tensorGemvNew`, read at the row-major flat position of the tuple. -/
@[simp]
theorem getElem_tensorGemvNew
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    (tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap)[toFin i]
    =
    alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j] := by
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_nat_eq_getElem_toVector,
    LawfulTensorRingOps.toVector_tensorGemvNew]
  have h := Vector.getElem_tensorGemvNew (conjA := conjA) (alpha := alpha) (A := A.toVector)
    (amap := amap) (x := x.toVector) (xmap := xmap) i
  simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf,
    FinHTupleMap.Lemmas.eval_rowMajorMap] at h ⊢
  simp only [val_toFin_finHTuple]
  exact h

end Gemv

section Gemm

variable {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj}
  {ks : Shape rk}
  (conjA conjB : Bool) (alpha : K)

@[simp]
theorem getElem_tensorGemm (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hcmap)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      let (b, ij) := FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)
      let (i, j) := FinHTuple.prodEquiv is js ij
      let s := alpha * ∑ k : FinHTuple ks,
        starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))]
      match beta with
      | some β => s + β * C[idx]
      | none => s
    else
      C[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemm]
  have h := (Vector.getElem_tensorGemm (conjA := conjA) (conjB := conjB) (alpha := alpha)
      (beta := beta) (A := A.toVector)
      (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
      (cmap := cmap) (hcmap := hcmap) idx hidx)
  simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] at h ⊢
  convert h using 0

/-- Entry `(b, i, j)` of `tensorGemmNew`, read at the row-major flat position of the tuple
`b.prod (i.prod j)`. -/
@[simp]
theorem getElem_tensorGemmNew
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap)[toFin (b.prod (i.prod j))]
    =
    alpha * ∑ k : FinHTuple ks,
      starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))] := by
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_nat_eq_getElem_toVector,
    LawfulTensorRingOps.toVector_tensorGemmNew]
  have h := Vector.getElem_tensorGemmNew (conjA := conjA) (conjB := conjB) (alpha := alpha)
    (A := A.toVector) (amap := amap) (B := B.toVector) (bmap := bmap) b i j
  simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf,
    FinHTupleMap.Lemmas.eval_rowMajorMap] at h ⊢
  simp only [val_toFin_finHTuple]
  exact h

end Gemm

/-- **Exact `tensorDot` at the identity layouts**: the sesquilinear dot product of two vectors
`Tensor K (Fin n)` is `∑ k, star xs[k] * ys[k]`. -/
theorem tensorDot_id_eq_sum {n : Nat}
    (xs ys : Tensor K (Fin n)) :
    tensorDot (Ks := Ks) xs (Layout.id h(n)) ys (Layout.id h(n)) = ∑ k : Fin n, star xs[k] * ys[k] := by
  rw [tensorDot_eq_sum]
  exact (Tensor.Lemmas.sum_id_atLayout xs ys fun a b => star a * b)

end CommRing

/-- **Two `TensorRingOps` structures with the same methods are equal.** -/
theorem Lemmas.ext {Ks K : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    (a b : TensorRingOps Ks K)
    (h1 : @TensorRingOps.tensorSum _ _ _ _ _ _ a = @TensorRingOps.tensorSum _ _ _ _ _ _ b)
    (h2 : @TensorRingOps.tensorAxpy _ _ _ _ _ _ a = @TensorRingOps.tensorAxpy _ _ _ _ _ _ b)
    (h3 : @TensorRingOps.tensorAxpySelf _ _ _ _ _ _ a = @TensorRingOps.tensorAxpySelf _ _ _ _ _ _ b)
    (h4 : @TensorRingOps.tensorScal _ _ _ _ _ _ a = @TensorRingOps.tensorScal _ _ _ _ _ _ b)
    (h5 : @TensorRingOps.tensorDot _ _ _ _ _ _ a = @TensorRingOps.tensorDot _ _ _ _ _ _ b)
    (h6 : @TensorRingOps.tensorMul _ _ _ _ _ _ a = @TensorRingOps.tensorMul _ _ _ _ _ _ b)
    (h7 : @TensorRingOps.tensorGemv _ _ _ _ _ _ a = @TensorRingOps.tensorGemv _ _ _ _ _ _ b)
    (h8 : @TensorRingOps.tensorGer _ _ _ _ _ _ a = @TensorRingOps.tensorGer _ _ _ _ _ _ b)
    (h9 : @TensorRingOps.tensorGemm _ _ _ _ _ _ a = @TensorRingOps.tensorGemm _ _ _ _ _ _ b)
    (h10 : @TensorRingOps.tensorGemvNew _ _ _ _ _ _ a = @TensorRingOps.tensorGemvNew _ _ _ _ _ _ b)
    (h11 : @TensorRingOps.tensorGemmNew _ _ _ _ _ _ a = @TensorRingOps.tensorGemmNew _ _ _ _ _ _ b) : a = b := by
  cases a
  cases b
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10; cases h11
  rfl

end TensorRingOps
