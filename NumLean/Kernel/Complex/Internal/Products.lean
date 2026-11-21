module

public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Complex products and reductions through NumLean's layouts: the proofs

The theorems about the operations of `Complex/Ops/Products.lean`, in the namespaces `Cx.Lemmas` (the gather and
the folds on pairs) and `Ops.Lemmas`; `Complex/Ops/ProductsLemmas.lean` lists the ones to use.
-/

@[expose] public section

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
  (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs
    ⟨(m.eval t.val).toScalar, FinHTupleMap.Lemmas.eval_toScalar_lt m _ t.isLt⟩).symm

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- **The entries of a gathered layout**: the entry `e` is the entry of `P` the layout sends the index
`fromFin e` to. In every model, for a layout of any shape. -/
theorem getElem_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (e : Fin shape.numel) :
    (Cx.gather P xmap)[e] = P.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) e) := by
  unfold Cx.gather
  refine (ElemKernel.Lemmas.getElem_runArr (cgatherN (Layout.dims1 xmap).length) _ _ (Fin shape.numel) e).trans ?_
  refine (cgatherN_evalAt (Layout.dims1 xmap).length (Layout.ints1 xmap) (AnyBuf.ofTensorArr P).view e.val
    [shape.numel]).trans ?_
  rw [Axes.Lemmas.posZ_ints1 xmap e.val e.isLt, atLayout_eq_fin]
  exact Ops.Lemmas.read_ofTensorArr P ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) e).isLt⟩

/-- The entry of a gathered layout read at the row-major position of an index: the entry of the layout there. -/
theorem read_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (t : FinHTuple shape) :
    (AnyBuf.ofTensorArr (Cx.gather P xmap)).view.read (((IndexType.toFin t).val : Nat) : Int)
      = P.atLayout xmap t := by
  rw [Ops.Lemmas.read_ofTensorArr _ (IndexType.toFin t), getElem_gather]
  simp only [IndexType.fromFin_toFin]

/-- **The entries of the outer product**: the entry `g` is `(alpha * u[g / J]) * v[g % J]`. -/
theorem getElem_outer {I J : Nat} (alpha : SmallTensor R h(2)) (u : Tensor (SmallTensor R h(2)) (Fin I))
    (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) (g : Fin N) :
    (Cx.outer alpha u v N)[g]
      = Cx.mul (Cx.mul alpha ((AnyBuf.ofTensorArr u).view.read ((g.val / J : Nat) : Int)))
          ((AnyBuf.ofTensorArr v).view.read ((g.val % J : Nat) : Int)) :=
  (ElemKernel.Lemmas.getElem_runArr couterK _ _ (Fin N) g).trans (couterK_evalAt J alpha _ _ g.val _)

end Pairs

end Cx.Lemmas

namespace Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Update

variable {q : Rank} {shape : Shape q}

/-- The pairs of a complex tensor at the image of an index under a layout: the pair of its entry there. -/
theorem atLayout_toPairs {n : Nat} (xs : Tensor K (Fin n)) (m : Layout shape h(n)) (t : FinHTuple shape) :
    (Cx.toPairs (R := R) xs).atLayout m t = Cx.toPair (xs.atLayout m t) := by
  rw [Cx.Lemmas.atLayout_eq_fin, Cx.Lemmas.atLayout_eq_fin, Cx.Lemmas.getElem_toPairs]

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
      ys[idx] := by
  unfold cupdRow
  rw [getElem_cupdK]
  simp only [hop, ite_true]
  split
  · rename_i hi
    congr 3
    refine Fin.ext ?_
    show ((FinHTupleMap.rowMajorMap shape).eval (ymap.rangeNatInv idx hi).val).toScalar
      = (ymap.rangeNatInv idx hi).val.rowMajorIndex shape
    rw [FinHTupleMap.Lemmas.eval_rowMajorMap]
    rfl
  · rfl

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
      ys[idx] := by
  cases beta with
  | none => exact getElem_cupdRow .set rfl _ P ys ymap hymap idx hidx
  | some β => exact getElem_cupdRow .xpby rfl β P ys ymap hymap idx hidx

section Arith

variable [ComplexPairArith R K]

open Classical in
/-- **Every entry of `caxpySelfR`, in the form of NumLean's `getElem_tensorAxpySelf`.** -/
theorem getElem_caxpySelfR {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (idx : Nat) (hidx : idx < n) :
    (caxpySelfR a data srcMap dstMap hd)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx] + a * data.atLayout srcMap (dstMap.rangeNatInv idx hi)
    else
      data[idx] := by
  unfold caxpySelfR
  rw [getElem_cupdRow _ rfl]
  split
  · simp only [Cx.Op.eval]
    rw [Cx.Lemmas.getElem_gather, IndexType.fromFin_toFin, atLayout_toPairs, Cx.Lemmas.ofPair_muladd,
      Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair]
  · rfl

/-- **`caxpySelfR` computes the `Vector` specification of `tensorAxpySelf`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_caxpySelfR {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (caxpySelfR a data srcMap dstMap hd).toVector
      = Vector.tensorAxpySelf a data.toVector srcMap dstMap hd h := by
  refine Vector.ext fun i hi => ?_
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ i hi, getElem_caxpySelfR, Vector.getElem_tensorAxpySelf]
  simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf, Tensor.atLayout]

/-- **`caxpySelfR` is NumLean's `tensorAxpySelf`**, for every complex scalar that computes on pairs. -/
theorem caxpySelfR_eq_tensorAxpySelf [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] {n : Nat} (a : K)
    (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    caxpySelfR a data srcMap dstMap hd = TensorRingOps.tensorAxpySelf (Ks := Ks) a data srcMap dstMap hd h := by
  refine Tensor.Lemmas.toVector_injective ?_
  rw [toVector_caxpySelfR a data srcMap dstMap hd h, LawfulTensorRingOps.toVector_tensorAxpySelf]

end Arith

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

/-- The row-major position of an index of a product of shapes, divided by the size of the second: the position
of the first component. -/
theorem toFin_prod_div (ti : FinHTuple rows) (tj : FinHTuple cols) :
    (IndexType.toFin (ti.prod tj)).val / cols.numel = (IndexType.toFin ti).val := by
  have hJ : 0 < cols.numel := (IndexType.toFin tj).pos
  rw [Axes.Lemmas.toFin_prod, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt (IndexType.toFin tj).isLt, Nat.zero_add]

/-- The row-major position of an index of a product of shapes, modulo the size of the second: the position of
the second component. -/
theorem toFin_prod_mod (ti : FinHTuple rows) (tj : FinHTuple cols) :
    (IndexType.toFin (ti.prod tj)).val % cols.numel = (IndexType.toFin tj).val := by
  rw [Axes.Lemmas.toFin_prod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (IndexType.toFin tj).isLt]

open Classical in
/-- **Every entry of `cgerR`, in the form of NumLean's `getElem_tensorGer`**: inside the range of the layout of
`A`, `A[idx] + alpha * x[xmap i] * y[ymap j]` for the index `(i, j)` that goes to `idx`; outside it `A[idx]`. For
every complex scalar that computes on pairs. -/
theorem getElem_cgerR [ComplexPairArith R K] {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (cgerR alpha x xmap y ymap A amap ha)[idx]
    =
    if h : idx ∈ amap.rangeNat then
      A[idx] + alpha * x.atLayout xmap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1
        * y.atLayout ymap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2
    else
      A[idx] := by
  unfold cgerR
  rw [getElem_cupdRow _ rfl]
  split
  · rename_i h
    simp only [Cx.Op.eval]
    generalize amap.rangeNatInv idx h = t
    obtain ⟨⟨ti, tj⟩, rfl⟩ : ∃ p : FinHTuple rows × FinHTuple cols, t = p.1.prod p.2 :=
      ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
    have h1 : FinHTuple.prodEquiv rows cols (ti.prod tj) = (ti, tj) :=
      (FinHTuple.prodEquiv rows cols).apply_symm_apply (ti, tj)
    rw [h1, Cx.Lemmas.getElem_outer, toFin_prod_div, toFin_prod_mod, Cx.Lemmas.read_gather, Cx.Lemmas.read_gather,
      atLayout_toPairs, atLayout_toPairs, Cx.Lemmas.ofPair_add, Cx.Lemmas.ofPair_mul, Cx.Lemmas.ofPair_mul,
      Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair]
  · rfl

/-- **`cgerR` computes the `Vector` specification of `tensorGer`**, for every complex scalar that computes on
pairs, floats included. -/
theorem toVector_cgerR [ComplexPairArith R K] {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    (cgerR alpha x xmap y ymap A amap ha).toVector
      = Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap ha := by
  refine Vector.ext fun i hi => ?_
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ i hi, getElem_cgerR, Vector.getElem_tensorGer]
  split
  · simp only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf, Tensor.atLayout]
  · exact Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ _ _

/-- **`cgerR` is NumLean's `tensorGer`**, for every complex scalar that computes on pairs. -/
theorem cgerR_eq_tensorGer [ComplexPairArith R K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn))
    (ymap : Layout cols h(yn)) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) :
    cgerR alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Ks) alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.toVector_injective ?_
  rw [toVector_cgerR, LawfulTensorRingOps.toVector_tensorGer]

end Ger

end Ops.Lemmas

end NumLean.KernelLang
