module

public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Loop.Range.HTupleLemmas
public import NumLean.Kernel.Complex.Internal.Products

/-!
# Complex products and reductions: the `Vector` specifications, in every model

The proofs that the complex products and reductions of `Complex/Ops/Products.lean` compute NumLean's `Vector`
specifications (`Vector.tensorGemv`, `tensorGemm`, `tensorDot`, `tensorSum` and the fresh forms) for every complex
scalar that computes on pairs, floats included: the kernels fold over the row-major positions, which is the order
of the entries of NumLean's ranges (`FinHTuple.Lemmas.foldl_entries_eq_fin_foldl`). In the namespace `Ops.Lemmas`;
`Complex/Ops/ProductsLemmas.lean` lists the theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R] [ComplexPairArith R K]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [PairStorage R K Rs Ks] [KernelOps R] [ComplexPairArith R K]
  [SmallTensorOps R Rt] in
/-- The specification of an entry of the matrix-vector product is the fold of NumLean's specification over
the entries of the range of the columns. -/
theorem cgemvEntry_eq_foldl_entries {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) :
    cgemvEntry conjA alpha A amap x xmap i
      = alpha * (NumLean.entries ((0 : Shape rc)...cols)).foldl (fun acc j =>
          acc + starIf conjA (A.atLayout amap (i.prod (FinHTuple.ofEntry j)))
            * x.atLayout xmap (FinHTuple.ofEntry j)) 0 := by
  unfold cgemvEntry
  rw [FinHTuple.Lemmas.foldl_entries_eq_fin_foldl cols
    (fun acc t => acc + starIf conjA (A.atLayout amap (i.prod t)) * x.atLayout xmap t) 0]

open Classical in
/-- **`cgemvR` computes the `Vector` specification of `tensorGemv`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.toVector_tensorGemv` of an instance whose `tensorGemv` is
`cgemvR`. -/
theorem toVector_cgemvR {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    (cgemvR conjA alpha beta A amap x xmap y ymap hy).toVector
      = Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap hy := by
  refine Vector.ext fun idx hidx => ?_
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ idx hidx, getElem_cgemvR, Vector.tensorGemv,
    Tensor.Layout.Lemmas.getElem_map _ _ _ hy]
  split
  · rename_i h
    rw [LawfulFold.fold_eq_foldl]
    cases beta <;>
      simp only [cgemvEntry_eq_foldl_entries, Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector] <;> rfl
  · exact Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ _ _

/-- **`cgemvNewR` computes the `Vector` specification of `tensorGemvNew`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_cgemvNewR {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    (cgemvNewR conjA alpha A amap x xmap).toVector
      = Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap := by
  refine Vector.ext fun idx hidx => ?_
  have hi : IndexType.toFin (IndexType.fromFin (I := FinHTuple rows) ⟨idx, hidx⟩) = ⟨idx, hidx⟩ :=
    IndexType.toFin_fromFin _
  have h1 := getElem_cgemvNewR conjA alpha A amap x xmap (IndexType.fromFin (I := FinHTuple rows) ⟨idx, hidx⟩)
  have h2 := Vector.getElem_tensorGemvNew_eq_foldl conjA alpha A.toVector amap x.toVector xmap
    (IndexType.fromFin (I := FinHTuple rows) ⟨idx, hidx⟩)
  rw [hi, cgemvEntry_eq_foldl_entries] at h1
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ idx hidx, ← Tensor.Lemmas.getElem_fin_eq_getElem_nat _ ⟨idx, hidx⟩,
    h1]
  refine Eq.trans ?_ (Eq.trans h2.symm ?_)
  · simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
    rfl
  · congr 1
    simp only [FinHTupleMap.Lemmas.eval_rowMajorMap]
    show (IndexType.toFin (IndexType.fromFin (I := FinHTuple rows) ⟨idx, hidx⟩)).val = idx
    rw [hi]

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [PairStorage R K Rs Ks] [KernelOps R] [ComplexPairArith R K]
  [SmallTensorOps R Rt] in
/-- The specification of an entry of the batched product is the fold of NumLean's specification over the
entries of the range of `ks`. -/
theorem cgemmEntry_eq_foldl_entries {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    cgemmEntry conjA conjB alpha A amap B bmap b i j
      = alpha * (NumLean.entries ((0 : Shape rk)...ks)).foldl (fun acc k =>
          acc + starIf conjA (A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry k))))
            * starIf conjB (B.atLayout bmap (b.prod ((FinHTuple.ofEntry k).prod j)))) 0 := by
  unfold cgemmEntry
  rw [FinHTuple.Lemmas.foldl_entries_eq_fin_foldl ks
    (fun acc t => acc + starIf conjA (A.atLayout amap (b.prod (i.prod t)))
      * starIf conjB (B.atLayout bmap (b.prod (t.prod j)))) 0]

open Classical in
/-- **`cgemmR` computes the `Vector` specification of `tensorGemm`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.toVector_tensorGemm` of an instance whose `tensorGemm` is
`cgemmR`. -/
theorem toVector_cgemmR {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    (cgemmR conjA conjB alpha beta A amap B bmap C cmap hc).toVector
      = Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector cmap hc := by
  refine Vector.ext fun idx hidx => ?_
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ idx hidx, getElem_cgemmR, Vector.tensorGemm,
    Tensor.Layout.Lemmas.getElem_map _ _ _ hc]
  split
  · rename_i h
    generalize cmap.rangeNatInv idx h = t
    obtain ⟨⟨tb, tij⟩, rfl⟩ : ∃ p : FinHTuple bs × FinHTuple (is.prod js), t = p.1.prod p.2 :=
      ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
    obtain ⟨⟨ti, tj⟩, rfl⟩ : ∃ p : FinHTuple is × FinHTuple js, tij = p.1.prod p.2 :=
      ⟨FinHTuple.prodEquiv _ _ tij, ((FinHTuple.prodEquiv _ _).symm_apply_apply tij).symm⟩
    have h1 : FinHTuple.prodEquiv bs (is.prod js) (tb.prod (ti.prod tj)) = (tb, ti.prod tj) :=
      (FinHTuple.prodEquiv bs (is.prod js)).apply_symm_apply (tb, ti.prod tj)
    have h2 : FinHTuple.prodEquiv is js (ti.prod tj) = (ti, tj) :=
      (FinHTuple.prodEquiv is js).apply_symm_apply (ti, tj)
    rw [h1, h2]
    obtain ⟨vb, hvb⟩ := tb
    obtain ⟨vi, hvi⟩ := ti
    obtain ⟨vj, hvj⟩ := tj
    cases beta with
    | none =>
      refine (cgemmEntry_eq_foldl_entries conjA conjB alpha A amap B bmap _ _ _).trans
        (Eq.trans ?_ (congrArg (alpha * ·) (LawfulFold.fold_eq_foldl ..)).symm)
      simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
      rfl
    | some β =>
      refine (congrArg (· + β * C[idx]) (cgemmEntry_eq_foldl_entries conjA conjB alpha A amap B bmap _ _ _)).trans
        (Eq.trans ?_ (congrArg (fun s => alpha * s + β * C.toVector[idx]) (LawfulFold.fold_eq_foldl ..)).symm)
      simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
      rfl
  · exact Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ _ _

/-- **`cgemmNewR` computes the `Vector` specification of `tensorGemmNew`**, for every complex scalar that
computes on pairs, floats included. -/
theorem toVector_cgemmNewR {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    (cgemmNewR conjA conjB alpha A amap B bmap).toVector
      = Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap := by
  refine Vector.ext fun idx hidx => ?_
  obtain ⟨t, ht⟩ : ∃ t : FinHTuple (bs.prod (is.prod js)), IndexType.toFin t = ⟨idx, hidx⟩ :=
    ⟨IndexType.fromFin ⟨idx, hidx⟩, IndexType.toFin_fromFin _⟩
  obtain ⟨⟨tb, tij⟩, rfl⟩ : ∃ p : FinHTuple bs × FinHTuple (is.prod js), t = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
  obtain ⟨⟨ti, tj⟩, rfl⟩ : ∃ p : FinHTuple is × FinHTuple js, tij = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ tij, ((FinHTuple.prodEquiv _ _).symm_apply_apply tij).symm⟩
  have h1 := getElem_cgemmNewR conjA conjB alpha A amap B bmap tb ti tj
  have h2 := Vector.getElem_tensorGemmNew_eq_foldl conjA conjB alpha A.toVector amap B.toVector bmap tb ti tj
  rw [ht, cgemmEntry_eq_foldl_entries] at h1
  rw [← Tensor.Lemmas.getElem_nat_eq_getElem_toVector _ idx hidx,
    ← Tensor.Lemmas.getElem_fin_eq_getElem_nat _ ⟨idx, hidx⟩, h1]
  refine Eq.trans ?_ (Eq.trans h2.symm ?_)
  · simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
    rfl
  · congr 1
    simp only [FinHTupleMap.Lemmas.eval_rowMajorMap]
    show (IndexType.toFin (tb.prod (ti.prod tj))).val = idx
    rw [ht]

end Gemm

section Reduce

variable {q : Rank} {shape : Shape q}

/-- **`cdotR` computes the `Vector` specification of `tensorDot`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.tensorDot_eq_vector_tensorDot` of an instance whose
`tensorDot` is `cdotR`. -/
theorem cdotR_eq_vector_tensorDot {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    cdotR xs xmap ys ymap = Vector.tensorDot xs.toVector xmap ys.toVector ymap := by
  rw [cdotR_eq_spec, Vector.tensorDot_eq_foldl]
  unfold cdotSpec
  rw [← FinHTuple.Lemmas.foldl_entries_eq_fin_foldl shape
    (fun acc t => acc + star (xs.atLayout xmap t) * ys.atLayout ymap t) 0]
  simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
  rfl

/-- **`csumR` computes the `Vector` specification of `tensorSum`**, for every complex scalar that computes on
pairs, floats included. -/
theorem csumR_eq_vector_tensorSum {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csumR xs xmap = Vector.tensorSum xs.toVector xmap := by
  rw [csumR_eq_spec, Vector.tensorSum_eq_foldl]
  unfold csumSpec
  rw [← FinHTuple.Lemmas.foldl_entries_eq_fin_foldl shape (fun acc t => acc + xs.atLayout xmap t) 0]
  simp only [Tensor.atLayout, Tensor.Lemmas.getElem_nat_eq_getElem_toVector]
  rfl

end Reduce

end NumLean.KernelLang.Ops.Internal
