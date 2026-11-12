module

public import NumLean.Data.Tensor.View
public import NumLean.Data.Tensor.Algebra.Equiv

@[expose] public section

/-!
# View products at `toView` operands

The `View` products `View.vecMatMul` and `View.matVecMul` run the gemv kernel, and `View.matMul`
the gemm kernel, on the layouts of their operands (`Data/Tensor/View.lean`). At the identity views
`x.toView.toView` of tensors they are the `Tensor` products, in exact arithmetic (`[CommRing R]`
with `LawfulTensorRingOps`):

* `getElem_vecMatMul_toView`, `getElem_matVecMul_toView`, `getElem_matMul_toView`: the entry
  formulas `∑ i, x[i] * A[i, j]`, `∑ j, A[i, j] * y[j]` and `∑ j, A[i, j] * B[j, l]`;
* `vecMatMul_toView : View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A`,
  `matVecMul_toView : View.matVecMul A.toView.toView y.toView.toView = A *ᵥ y` and
  `matMul_toView : View.matMul A.toView.toView B.toView.toView = A *ᵥ B`, from the entry formulas
  and `getElem_vecMatMul`/`getElem_matVecMul`/`getElem_matMul` (`Equiv.lean`).

There is no equation for float storages, because the kernel classes carry no laws: the `View`
products accumulate into a zero destination with `β = 1`, the `Tensor` products use `β = 0`, and the
two differ on `-0`.
-/

namespace NumLean.Tensor.View

open TensorRingOps

section Helpers

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

private theorem getElem_nat_replicate {n : Nat} (a : R) (k : Nat) (hk : k < n) :
    (replicate (I := Fin n) a)[k]'hk = a :=
  getElem_replicate (I := Fin n) a ⟨k, hk⟩

variable {irank : Rank} {ishape : Shape irank} {jrank : Rank} {jshape : Shape jrank}

/-- The matrix layout of `View.vecMatMul` at an identity view: for the result index `t` and the
summation index `s` it reads the row-major position of `(s, t)`. -/
private theorem eval_id_comp_swap_linearize (t : HTuple Nat jrank) (s : HTuple Nat irank) :
    ((((Layout.id (ishape.prod jshape)).comp
        ((FinHTupleMap.sndMap jshape ishape).prod (FinHTupleMap.fstMap jshape ishape))).linearizeRowMajor
        (t.prod s) : HTuple Nat .leaf) : Nat) =
      t.rowMajorIndex jshape + jshape.numel * s.rowMajorIndex ishape := by
  simp only [FinHTupleMap.linearizeRowMajor, FinHTupleMap.eval_comp, FinHTupleMap.eval_prod,
    FinHTupleMap.eval_snd, FinHTupleMap.eval_fst, FinHTupleMap.id_eval,
    FinHTupleMap.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex]

/-- The matrix layout of `View.matVecMul` at an identity view: for the result index `t` and the
summation index `s` it reads the row-major position of `(t, s)`. -/
private theorem eval_id_linearize_prod (t : HTuple Nat irank) (s : HTuple Nat jrank) :
    (((Layout.id (ishape.prod jshape)).linearizeRowMajor (t.prod s) : HTuple Nat .leaf) : Nat) =
      s.rowMajorIndex jshape + jshape.numel * t.rowMajorIndex ishape := by
  simp only [FinHTupleMap.linearizeRowMajor, FinHTupleMap.eval_comp, FinHTupleMap.id_eval,
    FinHTupleMap.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex]

end Helpers

variable
    {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]

/-- Entry `j` of the `View` product `x *ᵥ A` at identity views is `∑ i, x[i] * A[i, j]`. -/
theorem getElem_vecMatMul_toView (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (View.vecMatMul x.toView.toView A.toView.toView)[j] = ∑ i : I, x[i] * A[i, j] := by
  rw [getElem_eq_getElem_flat]
  simp only [View.vecMatMul, InjectiveView.vecMatMulAdd, Tensor.toView, flat_ofFlat]
  rw [TensorRingOps.get_tensorGemv]
  -- the destination entry is the one at the tuple of `j`
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  have hyt : ((((Layout.id jshape).linearizeRowMajor).cast jshape h(nJ * 1) rfl (by simp [← hj]) :
      Layout jshape h(nJ * 1)) (fromFin (I := FinHTuple jshape) (Fin.cast hj (toFin j))) : Nat) =
      (toFin j).1 := by
    simp
  rw [dite_eq_left (FinHTupleMap.mem_rangeNat_of_eval_eq _ _ hyt)]
  simp only [FinHTupleMap.rangeNatInv_eq_of_eval_eq _ (by grind) _ hyt]
  simp only [one_mul, getElem_nat_replicate, add_zero]
  -- reindex the sum over the tuples of `ishape` by `I`
  rw [← FinHTuple.sum_fromFin ishape]
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  rw [← IndexType.sum_fromFin (fun i => x[i] * A[(i, j)]), ← Fin.sum_congr' _ hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, getElem_eq_getElem_flat x, getElem_eq_getElem_flat A]
  congr 1
  · apply getElem_nat_congr
    simp
  · apply getElem_nat_congr
    refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, ← hj]

/-- At identity views, the `View` product `x *ᵥ A` is the `Tensor` product. -/
theorem vecMatMul_toView (x : Tensor R I) (A : Tensor R (I × J)) :
    View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A := by
  ext j
  rw [getElem_vecMatMul_toView, getElem_vecMatMul]

/-- Entry `i` of the `View` product `A *ᵥ y` at identity views is `∑ j, A[i, j] * y[j]`. -/
theorem getElem_matVecMul_toView (A : Tensor R (I × J)) (y : Tensor R J) (i : I) :
    (View.matVecMul A.toView.toView y.toView.toView)[i] = ∑ j : J, A[i, j] * y[j] := by
  rw [getElem_eq_getElem_flat]
  simp only [View.matVecMul, InjectiveView.matVecMulAdd, Tensor.toView, flat_ofFlat]
  rw [TensorRingOps.get_tensorGemv]
  -- the destination entry is the one at the tuple of `i`
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hxt : ((((Layout.id ishape).linearizeRowMajor).cast ishape h(nI * 1) rfl (by simp [← hi]) :
      Layout ishape h(nI * 1)) (fromFin (I := FinHTuple ishape) (Fin.cast hi (toFin i))) : Nat) =
      (toFin i).1 := by
    simp
  rw [dite_eq_left (FinHTupleMap.mem_rangeNat_of_eval_eq _ _ hxt)]
  simp only [FinHTupleMap.rangeNatInv_eq_of_eval_eq _ (by grind) _ hxt]
  simp only [one_mul, getElem_nat_replicate, add_zero]
  -- reindex the sum over the tuples of `jshape` by `J`
  rw [← FinHTuple.sum_fromFin jshape]
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [← IndexType.sum_fromFin (fun j => A[(i, j)] * y[j]), ← Fin.sum_congr' _ hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat y]
  congr 1
  · apply getElem_nat_congr
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, ← hj]
  · apply getElem_nat_congr
    simp

/-- At identity views, the `View` product `A *ᵥ y` is the `Tensor` product. -/
theorem matVecMul_toView (A : Tensor R (I × J)) (y : Tensor R J) :
    View.matVecMul A.toView.toView y.toView.toView = A *ᵥ y := by
  ext i
  rw [getElem_matVecMul_toView, getElem_matVecMul]

section MatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `A *ᵥ B` at identity views is `∑ j, A[i, j] * B[j, l]`. -/
theorem getElem_matMul_toView (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (View.matMul A.toView.toView B.toView.toView)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  rw [getElem_eq_getElem_flat]
  simp only [View.matMul, InjectiveView.matMulAdd, Tensor.toView, flat_ofFlat]
  rw [TensorRingOps.get_tensorGemm]
  -- the destination entry is the one at the pair of tuples of `i` and `l`
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  obtain ⟨a, ha⟩ : ∃ a : FinHTuple ishape, a.val.rowMajorIndex ishape = (toFin i).1 :=
    ⟨fromFin (Fin.cast hi (toFin i)), by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : FinHTuple lshape, b.val.rowMajorIndex lshape = (toFin l).1 :=
    ⟨fromFin (Fin.cast hl (toFin l)), by simp⟩
  have hw : ((((Layout.id (ishape.prod lshape)).linearizeRowMajor).cast (ishape.prod lshape) h(nI * nL * 1)
      rfl (by simp [← hi, ← hl]) : Layout (ishape.prod lshape) h(nI * nL * 1))
      (⟨a.val.prod b.val, HTuple.elementwiseLT_prod.mpr ⟨a.isLt, b.isLt⟩⟩ :
        FinHTuple (ishape.prod lshape)) : Nat) = (toFin (i, l)).1 := by
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, ha, hb, ← hl]
  -- the same through the rank-0 batch axis in front
  have hw' : ((((Layout.id (ishape.prod lshape)).linearizeRowMajor).cast (ishape.prod lshape)
      h(nI * nL * 1) rfl (by simp [← hi, ← hl]) : Layout (ishape.prod lshape) h(nI * nL * 1)).unitBatch
      ((⟨h(), trivial⟩ : FinHTuple h()).prod (a.prod b)) : Nat) = (toFin (i, l)).1 := by
    rw [FinHTupleMap.eval_unitBatch]
    exact hw
  rw [dite_eq_left (FinHTupleMap.mem_rangeNat_of_eval_eq _ _ hw')]
  simp only [FinHTupleMap.rangeNatInv_eq_of_eval_eq _ (by grind) _ hw']
  have pe : ∀ {p q : HTuple.Profile} {ns : HTuple Nat p} {ms : HTuple Nat q}
      (x : FinHTuple ns) (y : FinHTuple ms), FinHTuple.prodEquiv ns ms (x.prod y) = (x, y) :=
    fun _ _ => rfl
  simp only [pe, starIf_false, one_mul, mul_zero, getElem_nat_replicate, add_zero,
    FinHTupleMap.eval_unitBatch]
  -- reindex the sum over the tuples of `jshape` by `J`
  rw [← FinHTuple.sum_fromFin jshape]
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [← IndexType.sum_fromFin (fun j => A[(i, j)] * B[(j, l)]), ← Fin.sum_congr' _ hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1
  · apply getElem_nat_congr
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, ha, ← hj]
  · apply getElem_nat_congr
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, hb, ← hl]

/-- At identity views, the `View` product `A *ᵥ B` is the `Tensor` product. -/
theorem matMul_toView (A : Tensor R (I × J)) (B : Tensor R (J × L)) :
    View.matMul A.toView.toView B.toView.toView = A *ᵥ B := by
  ext ⟨i, l⟩
  rw [getElem_matMul_toView, getElem_matMul]

end MatMul

end NumLean.Tensor.View
