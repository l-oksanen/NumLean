module

public import NumLean.Data.Tensor.View
public import NumLean.Data.Tensor.Algebra.Equiv
public import NumLean.Data.Tensor.Algebra.BatchConjMatMul

@[expose] public section

/-!
# View products at `toView` operands

The `View` products `View.vecMatMul` and `View.matVecMul` run the fresh-output gemv kernel
`tensorGemvNew`, and `View.matMul` and `View.batchMatMul` the fresh-output gemm kernel
`tensorGemmNew`, at `α = 1` on the
layouts of their operands (`Data/Tensor/View.lean`). At the identity views
`x.toView.toView` of tensors they are the `Tensor` products, in exact arithmetic (`[CommRing R]`
with `LawfulTensorRingOps`):

* `getElem_vecMatMul_toView`, `getElem_matVecMul_toView`, `getElem_matMul_toView`: the entry
  formulas `∑ i, x[i] * A[i, j]`, `∑ j, A[i, j] * y[j]` and `∑ j, A[i, j] * B[j, l]`;
* `vecMatMul_toView : View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A`,
  `matVecMul_toView : View.matVecMul A.toView.toView y.toView.toView = A *ᵥ y` and
  `matMul_toView : View.matMul A.toView.toView B.toView.toView = A *ᵥ B`, from the entry formulas
  and `getElem_vecMatMul`/`getElem_matVecMul`/`getElem_matMul` (`Equiv.lean`);
* `getElem_batchMatMul_toView`: the entry formula `∑ j, A[s, i, j] * B[s, j, l]` of the batched
  product `View.batchMatMul`, and `batchMatMul_toView : View.batchMatMul A.toView.toView
  B.toView.toView = A.batchMatMul B`, from it and `getElem_batchMatMul`
  (`BatchConjMatMul.lean`);
* `getElem_conjTransposeMatMul_toView`, `getElem_matMulConjTranspose_toView`: the entry formulas
  `∑ j, star A[j, i] * B[j, l]` and `∑ j, A[i, j] * star B[l, j]` of `View.conjTransposeMatMul`
  and `View.matMulConjTranspose`, which read the transposed operand through the swap of its two
  axes with the conjugation flag of the kernel, and `conjTransposeMatMul_toView`,
  `matMulConjTranspose_toView`, the equations with the `Tensor` products
  (`getElem_conjTransposeMatMul`, `getElem_matMulConjTranspose`).

The `Tensor` products (`Algebra/VMul.lean`) call the same kernels, but on their own operand
layouts (cast row- and column-major layouts instead of the linearized view layouts), which agree
with these only entrywise; the equations are therefore proved through the entry formulas
`get_tensorGemvNew`/`get_tensorGemmNew`, in exact arithmetic.
-/

namespace NumLean.Tensor.View

open TensorRingOps

section Helpers

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- Entry `k` of a reindexed vector of scalars is entry `k` of the vector. -/
private theorem getElem_nat_reindex {m n : Nat} (t : Tensor R (Fin m)) (h : m = n) (k : Nat)
    (hk : k < n) : (t.reindex (J := Fin n) h)[k]'hk = t[k]'(h ▸ hk) :=
  rfl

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
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [getElem_eq_getElem_flat]
  simp only [View.vecMatMul, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  -- the output entry is the one at the row-major position of the tuple of `j`
  rw [getElem_nat_congr _ (by simp : (toFin j).1 =
      (toFin (fromFin (I := FinHTuple jshape) (Fin.cast hj (toFin j))) : Nat)) _ (toFin _).2,
    ← getElem_fin_eq_getElem_nat, get_tensorGemvNew]
  simp only [starIf_false, one_mul]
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
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  rw [getElem_eq_getElem_flat]
  simp only [View.matVecMul, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  -- the output entry is the one at the row-major position of the tuple of `i`
  rw [getElem_nat_congr _ (by simp : (toFin i).1 =
      (toFin (fromFin (I := FinHTuple ishape) (Fin.cast hi (toFin i))) : Nat)) _ (toFin _).2,
    ← getElem_fin_eq_getElem_nat, get_tensorGemvNew]
  simp only [starIf_false, one_mul]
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
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  rw [getElem_eq_getElem_flat]
  simp only [View.matMul, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  -- the output entry is the one at the row-major position of the rank-0 batch tuple and the
  -- tuples of `i` and `l`
  obtain ⟨a, ha⟩ : ∃ a : FinHTuple ishape, a.val.rowMajorIndex ishape = (toFin i).1 :=
    ⟨fromFin (Fin.cast hi (toFin i)), by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : FinHTuple lshape, b.val.rowMajorIndex lshape = (toFin l).1 :=
    ⟨fromFin (Fin.cast hl (toFin l)), by simp⟩
  have hw :
      (toFin (i, l)).1 = (toFin ((⟨h(), trivial⟩ : FinHTuple h()).prod (a.prod b)) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ha, hb, ← hl]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, get_tensorGemmNew]
  simp only [starIf_false, one_mul, FinHTupleMap.eval_unitBatch]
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

section BatchMatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]
  {S : Type*} {nS srank sshape} [IndexType S nS] [TensorIndexType S nS srank sshape]

/-- Entry `(s, i, l)` of the `View` product `View.batchMatMul` at identity views is
`∑ j, A[s, i, j] * B[s, j, l]`. -/
theorem getElem_batchMatMul_toView (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (View.batchMatMul A.toView.toView B.toView.toView)[s, i, l] =
      ∑ j : J, A[s, i, j] * B[s, j, l] := by
  have hs := TensorIndexTypeOfRank.card_eq_numel (I := S) (rank := srank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  rw [getElem_eq_getElem_flat]
  simp only [View.batchMatMul, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  -- the output entry is the one at the row-major position of the tuples of `s`, `i` and `l`
  obtain ⟨c, hc⟩ : ∃ c : FinHTuple sshape, c.val.rowMajorIndex sshape = (toFin s).1 :=
    ⟨fromFin (Fin.cast hs (toFin s)), by simp⟩
  obtain ⟨a, ha⟩ : ∃ a : FinHTuple ishape, a.val.rowMajorIndex ishape = (toFin i).1 :=
    ⟨fromFin (Fin.cast hi (toFin i)), by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : FinHTuple lshape, b.val.rowMajorIndex lshape = (toFin l).1 :=
    ⟨fromFin (Fin.cast hl (toFin l)), by simp⟩
  have hw :
      (toFin (s, i, l)).1 = (toFin (c.prod (a.prod b)) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ha, hb, hc, ← hl, ← hi, HTuple.numel]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, get_tensorGemmNew]
  simp only [starIf_false, one_mul]
  -- reindex the sum over the tuples of `jshape` by `J`
  rw [← FinHTuple.sum_fromFin jshape]
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [← IndexType.sum_fromFin (fun j => A[(s, i, j)] * B[(s, j, l)]), ← Fin.sum_congr' _ hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1
  · apply getElem_nat_congr
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ha, hc, ← hj, ← hi, HTuple.numel]
  · apply getElem_nat_congr
    refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, hb, hc, ← hl, ← hj, HTuple.numel]

/-- At identity views, `View.batchMatMul` is the `Tensor` batched product. -/
theorem batchMatMul_toView (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L)) :
    View.batchMatMul A.toView.toView B.toView.toView = A.batchMatMul B := by
  ext ⟨s, i, l⟩
  rw [getElem_batchMatMul_toView]
  exact (getElem_batchMatMul A B s i l).symm

end BatchMatMul

section ConjTransposeMatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `Aᴴ B` at identity views is `∑ j, star A[j, i] * B[j, l]`. -/
theorem getElem_conjTransposeMatMul_toView (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : I) (l : L) :
    (View.conjTransposeMatMul A.toView.toView B.toView.toView)[i, l] =
      ∑ j : J, star (A[j, i]) * B[j, l] := by
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  rw [getElem_eq_getElem_flat]
  simp only [View.conjTransposeMatMul, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  obtain ⟨a, ha⟩ : ∃ a : FinHTuple ishape, a.val.rowMajorIndex ishape = (toFin i).1 :=
    ⟨fromFin (Fin.cast hi (toFin i)), by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : FinHTuple lshape, b.val.rowMajorIndex lshape = (toFin l).1 :=
    ⟨fromFin (Fin.cast hl (toFin l)), by simp⟩
  have hw :
      (toFin (i, l)).1 = (toFin ((⟨h(), trivial⟩ : FinHTuple h()).prod (a.prod b)) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ha, hb, ← hl]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, get_tensorGemmNew]
  simp only [starIf_true, starIf_false, one_mul, FinHTupleMap.eval_unitBatch]
  rw [← FinHTuple.sum_fromFin jshape]
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [← IndexType.sum_fromFin (fun j => star (A[(j, i)]) * B[(j, l)]), ← Fin.sum_congr' _ hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) (congrArg star ?_) ?_ <;> apply getElem_nat_congr
  · refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, ha, ← hi]
  · refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, hb, ← hl]

/-- Entry `(i, l)` of the `View` product `A Bᴴ` at identity views is `∑ j, A[i, j] * star B[l, j]`. -/
theorem getElem_matMulConjTranspose_toView (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : I) (l : L) :
    (View.matMulConjTranspose A.toView.toView B.toView.toView)[i, l] =
      ∑ j : J, A[i, j] * star (B[l, j]) := by
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  rw [getElem_eq_getElem_flat]
  simp only [View.matMulConjTranspose, Tensor.toView, flat_ofFlat, getElem_nat_reindex]
  obtain ⟨a, ha⟩ : ∃ a : FinHTuple ishape, a.val.rowMajorIndex ishape = (toFin i).1 :=
    ⟨fromFin (Fin.cast hi (toFin i)), by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : FinHTuple lshape, b.val.rowMajorIndex lshape = (toFin l).1 :=
    ⟨fromFin (Fin.cast hl (toFin l)), by simp⟩
  have hw :
      (toFin (i, l)).1 = (toFin ((⟨h(), trivial⟩ : FinHTuple h()).prod (a.prod b)) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ha, hb, ← hl]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, get_tensorGemmNew]
  simp only [starIf_true, starIf_false, one_mul, FinHTupleMap.eval_unitBatch]
  rw [← FinHTuple.sum_fromFin jshape]
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank)
  rw [← IndexType.sum_fromFin (fun j => A[(i, j)] * star (B[(l, j)])), ← Fin.sum_congr' _ hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) ?_ (congrArg star ?_) <;> apply getElem_nat_congr
  · refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, ha, ← hj]
  · refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, hb, ← hj]

/-- At identity views, the `View` product `Aᴴ B` is the `Tensor` product. -/
theorem conjTransposeMatMul_toView (A : Tensor R (J × I)) (B : Tensor R (J × L)) :
    View.conjTransposeMatMul A.toView.toView B.toView.toView = A.conjTransposeMatMul B := by
  ext ⟨i, l⟩
  rw [getElem_conjTransposeMatMul_toView]
  exact (getElem_conjTransposeMatMul A B i l).symm

/-- At identity views, the `View` product `A Bᴴ` is the `Tensor` product. -/
theorem matMulConjTranspose_toView (A : Tensor R (I × J)) (B : Tensor R (L × J)) :
    View.matMulConjTranspose A.toView.toView B.toView.toView = A.matMulConjTranspose B := by
  ext ⟨i, l⟩
  rw [getElem_matMulConjTranspose_toView]
  exact (getElem_matMulConjTranspose A B i l).symm

end ConjTransposeMatMul

end NumLean.Tensor.View
