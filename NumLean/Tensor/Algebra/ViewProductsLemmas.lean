module

public import NumLean.Tensor.View
public import NumLean.Tensor.Algebra.ViewProducts
public import NumLean.Data.Tensor.Algebra.Equiv
public import NumLean.Data.Tensor.Algebra.BatchConjMatMul

@[expose] public section

/-!
# View products at `toView` operands

The `View` products `View.vecMatMul` and `View.matVecMul` run the fresh-output gemv kernel
`tensorGemvNew`, and `View.matMul` and `View.batchMatMul` the fresh-output gemm kernel
`tensorGemmNew`, at `α = 1` on the
layouts of their operands (`Data/Tensor/View.lean`). At the identity views
`x.asView` of tensors they are the `Tensor` products, in exact arithmetic (`[CommRing R]`
with `LawfulTensorRingOps`):

* `getElem_vecMatMul_toView`, `getElem_matVecMul_toView`, `getElem_matMul_toView`: the entry
  formulas `∑ i, x[i] * A[i, j]`, `∑ j, A[i, j] * y[j]` and `∑ j, A[i, j] * B[j, l]`;
* `vecMatMul_toView : View.vecMatMul x.asView A.asView = x *ᵥ A`,
  `matVecMul_toView : View.matVecMul A.asView y.asView = A *ᵥ y` and
  `matMul_toView : View.matMul A.asView B.asView = A *ᵥ B`, from the entry formulas
  and `getElem_vecMatMul`/`getElem_matVecMul`/`getElem_matMul` (`Equiv.lean`);
* `getElem_batchMatMul_toView`: the entry formula `∑ j, A[s, i, j] * B[s, j, l]` of the batched
  product `View.batchMatMul`, and `batchMatMul_toView : View.batchMatMul A.asView
  B.asView = A.batchMatMul B`, from it and `getElem_batchMatMul`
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
`getElem_tensorGemvNew`/`getElem_tensorGemmNew`, in exact arithmetic. The output position and the sum over
the summed index type are shared by the six entry formulas (the private
`getElem_viewGemvOut_eq_sum`, `getElem_viewGemmOutUnit_eq_sum`, `getElem_viewGemmOut_eq_sum`, at
the tuples `rowMajorTuple i` of the canonical shapes); each proof then only reads the two operands.
-/

namespace NumLean.Tensor.View

open TensorRingOps

section Helpers

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

variable {irank : Rank} {ishape : Shape irank} {jrank : Rank} {jshape : Shape jrank}

/-- The matrix layout of `View.vecMatMul` at an identity view: for the result index `t` and the
summation index `s` it reads the row-major position of `(s, t)`. -/
private theorem eval_id_comp_swap_linearize (t : HTuple Nat jrank) (s : HTuple Nat irank) :
    ((((Layout.id (ishape.prod jshape)).comp
        (Layout.swap jshape ishape)).linearizeRowMajor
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

section ViewEntries

/-! ### Output positions at the `TensorIndexType` shapes

The View products cast the output of one `tensorGemvNew`/`tensorGemmNew` call over the canonical
shapes `ishape`, `lshape` (and `sshape`) of their index types to `Tensor R I`, `Tensor R (I × L)`
or `Tensor R (S × I × L)`. `rowMajorTuple i` is the tuple of `ishape` at the row-major position of
`i`; the `_eq_sum` lemmas read an entry of the cast output as the kernel law, with the sum over the
summed tuples of `jshape` written over the summed index type `J` (`sum_rowMajorTuple`). `J` does
not occur on the left, so callers name it: `(J := J)`. -/

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]
  {S : Type*} {nS srank sshape} [IndexType S nS] [TensorIndexType S nS srank sshape]

/-- The tuple of the canonical shape `ishape` of `I` at the row-major position `toFin i`. -/
private abbrev rowMajorTuple {I : Type*} {nI : Nat} {irank : Rank} {ishape : HTuple ℕ irank}
    [IndexType I nI] [TensorIndexType I nI irank ishape] (i : I) : FinHTuple ishape :=
  fromFin (Fin.cast (TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)) (toFin i))

/-- The canonical shape of `I` has `nI` entries (`card_eq_numel`, reversed, with `I` explicit for
`simp`). -/
private theorem numel_eq (I : Type*) {nI : Nat} {irank : Rank} {ishape : HTuple ℕ irank}
    [IndexType I nI] [TensorIndexType I nI irank ishape] : ishape.numel = nI :=
  (TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)).symm

/-- A sum over the tuples of `jshape` is the sum over `J` at `rowMajorTuple`. -/
private theorem sum_rowMajorTuple {M : Type*} [AddCommMonoid M] (f : FinHTuple jshape → M) :
    ∑ j : J, f (rowMajorTuple j) = ∑ k : FinHTuple jshape, f k :=
  Fintype.sum_equiv ((IndexType.equivFin (I := J)).trans
    ((finCongr (TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank))).trans
      (FinHTuple.equivFin jshape).symm)) _ _ fun _ => rfl

/-- Entry `i` of a `tensorGemvNew` output over `ishape`, cast to `Tensor R I` as in
`View.matVecMul` and `View.vecMatMul`, is `alpha * ∑ j, op(A)[i, j] * x[j]` at the layouts. -/
private theorem getElem_viewGemvOut_eq_sum {an xn : Nat} (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (ishape.prod jshape) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout jshape h(xn)) (hn : ishape.numel = nI * 1) (i : I) :
    (ofFlat ((tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap).reindex
      (J := Fin (nI * 1)) hn) : Tensor R I)[i] =
      alpha * ∑ j : J, starIf conjA A[amap ((rowMajorTuple i).prod (rowMajorTuple j))] *
        x[xmap (rowMajorTuple j)] := by
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat, getElem_nat_reindex]
  rw [getElem_nat_congr _ (by simp : (toFin i).1 = (toFin (rowMajorTuple i) : Nat)) _ (toFin _).2,
    ← getElem_fin_eq_getElem_nat, getElem_tensorGemvNew]
  exact congrArg (alpha * ·) (sum_rowMajorTuple _).symm

/-- Entry `(i, l)` of a `tensorGemmNew` output with a rank-0 batch over `ishape`, `lshape`, cast
to `Tensor R (I × L)` as in `View.matMul`, `View.conjTransposeMatMul` and
`View.matMulConjTranspose` (whose layouts are `unitBatch`es), is
`alpha * ∑ j, op(A)[i, j] * op(B)[j, l]` at the unbatched layouts. -/
private theorem getElem_viewGemmOutUnit_eq_sum {an bn : Nat} (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (ishape.prod jshape) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (jshape.prod lshape) h(bn))
    (hn : (HTuple.prod h() (ishape.prod lshape)).numel = nI * nL * 1) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap.unitBatch B bmap.unitBatch).reindex
      (J := Fin (nI * nL * 1)) hn) : Tensor R (I × L))[i, l] =
      alpha * ∑ j : J, starIf conjA A[amap ((rowMajorTuple i).prod (rowMajorTuple j))] *
        starIf conjB B[bmap ((rowMajorTuple j).prod (rowMajorTuple l))] := by
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  have hw : (toFin (i, l)).1 =
      (toFin ((⟨h(), trivial⟩ : FinHTuple h()).prod
        ((rowMajorTuple i).prod (rowMajorTuple l))) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ← hl]
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat, getElem_nat_reindex]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, getElem_tensorGemmNew]
  simp only [FinHTupleMap.eval_unitBatch, FinHTuple.prod, HTuple.snd_prod]
  exact congrArg (alpha * ·) (sum_rowMajorTuple _).symm

/-- Entry `(s, i, l)` of a `tensorGemmNew` output over `sshape`, `ishape`, `lshape`, cast to
`Tensor R (S × I × L)` as in `View.batchMatMul`, is `alpha * ∑ j, op(A)[s, i, j] * op(B)[s, j, l]`
at the layouts. -/
private theorem getElem_viewGemmOut_eq_sum {an bn : Nat} (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (sshape.prod (ishape.prod jshape)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (sshape.prod (jshape.prod lshape)) h(bn))
    (hn : (sshape.prod (ishape.prod lshape)).numel = nS * (nI * nL) * 1) (s : S) (i : I) (l : L) :
    (ofFlat ((tensorGemmNew (Ks := Rs) conjA conjB alpha A amap B bmap).reindex
      (J := Fin (nS * (nI * nL) * 1)) hn) : Tensor R (S × I × L))[s, i, l] =
      alpha * ∑ j : J,
        starIf conjA A[amap ((rowMajorTuple s).prod
          ((rowMajorTuple i).prod (rowMajorTuple j)))] *
        starIf conjB B[bmap ((rowMajorTuple s).prod
          ((rowMajorTuple j).prod (rowMajorTuple l)))] := by
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank := lrank)
  have hw : (toFin (s, i, l)).1 =
      (toFin ((rowMajorTuple s).prod ((rowMajorTuple i).prod (rowMajorTuple l))) : Nat) := by
    rw [val_toFin_finHTuple]
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, ← hl, ← hi, HTuple.numel]
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat, getElem_nat_reindex]
  rw [getElem_nat_congr _ hw _ (toFin _).2, ← getElem_fin_eq_getElem_nat, getElem_tensorGemmNew]
  exact congrArg (alpha * ·) (sum_rowMajorTuple _).symm

end ViewEntries

/-- Entry `j` of the `View` product `x *ᵥ A` at identity views is `∑ i, x[i] * A[i, j]`. -/
theorem getElem_vecMatMul_toView (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (View.vecMatMul x.asView A.asView)[j] = ∑ i : I, x[i] * A[i, j] := by
  simp only [View.vecMatMul]
  rw [getElem_viewGemvOut_eq_sum (J := I)]
  simp only [starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, getElem_eq_getElem_flat x, getElem_eq_getElem_flat A]
  congr 1 <;> apply getElem_nat_congr
  · simp
  · refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, numel_eq J]

/-- At identity views, the `View` product `x *ᵥ A` is the `Tensor` product. -/
theorem vecMatMul_toView (x : Tensor R I) (A : Tensor R (I × J)) :
    View.vecMatMul x.asView A.asView = x *ᵥ A := by
  ext j
  rw [getElem_vecMatMul_toView, getElem_vecMatMul]

/-- Entry `i` of the `View` product `A *ᵥ y` at identity views is `∑ j, A[i, j] * y[j]`. -/
theorem getElem_matVecMul_toView (A : Tensor R (I × J)) (y : Tensor R J) (i : I) :
    (View.matVecMul A.asView y.asView)[i] = ∑ j : J, A[i, j] * y[j] := by
  simp only [View.matVecMul]
  rw [getElem_viewGemvOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat y]
  congr 1 <;> apply getElem_nat_congr
  · refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, numel_eq J]
  · simp

/-- At identity views, the `View` product `A *ᵥ y` is the `Tensor` product. -/
theorem matVecMul_toView (A : Tensor R (I × J)) (y : Tensor R J) :
    View.matVecMul A.asView y.asView = A *ᵥ y := by
  ext i
  rw [getElem_matVecMul_toView, getElem_matVecMul]

section MatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `A *ᵥ B` at identity views is `∑ j, A[i, j] * B[j, l]`. -/
theorem getElem_matMul_toView (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (View.matMul A.asView B.asView)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  simp only [View.matMul]
  rw [getElem_viewGemmOutUnit_eq_sum (J := J)]
  simp only [starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1 <;> apply getElem_nat_congr <;> refine (eval_id_linearize_prod _ _).trans ?_ <;>
    simp [toFin, numel_eq J, numel_eq L]

/-- At identity views, the `View` product `A *ᵥ B` is the `Tensor` product. -/
theorem matMul_toView (A : Tensor R (I × J)) (B : Tensor R (J × L)) :
    View.matMul A.asView B.asView = A *ᵥ B := by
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
    (View.batchMatMul A.asView B.asView)[s, i, l] =
      ∑ j : J, A[s, i, j] * B[s, j, l] := by
  simp only [View.batchMatMul]
  rw [getElem_viewGemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  congr 1 <;> apply getElem_nat_congr <;> refine (eval_id_linearize_prod _ _).trans ?_ <;>
    simp [toFin, HTuple.rowMajorIndex, FinHTuple.prod, numel_eq I, numel_eq J, numel_eq L]

/-- At identity views, `View.batchMatMul` is the `Tensor` batched product. -/
theorem batchMatMul_toView (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L)) :
    View.batchMatMul A.asView B.asView = A.batchMatMul B := by
  ext ⟨s, i, l⟩
  rw [getElem_batchMatMul_toView]
  exact (getElem_batchMatMul A B s i l).symm

end BatchMatMul

section ConjTransposeMatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `Aᴴ B` at identity views is `∑ j, star A[j, i] * B[j, l]`. -/
theorem getElem_conjTransposeMatMul_toView (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : I) (l : L) :
    (View.conjTransposeMatMul A.asView B.asView)[i, l] =
      ∑ j : J, star (A[j, i]) * B[j, l] := by
  simp only [View.conjTransposeMatMul]
  rw [getElem_viewGemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) (congrArg star ?_) ?_ <;> apply getElem_nat_congr
  · refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, numel_eq I]
  · refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, numel_eq L]

/-- Entry `(i, l)` of the `View` product `A Bᴴ` at identity views is `∑ j, A[i, j] * star B[l, j]`. -/
theorem getElem_matMulConjTranspose_toView (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : I) (l : L) :
    (View.matMulConjTranspose A.asView B.asView)[i, l] =
      ∑ j : J, A[i, j] * star (B[l, j]) := by
  simp only [View.matMulConjTranspose]
  rw [getElem_viewGemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, View.linearLayout, Tensor.asView, Tensor.toView]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getElem_eq_getElem_flat A, getElem_eq_getElem_flat B]
  refine congrArg₂ (· * ·) ?_ (congrArg star ?_) <;> apply getElem_nat_congr
  · refine (eval_id_linearize_prod _ _).trans ?_
    simp [toFin, numel_eq J]
  · refine (eval_id_comp_swap_linearize _ _).trans ?_
    simp [toFin, numel_eq J]

/-- At identity views, the `View` product `Aᴴ B` is the `Tensor` product. -/
theorem conjTransposeMatMul_toView (A : Tensor R (J × I)) (B : Tensor R (J × L)) :
    View.conjTransposeMatMul A.asView B.asView = A.conjTransposeMatMul B := by
  ext ⟨i, l⟩
  rw [getElem_conjTransposeMatMul_toView]
  exact (getElem_conjTransposeMatMul A B i l).symm

/-- At identity views, the `View` product `A Bᴴ` is the `Tensor` product. -/
theorem matMulConjTranspose_toView (A : Tensor R (I × J)) (B : Tensor R (L × J)) :
    View.matMulConjTranspose A.asView B.asView = A.matMulConjTranspose B := by
  ext ⟨i, l⟩
  rw [getElem_matMulConjTranspose_toView]
  exact (getElem_matMulConjTranspose A B i l).symm

end ConjTransposeMatMul

end NumLean.Tensor.View
