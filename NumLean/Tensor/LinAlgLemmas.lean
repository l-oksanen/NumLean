/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.LinAlg
public import NumLean.Tensor.ViewLemmas
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Tensor.Algebra.EquivLemmas
public import NumLean.Tensor.Internal.ProductEntries

/-!
# Lemmas of linear algebra on tensors and views

The theorems about `Tensor/LinAlg.lean`, in the namespace `NumLean.Tensor.Lemmas`: the entry formulas
of the tensor products (`getElem_matMul`, …) and their zero laws and matrix images, and the
equations of the view products at identity views with the tensor products (`matMul_toView`, …).
All in exact arithmetic (`CommRing R` with `LawfulTensorRingOps`).
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

/-! ## Entries of the products of tensors

The entry lemmas of the `Tensor` products, in exact arithmetic (`CommRing R` with
`LawfulTensorRingOps`), and the equations that follow from them. Every entry lemma of the file is
`@[simp]`, as are the zero laws and the matrix images; only `sum_eq_sum` is not. The lemmas:

* `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul`, `getElem_outer`, `sum_eq_sum`: the
  entry formulas `∑ j, A[i, j] * x[j]`, …, read from the fresh-output kernels through
  `getElem_gemvOut_eq_sum` and `getElem_gemmOutUnit_eq_sum` and the operand reads of
  `Tensor/Internal/ProductEntries.lean`;
* `matVecMul_zero_right/left`, `vecMatMul_zero_right/left`, `matMul_zero_right/left`;
* `matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`: the matrix images of the products
  are Mathlib's `mulVec`, `vecMul` and `*` (`Tensor/Algebra/Equiv.lean`);
* the entries of the batched and conjugated products in the `x[b, i, j]` form
  (`getElem_batchMatMul`, `getElem_batchMatMulSharedLeft/Right`, `getElem_conjTransposeMatMul`,
  `getElem_matMulConjTranspose`) and the matrix images `matrixEquiv_conjTransposeMatMul` and
  `matrixEquiv_matMulConjTranspose`. The index part is shared with the other fresh-output
  products (`Tensor/Internal/ProductEntries.lean`): `getElem_gemmOut_eq_sum` and
  `getElem_gemmOutUnit_eq_sum` give the entry of the cast batched and unbatched `tensorGemmNew`
  output as a sum over `J` at the operand layouts, for any conjugation flags, and the operand reads
  (`getElem_flat_batchRowMajor_cast`, `getElem_flat_sharedRowMajor_cast`,
  `getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`) turn the summands into tensor
  entries. -/

section Products

open TensorRingOps

section MatrixEquiv

variable
    {R : Type} {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]
    {L nL} [IndexType L nL]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. -/
@[simp]
theorem getElem_matVecMul [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_gemvOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_rowMajor_cast,
    getElem_flat_id_cast]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. -/
@[simp]
theorem getElem_vecMatMul [Fintype I] (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  simp only [VMul.vmul, vecMatMul]
  rw [getElem_gemvOut_eq_sum (J := I)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_colMajor_cast,
    getElem_flat_id_cast]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. -/
@[simp]
theorem getElem_matMul [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  simp only [VMul.vmul, matMul]
  rw [getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_rowMajor_cast]

@[simp]
theorem matVecMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R J) = 0 := by
  let := IndexType.fintype J
  ext i; simp

@[simp]
theorem matVecMul_zero_left (x : Tensor R J) : (0 : Tensor R (I × J)) *ᵥ x = 0 := by
  let := IndexType.fintype J
  ext i; simp

@[simp]
theorem vecMatMul_zero_right (x : Tensor R I) : x *ᵥ (0 : Tensor R (I × J)) = 0 := by
  let := IndexType.fintype I
  ext j; simp

@[simp]
theorem vecMatMul_zero_left (A : Tensor R (I × J)) : (0 : Tensor R I) *ᵥ A = 0 := by
  let := IndexType.fintype I
  ext j; simp

@[simp]
theorem matMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R (J × L)) = 0 := by
  let := IndexType.fintype J
  refine Tensor.Lemmas.ext fun (i, l) => ?_; simp

@[simp]
theorem matMul_zero_left (B : Tensor R (J × L)) : (0 : Tensor R (I × J)) *ᵥ B = 0 := by
  let := IndexType.fintype J
  refine Tensor.Lemmas.ext fun (i, l) => ?_; simp

/-- The sum of all entries of a tensor is the `Finset` sum of its entries. -/
theorem sum_eq_sum [Fintype I] (x : Tensor R I) : x.sum = ∑ i : I, x[i] := by
  unfold Tensor.sum
  rw [tensorSum_eq_sum, ← IndexType.sum_fromFin (I := FinHTuple h(nI)) (n := nI)
      (fun i : FinHTuple h(nI) => (x.reindex (J := Fin nI) rfl)[Layout.id h(nI) i.val]),
    ← IndexType.sum_fromFin (I := I) (n := nI) (fun i => x[i])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] := by
    rw [Tensor.Lemmas.getElem_reindex]
    simp [IndexType.toFin]
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat] at h
  refine Eq.trans (getElem_nat_congr _ (layout_id_fromFin nI j) _ j.2) h

/-- Entry `(i, j)` of `x.outer y` is `x[i] * y[j]`. -/
@[simp]
theorem getElem_outer (x : Tensor R I) (y : Tensor R J) (i : I) (j : J) :
    (x.outer y)[i, j] = x[i] * y[j] := by
  unfold Tensor.outer
  refine (getElem_matMul _ _ i j).trans ?_
  rw [Fin.sum_univ_one, getElem_reindex, getElem_reindex]
  have hx : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin (i, (0 : Fin 1)))) : I) = i :=
    fun h => by
      have : Fin.cast h (IndexType.toFin (i, (0 : Fin 1))) = IndexType.toFin i := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  have hy : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin ((0 : Fin 1), j))) : J) = j :=
    fun h => by
      have : Fin.cast h (IndexType.toFin ((0 : Fin 1), j)) = IndexType.toFin j := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  rw [hx, hy]

@[simp]
theorem matrixEquiv_mulVec [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J) :
    linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem matrixEquiv_vecMul [Fintype I] (A : Tensor R (I × J)) (x : Tensor R I) :
    linearEquivFun (x *ᵥ A) = Matrix.vecMul (linearEquivFun x) (matrixEquiv A) := by
  funext j
  simp [Matrix.vecMul, dotProduct]

@[simp]
theorem matrixEquiv_mul [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L)) :
    matrixEquiv (A *ᵥ B) = matrixEquiv A * matrixEquiv B := by
  ext i l
  simp [Matrix.mul_apply]

/-- The matrix of the transpose of a matrix tensor is the transpose of its matrix. -/
theorem matrixEquiv_transpose (A : Tensor R (I × J)) :
    matrixEquiv A.transpose = (matrixEquiv A).transpose := by
  ext j i
  simp [getElem_transpose]

end MatrixEquiv

section BatchMatMul

variable {Rs : Type} {R : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    {I J L S : Type*} {nI nJ nL nS : Nat}
    [IndexType I nI] [IndexType J nJ] [IndexType L nL] [IndexType S nS]

/-- Entry `(s, i, l)` of `batchMatMul A B` is `∑ j, A[s, i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMul [Fintype J] (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMul A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[s, j, l] := by
  rw [batchMatMul, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_batchRowMajor_cast]

/-- Entry `(s, i, l)` of `batchMatMulSharedLeft A B` is `∑ j, A[i, j] * B[s, j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedLeft [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (S × J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedLeft A B)[s, i, l] = ∑ j : J, A[i, j] * B[s, j, l] := by
  rw [batchMatMulSharedLeft, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_sharedRowMajor_cast,
    getElem_flat_batchRowMajor_cast]

/-- Entry `(s, i, l)` of `batchMatMulSharedRight A B` is `∑ j, A[s, i, j] * B[j, l]`. -/
@[simp]
theorem getElem_batchMatMulSharedRight [Fintype J] (A : Tensor R (S × I × J)) (B : Tensor R (J × L))
    (s : S) (i : I) (l : L) :
    (batchMatMulSharedRight A B)[s, i, l] = ∑ j : J, A[s, i, j] * B[j, l] := by
  rw [batchMatMulSharedRight, getElem_gemmOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_batchRowMajor_cast,
    getElem_flat_sharedRowMajor_cast]

/-- Entry `(i, l)` of `Aᴴ B` is `∑ j, star (A[j, i]) * B[j, l]`. -/
@[simp]
theorem getElem_conjTransposeMatMul [Fintype J] (A : Tensor R (J × I)) (B : Tensor R (J × L))
    (i : I) (l : L) :
    (conjTransposeMatMul A B)[i, l] = ∑ j : J, star (A[j, i]) * B[j, l] := by
  rw [conjTransposeMatMul, getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_colMajor_cast,
    getElem_flat_rowMajor_cast]

/-- Entry `(i, l)` of `A Bᴴ` is `∑ j, A[i, j] * star (B[l, j])`. -/
@[simp]
theorem getElem_matMulConjTranspose [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (L × J))
    (i : I) (l : L) :
    (matMulConjTranspose A B)[i, l] = ∑ j : J, A[i, j] * star (B[l, j]) := by
  rw [matMulConjTranspose, getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_true, starIf_false, one_mul, HTuple.Lemmas.getElem_leaf, getElem_flat_rowMajor_cast,
    getElem_flat_colMajor_cast]

open Matrix in
/-- The matrix image of `Aᴴ B` is the product `(matrixEquiv A)ᴴ * matrixEquiv B`. -/
@[simp]
theorem matrixEquiv_conjTransposeMatMul [Fintype J] (A : Tensor R (J × I)) (B : Tensor R (J × L)) :
    matrixEquiv (conjTransposeMatMul A B) = (matrixEquiv A)ᴴ * matrixEquiv B := by
  ext i l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

open Matrix in
/-- The matrix image of `A Bᴴ` is the product `matrixEquiv A * (matrixEquiv B)ᴴ`. -/
@[simp]
theorem matrixEquiv_matMulConjTranspose [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (L × J)) :
    matrixEquiv (matMulConjTranspose A B) = matrixEquiv A * (matrixEquiv B)ᴴ := by
  ext i l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

end BatchMatMul

end Products

/-! ## View products at `toView` operands

The `View` products `View.vecMatMul` and `View.matVecMul` run the fresh-output gemv kernel
`tensorGemvNew`, and `View.matMul` and `View.batchMatMul` the fresh-output gemm kernel
`tensorGemmNew`, at `α = 1` on the
layouts of their operands (`Tensor/View.lean`). At the identity views
`x.asView` of tensors they are the `Tensor` products, in exact arithmetic (`[CommRing R]`
with `LawfulTensorRingOps`):

* `getElem_vecMatMul_toView`, `getElem_matVecMul_toView`, `getElem_matMul_toView`: the entry
  formulas `∑ i, x[i] * A[i, j]`, `∑ j, A[i, j] * y[j]` and `∑ j, A[i, j] * B[j, l]`;
* `vecMatMul_toView : View.vecMatMul x.asView A.asView = x *ᵥ A`,
  `matVecMul_toView : View.matVecMul A.asView y.asView = A *ᵥ y` and
  `matMul_toView : View.matMul A.asView B.asView = A *ᵥ B`, from the entry formulas
  and `getElem_vecMatMul`/`getElem_matVecMul`/`getElem_matMul` (`Tensor/LinAlgLemmas.lean`);
* `getElem_batchMatMul_toView`: the entry formula `∑ j, A[s, i, j] * B[s, j, l]` of the batched
  product `View.batchMatMul`, and `batchMatMul_toView : View.batchMatMul A.asView
  B.asView = A.batchMatMul B`, from it and `getElem_batchMatMul`
  (`Tensor/LinAlgLemmas.lean`);
* `getElem_conjTransposeMatMul_toView`, `getElem_matMulConjTranspose_toView`: the entry formulas
  `∑ j, star A[j, i] * B[j, l]` and `∑ j, A[i, j] * star B[l, j]` of `View.conjTransposeMatMul`
  and `View.matMulConjTranspose`, which read the transposed operand through the swap of its two
  axes with the conjugation flag of the kernel, and `conjTransposeMatMul_toView`,
  `matMulConjTranspose_toView`, the equations with the `Tensor` products
  (`getElem_conjTransposeMatMul`, `getElem_matMulConjTranspose`).

The `Tensor` products (`Tensor/LinAlg.lean`) call the same kernels, but on their own operand
layouts (cast row- and column-major layouts instead of the linearized view layouts), which agree
with these only entrywise; the equations are therefore proved through the entry formulas
`getElem_tensorGemvNew`/`getElem_tensorGemmNew`, in exact arithmetic. The output position and the sum over
the summed index type are shared by the six entry formulas (the private
`getElem_viewGemvOut_eq_sum`, `getElem_viewGemmOutUnit_eq_sum`, `getElem_viewGemmOut_eq_sum`, at
the tuples `rowMajorTuple i` of the canonical shapes); each proof then only reads the two operands. -/

section ViewProducts

namespace View

open NumLean.Tensor.View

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
  simp only [FinHTupleMap.linearizeRowMajor, FinHTupleMap.Lemmas.eval_comp, FinHTupleMap.Lemmas.eval_prod,
    FinHTupleMap.Lemmas.eval_snd, FinHTupleMap.Lemmas.eval_fst, FinHTupleMap.Lemmas.id_eval,
    FinHTupleMap.Lemmas.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex]

/-- The matrix layout of `View.matVecMul` at an identity view: for the result index `t` and the
summation index `s` it reads the row-major position of `(t, s)`. -/
private theorem eval_id_linearize_prod (t : HTuple Nat irank) (s : HTuple Nat jrank) :
    (((Layout.id (ishape.prod jshape)).linearizeRowMajor (t.prod s) : HTuple Nat .leaf) : Nat) =
      s.rowMajorIndex jshape + jshape.numel * t.rowMajorIndex ishape := by
  simp only [FinHTupleMap.linearizeRowMajor, FinHTupleMap.Lemmas.eval_comp, FinHTupleMap.Lemmas.id_eval,
    FinHTupleMap.Lemmas.eval_rowMajorMap]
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
private theorem sum_rowMajorTuple [Fintype J] {M : Type*} [AddCommMonoid M] (f : FinHTuple jshape → M) :
    ∑ j : J, f (rowMajorTuple j) = ∑ k : FinHTuple jshape, f k :=
  Fintype.sum_equiv ((IndexType.equivFin (I := J)).trans
    ((finCongr (TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := jrank))).trans
      (FinHTuple.equivFin jshape).symm)) _ _ fun _ => rfl

/-- Entry `i` of a `tensorGemvNew` output over `ishape`, cast to `Tensor R I` as in
`View.matVecMul` and `View.vecMatMul`, is `alpha * ∑ j, op(A)[i, j] * x[j]` at the layouts. -/
private theorem getElem_viewGemvOut_eq_sum [Fintype J] {an xn : Nat} (conjA : Bool) (alpha : R)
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
private theorem getElem_viewGemmOutUnit_eq_sum [Fintype J] {an bn : Nat} (conjA conjB : Bool) (alpha : R)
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
  simp only [FinHTupleMap.Lemmas.eval_unitBatch, FinHTuple.prod, HTuple.Lemmas.snd_prod]
  exact congrArg (alpha * ·) (sum_rowMajorTuple _).symm

/-- Entry `(s, i, l)` of a `tensorGemmNew` output over `sshape`, `ishape`, `lshape`, cast to
`Tensor R (S × I × L)` as in `View.batchMatMul`, is `alpha * ∑ j, op(A)[s, i, j] * op(B)[s, j, l]`
at the layouts. -/
private theorem getElem_viewGemmOut_eq_sum [Fintype J] {an bn : Nat} (conjA conjB : Bool) (alpha : R)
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
theorem getElem_vecMatMul_toView [Fintype I] (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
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
  let := IndexType.fintype I
  ext j
  rw [getElem_vecMatMul_toView, getElem_vecMatMul]

/-- Entry `i` of the `View` product `A *ᵥ y` at identity views is `∑ j, A[i, j] * y[j]`. -/
theorem getElem_matVecMul_toView [Fintype J] (A : Tensor R (I × J)) (y : Tensor R J) (i : I) :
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
  let := IndexType.fintype J
  ext i
  rw [getElem_matVecMul_toView, getElem_matVecMul]

section MatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `A *ᵥ B` at identity views is `∑ j, A[i, j] * B[j, l]`. -/
theorem getElem_matMul_toView [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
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
  let := IndexType.fintype J
  ext ⟨i, l⟩
  rw [getElem_matMul_toView, getElem_matMul]

end MatMul

section BatchMatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]
  {S : Type*} {nS srank sshape} [IndexType S nS] [TensorIndexType S nS srank sshape]

/-- Entry `(s, i, l)` of the `View` product `View.batchMatMul` at identity views is
`∑ j, A[s, i, j] * B[s, j, l]`. -/
theorem getElem_batchMatMul_toView [Fintype J] (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L))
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
  let := IndexType.fintype J
  ext ⟨s, i, l⟩
  rw [getElem_batchMatMul_toView]
  exact (getElem_batchMatMul A B s i l).symm

end BatchMatMul

section ConjTransposeMatMul

variable {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

/-- Entry `(i, l)` of the `View` product `Aᴴ B` at identity views is `∑ j, star A[j, i] * B[j, l]`. -/
theorem getElem_conjTransposeMatMul_toView [Fintype J] (A : Tensor R (J × I)) (B : Tensor R (J × L))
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
theorem getElem_matMulConjTranspose_toView [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (L × J))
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
  let := IndexType.fintype J
  ext ⟨i, l⟩
  rw [getElem_conjTransposeMatMul_toView]
  exact (getElem_conjTransposeMatMul A B i l).symm

/-- At identity views, the `View` product `A Bᴴ` is the `Tensor` product. -/
theorem matMulConjTranspose_toView (A : Tensor R (I × J)) (B : Tensor R (L × J)) :
    View.matMulConjTranspose A.asView B.asView = A.matMulConjTranspose B := by
  let := IndexType.fintype J
  ext ⟨i, l⟩
  rw [getElem_matMulConjTranspose_toView]
  exact (getElem_matMulConjTranspose A B i l).symm

end ConjTransposeMatMul

end View

end ViewProducts

end NumLean.Tensor.Lemmas
