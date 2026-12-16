/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Operations
public import NumLean.Tensor.HasFlatReprLemmas
public import NumLean.Tensor.ViewLemmas
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Mathlib.Analysis.SpecialFunctions.ExpLog

/-!
# Lemmas of the operations on tensors

The theorems about `Tensor/Operations.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `getElem_curry` (`x.curry[i][j] = x[(i, j)]`), `getElem_uncurry`, and the `rfl` simp lemmas
  `curry_uncurry`, `uncurry_curry`;
* `getElem_push_castSucc`, `getElem_push_last`, `getElem_append_castAdd`, `getElem_append_natAdd`,
  `getElem_appendRows_castAdd`, `getElem_appendRows_natAdd`: the old entries keep their indices
  and the new ones are at `Fin.last`, `Fin.natAdd`;
* `getElem_transpose`, `transpose_transpose`;
* `getElem_ofReal`, `getElem_re`, `getElem_im`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

/-! ## Tensors of tensors -/

section Curry

variable {X : Type u} {I : Type v} {J : Type w}
    {Ks : Type} {K nX nI nJ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

@[simp] theorem data_curry [IndexType I nI] [IndexType J nJ] (x : X^[I, J]) :
    x.curry.data = x.data := rfl

@[simp] theorem data_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.data = x.data := rfl

@[simp] theorem curry_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.curry = x := rfl

@[simp] theorem uncurry_curry [IndexType I nI] [IndexType J nJ] (x : X^[I, J]) :
    x.curry.uncurry = x := rfl

/-- Entry `j` of row `i` of `x.curry` is the entry `(i, j)` of `x`. -/
@[simp] theorem getElem_curry [IndexType I nI] [IndexType J nJ] (x : X^[I, J]) (i : I)
    (j : J) : x.curry[i][j] = x[(i, j)] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  simp only [getElem_eq_get, Tensor.get, HasFlatRepr.get, readBlock]
  rw [ArrayType.get_ofFn]
  refine ArrayType.get_congr _ ?_ _ _
  simp only [offset, flatLength_eq_mul, IndexType.toFin_prod, finProdFinEquiv_apply_val]
  ring

/-- Entry `(i, j)` of `x.uncurry` is entry `j` of the entry `i` of `x`. -/
@[simp] theorem getElem_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I)
    (i : I) (j : J) : x.uncurry[(i, j)] = x[i][j] := by
  rw [← getElem_curry, curry_uncurry]

end Curry

/-! ## Growing a tensor along its leading axis -/

section Append

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

variable {m n nJ : Nat} {J : Type v'} [IndexType J nJ]

@[simp]
theorem data_push (xs : X^[n]) (x : X) :
    (xs.push x).data = HasFlatRepr.push xs.data x := rfl

@[simp]
theorem data_append (xs : X^[m]) (ys : X^[n]) :
    (xs.append ys).data = ArrayType.append xs.data ys.data := rfl

@[simp]
theorem data_appendRows (xs : X^[m, J]) (ys : X^[n, J]) :
    (xs.appendRows ys).data = ArrayType.append xs.data ys.data := rfl

omit [HasDefaultFlatRepr X Ks] in
/-- `HasFlatRepr.get` at the offset `size xs.data + off` of an appended storage reads `ys` at
`off`. -/
private theorem get_append_offset (xs ys : Ks) (off off' : Nat)
    (h : off = ArrayType.size xs + off') (hoff : off + nX ≤ ArrayType.size (ArrayType.append xs ys))
    (hoff' : off' + nX ≤ ArrayType.size ys) :
    HasFlatRepr.get (X := X) (ArrayType.append xs ys) off hoff =
      HasFlatRepr.get (X := X) ys off' hoff' := by
  subst h
  have hs : ArrayType.size xs ≤ ArrayType.size xs + off' := Nat.le_add_right _ _
  rw [HasFlatRepr.get_append_right _ _ _ hs (by rw [ArrayType.size_append] at hoff; exact hoff)]
  simp only [Nat.add_sub_cancel_left]

theorem getElem_push_castSucc (xs : X^[n]) (x : X) (i : Fin n) :
    (xs.push x)[i.castSucc] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  exact HasFlatRepr.get_push_lt _ _ _ _

theorem getElem_push_last (xs : X^[n]) (x : X) :
    (xs.push x)[Fin.last n] = x := by
  rw [getElem_eq_get, get]
  simp only [offset, data_push, IndexType.toFin]
  have key : ∀ (off : Nat) (h : off = ArrayType.size xs.data) hh,
      HasFlatRepr.get (HasFlatRepr.push xs.data x) off hh = x := by
    intro off h hh; subst h; exact HasFlatRepr.get_push_eq _ _
  exact key _ (by simp [xs.size_data]) _

theorem getElem_append_castAdd (xs : X^[m]) (ys : X^[n]) (i : Fin m) :
    (xs.append ys)[i.castAdd n] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  exact HasFlatRepr.get_append_left _ _ _ _

theorem getElem_append_natAdd (xs : X^[m]) (ys : X^[n]) (j : Fin n) :
    (xs.append ys)[j.natAdd m] = ys[j] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp [Fin.natAdd, Nat.add_mul]

theorem getElem_appendRows_castAdd (xs : X^[m, J]) (ys : X^[n, J])
    (i : Fin m) (j : J) :
    (xs.appendRows ys)[(i.castAdd n, j)] = xs[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  exact HasFlatRepr.get_append_left _ _ _ (offset_add_width_le_size xs (i, j))

theorem getElem_appendRows_natAdd (xs : X^[m, J]) (ys : X^[n, J])
    (i : Fin n) (j : J) :
    (xs.appendRows ys)[(i.natAdd m, j)] = ys[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp only [offset, IndexType.toFin, Fin.natAdd]
  ring

end Append

/-! ## The transpose of a matrix -/

section Transpose

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

section Lemmas

omit [HasDefaultFlatRepr R Rs] in
/-- Entry `(a, b)` of the swap view of `B` reads `B` at `(b, a)`. -/
@[simp]
theorem index_mkView_swapLayout {X : Type*} {nX : ℕ} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {m n : ℕ} (B : X^[m, n]) (a : Fin n) (b : Fin m) :
    (B.mkView (Layout.swap h(n) h(m)) (J := Fin n × Fin m)).index (a, b) = (b, a) := by
  simp only [View.index, Tensor.mkView, TensorIndexType.fromFinHTuple, Equiv.symm_apply_eq]
  apply FinHTuple.Lemmas.ext
  simp [FinHTupleMap.Lemmas.evalFin_val, TensorIndexType.toFinHTuple, TensorIndexTypeOfRank.tensorEquiv,
    FinHTuple.prodEquiv, FinHTuple.equivFin, IndexType.equivFin]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transpose (A : R^[I, J]) (i : I) (j : J) : A.transpose[j, i] = A[i, j] := by
  have hji : (fromFin (Fin.cast rfl (toFin (j, i))) : Fin nJ × Fin nI) = (toFin j, toFin i) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨rfl, rfl⟩
  have hij : (fromFin (Fin.cast rfl (toFin (toFin i, toFin j))) : I × J) = (i, j) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨IndexType.fromFin_toFin i, IndexType.fromFin_toFin j⟩
  rw [transpose, getElem_reindex, hji, View.getElem_extract, index_mkView_swapLayout, Tensor.mkView,
    getElem_reindex, hij]

@[simp]
theorem transpose_transpose (A : R^[I, J]) : A.transpose.transpose = A := by
  ext ⟨i, j⟩
  rw [getElem_transpose, getElem_transpose]

section TransposeBlocks

universe u

variable {X : Type u} {Ks K : Type} {nX : ℕ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transposeBlocks (A : X^[I, J]) (i : I) (j : J) :
    A.transposeBlocks[j, i] = A[i, j] := by
  simp only [transposeBlocks, getElem_ofFn]

/-- At a scalar entry `transposeBlocks` is `transpose`. -/
theorem transposeBlocks_eq_transpose (A : R^[I, J]) : A.transposeBlocks = A.transpose := by
  ext ⟨j, i⟩
  rw [getElem_transposeBlocks, getElem_transpose]

end TransposeBlocks

end Lemmas

end Transpose

/-! ## Real embedding, real and imaginary parts -/

section RealImag

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
  {I : Type v} {nI : Nat} [IndexType I nI]

@[simp] theorem getElem_ofReal (x : Tensor R I) (i : I) :
    (ofReal (K := K) x)[i] = RCOps.make x[i] 0 := by
  simp [getElem_eq_get, get, ofReal, offset, HasFlatRepr.get]

@[simp] theorem getElem_re (z : Tensor K I) (i : I) : (re z)[i] = RCOps.re z[i] := by
  simp [getElem_eq_get, get, re, offset, HasFlatRepr.get]

@[simp] theorem getElem_im (z : Tensor K I) (i : I) : (im z)[i] = RCOps.im z[i] := by
  simp [getElem_eq_get, get, im, offset, HasFlatRepr.get]

end RealImag

end NumLean.Tensor.Lemmas
