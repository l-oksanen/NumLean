/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.View

/-!
# Lemmas about views

The laws of `Tensor/View.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `InjectiveView.add_toView`, `add_tensor_toView`, `sub_toView`, `sub_tensor_toView`: the `+` and `-`
  of an injective view with another view or tensor are the ones with its `View`;
* `View.data_toView`, `View.data_mkView`, `View.index_toView`: the data of the identity view and of
  a view by a layout, and the index `View.index` of the identity view;
* `View.getElem_extract`, `InjectiveView.getElem_set` and `InjectiveView.getElem_set_ne`: the
  entries of the copy of a view and of a view written into an injective view. They need the index
  types to be flat-indexed row-major (`TensorIndexType.RowMajor`).
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

section BasicOperations

variable
    {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [RingOps R] [Star R]
    [TensorRingOps Rs R]
    {X : Type*} {nX} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

open TensorRingOps

@[simp]
theorem InjectiveView.add_toView (x : InjectiveView X J I) (y : InjectiveView X J L) :
  x + y = x + y.toView := rfl

@[simp]
theorem InjectiveView.add_tensor_toView (x : InjectiveView X J I) (y : Tensor X J) :
  x + y = x + y.asView := rfl

@[simp]
theorem InjectiveView.sub_toView (x : InjectiveView X J I) (y : InjectiveView X J L) :
  x - y = x - y.toView := rfl

@[simp]
theorem InjectiveView.sub_tensor_toView (x : InjectiveView X J I) (y : Tensor X J) :
  x - y = x - y.asView := rfl

end BasicOperations

section Entries

/-! ### Entries of a view

Entry `j` of the view reads `v.data[v.index j]` (`View.index`, in `Tensor/View.lean`), and
`View.getElem_extract` says that entry `j` of the copy `v.extract` is `v.data[v.index j]`. Writing
`src` into an injective view `dst` puts `src.data[src.index j]` at `dst.toView.index j`
(`InjectiveView.getElem_set`) and leaves every index that `dst` does not read unchanged
(`InjectiveView.getElem_set_ne`). The lemmas need the index types to be flat-indexed row-major
(`TensorIndexType.RowMajor`), because `View.flatLayout` linearizes the view row-major while `toFin`
follows the index type's own layout.
-/

variable
    {R : Type} {Rs : Type} [ArrayType Rs R]
    {X : Type*} {nX} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

namespace View

open NumLean.Tensor.View

/-- The data of the identity view of `x` is `x`. -/
@[simp]
theorem data_toView (x : Tensor X I) : x.asView.data = x := rfl

/-- The data of a view made by `Tensor.mkView` is the tensor it was made from. -/
@[simp]
theorem data_mkView (x : Tensor X I) {r} {shape : Shape r} (layout : Layout shape ishape)
    {J} [IndexType J nJ] [IndexTypeOfShape shape J] [TensorIndexType J nJ r shape] :
    (x.mkView layout (J := J)).data = x := rfl

/-- The identity view of a tensor reads entry `i` at index `i`. -/
@[simp]
theorem index_toView (x : Tensor X I) (i : I) : x.asView.index i = i := by
  simp only [index, Tensor.asView, Tensor.toView, FinHTupleMap.evalFin, FinHTupleMap.Lemmas.id_eval]
  exact TensorIndexType.fromFinHTuple_toFinHTuple i

/-- The tuple of `jshape.prod h(nX)` at the flat position of component `c` of entry `j` is the
tuple of `j` followed by `c`, when `J` is flat-indexed row-major. -/
private theorem val_fromFin_flatPosition [TensorIndexType.RowMajor J nJ jrank jshape] (j : J)
    (c : ℕ) (hc : c < nX) (k : Fin (jshape.prod h(nX)).numel) (hk : k.val = (toFin j).1 * nX + c) :
    (fromFin k : FinHTuple (jshape.prod h(nX))).val
      = .prod (TensorIndexType.toFinHTuple j).val h(c) := by
  let t : FinHTuple (jshape.prod h(nX)) :=
    ⟨.prod (TensorIndexType.toFinHTuple j).val h(c), ⟨(TensorIndexType.toFinHTuple j).2, hc⟩⟩
  have hkt : k = toFin t := by
    ext
    change k.val = HTuple.rowMajorIndex _ _
    simp [t, HTuple.rowMajorIndex, hk, TensorIndexType.RowMajor.toFin_eq_rowMajorIndex j,
      TensorIndexType.toFinHTuple]
    ring
  rw [hkt, IndexType.fromFin_toFin]

/-- The flat layout of a view maps component `c` of entry `j` to the flat position of component `c`
of the entry `v.index j` of `v.data`, when `I` is flat-indexed row-major. -/
private theorem flatLayout_eval_prod [TensorIndexType.RowMajor I nI irank ishape] (v : View X J I)
    (j : J) (c : ℕ) :
    (v.flatLayout (.prod (TensorIndexType.toFinHTuple j).val h(c)) : Nat)
      = (toFin (v.index j)).1 * nX + c := by
  simp only [flatLayout, FinHTupleMap.Lemmas.eval_cast, FinHTupleMap.linearizeRowMajor,
    FinHTupleMap.Lemmas.eval_comp, FinHTupleMap.Lemmas.eval_pair, FinHTupleMap.Lemmas.id_eval,
    FinHTupleMap.Lemmas.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex, index, TensorIndexType.RowMajor.toFin_eq_rowMajorIndex (I := I),
    TensorIndexType.fromFinHTuple, FinHTupleMap.Lemmas.evalFin_val]
  ring

/-- Entry `j` of the copy `v.extract` of a view is the entry of `v.data` at `v.index j`. Both index
types must be flat-indexed row-major (`TensorIndexType.RowMajor`: `Unit`, `Fin n`, `FinHTuple`
and their products). -/
@[simp]
theorem getElem_extract [HasDefaultFlatRepr R Rs] [TensorIndexType.RowMajor J nJ jrank jshape]
    [TensorIndexType.RowMajor I nI irank ishape] (v : View X J I) (j : J) :
    v.extract[j] = v.data[v.index j] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  simp only [extract, flat_ofFlat]
  rw [getElem_nat_eq_getElem_toVector, getElem_toVector, getElem_ofFn, ← getElem_eq_get,
    getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  dsimp only
  rw [val_fromFin_flatPosition j c hc _ (by simp; rfl), flatLayout_eval_prod]

end View

namespace InjectiveView

open NumLean.Tensor.InjectiveView

/-- Writing `src` into the injective view `dst` puts entry `j` of `src` at the index of `dst.data`
that entry `j` of `dst` reads. `I` and `L` must be flat-indexed row-major
(`TensorIndexType.RowMajor`). -/
@[simp]
theorem getElem_set [HasDefaultFlatRepr R Rs] [TensorType Rs]
    [TensorIndexType.RowMajor I nI irank ishape] [TensorIndexType.RowMajor L nL lrank lshape]
    (dst : InjectiveView X J I) (src : View X J L) (j : J) :
    (dst.set src).data[dst.toView.index j] = src.data[src.index j] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  let t : FinHTuple (jshape.prod h(nX)) :=
    ⟨.prod (TensorIndexType.toFinHTuple j).val h(c), ⟨(TensorIndexType.toFinHTuple j).2, hc⟩⟩
  have hdst := View.flatLayout_eval_prod dst.toView j c
  have hsrc := View.flatLayout_eval_prod src j c
  simp only [InjectiveView.set, flat_ofFlat]
  have hmem := FinHTupleMap.Lemmas.mem_rangeNat_of_eval_eq _ t hdst
  simp only [TensorType.getElem_copySlice, hmem, ↓reduceDIte,
    FinHTupleMap.Lemmas.rangeNatInv_eq_of_eval_eq _ (InjectiveView.injective_flatLayout dst) t hdst]
  exact getElem_nat_congr _ hsrc _ _

/-- Writing into the injective view `dst` leaves every index of `dst.data` that no entry of `dst`
reads unchanged. `I` must be flat-indexed row-major (`TensorIndexType.RowMajor`). -/
@[simp]
theorem getElem_set_ne [HasDefaultFlatRepr R Rs] [TensorType Rs]
    [TensorIndexType.RowMajor I nI irank ishape]
    (dst : InjectiveView X J I) (src : View X J L) (i : I)
    (hi : ∀ j : J, dst.toView.index j ≠ i) :
    (dst.set src).data[i] = dst.data[i] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  simp only [InjectiveView.set, flat_ofFlat]
  have hmem : (toFin i).1 * nX + c ∉ dst.toView.flatLayout.rangeNat := by
    rintro ⟨⟨t, ht⟩, heq⟩
    cases t with | prod a b => cases b with | leaf b =>
    let j : J := TensorIndexType.fromFinHTuple ⟨a, ht.1⟩
    have hj : (TensorIndexType.toFinHTuple j).val = a := by simp [j]
    have hpos := View.flatLayout_eval_prod dst.toView j b
    rw [hj] at hpos
    have hb : b < nX := ht.2
    have heq' : (toFin (dst.toView.index j)).1 * nX + b = (toFin i).1 * nX + c :=
      hpos.symm.trans heq
    have hblock := congrArg (· / nX) heq'
    simp only [Nat.mul_add_div_of_lt hb, Nat.mul_add_div_of_lt hc] at hblock
    exact hi j ((IndexType.equivFin (I := I)).injective (Fin.ext hblock))
  simp only [TensorType.getElem_copySlice, hmem, ↓reduceDIte]

end InjectiveView

end Entries

end NumLean.Tensor.Lemmas
