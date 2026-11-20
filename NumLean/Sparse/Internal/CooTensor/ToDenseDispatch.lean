module

public import NumLean.Sparse.Internal.CooTensor.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.ToDenseFormula
public import NumLean.Storage.Internal.IndexArray.WithStorage

/-!
# `CooTensor.Internal.toDense`: the formula and the dispatch

`toDense` is the template of `Storage/Internal/IndexArray/WithStorage.lean`: `toDenseFormula` (the fold of
`condFold`) is the meaning and the cold branch, `toDenseArray` runs the scatter-add kernel (`Kernels.lean`, its law
`getElem_scatterAddKernel` in `KernelsSpec.lean`) on the store of the indices and falls back to the formula where the
kernel gives `none`, and `toDense` is one `withStorage` whose function is one call of `toDenseArray`. The bound of the
positions that the kernel needs is the `Bounded` hypothesis, through the link of the store to the indices; no proof by
assumption is used.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u v

section Dispatch

variable {Ks : Type} {K : Type} [ArrayType Ks K] {nnz : Nat}
  {X : Type u} {I : Type v} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X] [Add X]

/-- The meaning of `CooTensor.toDense`: at `i` the entries `k` with `indices[k] = (toFin i).1` are added in stored
order, from `0`, with the accumulator on the left. The cold branch of the size rule and the fallback of the
kernel. -/
@[noinline] def toDenseFormula (indices : IndexArray nnz) (values : Tensor X (Fin nnz)) : Tensor X I :=
  Tensor.ofFn fun i => condFold indices values (toFin i).1 0

variable {ι : Type} [IndexInteger ι]

/-- The scatter-add kernel on the store `s` of `indices`, as a tensor; the formula where the kernel gives
`none`. -/
@[specialize] def toDenseArray (indices : IndexArray nnz) (hb : indices.Bounded nI)
    (values : Tensor X (Fin nnz)) (s : Store ι) (hs : size s = nnz)
    (hlx : Quot.mk _ (wrap s hs) = indices) : Tensor X I :=
  match scatterAddKernel (I := I) s hs values (toNat_uget_lt_of_entry_lt hlx hb) with
  | some d => d
  | none => toDenseFormula indices values

/-- On the store of `indices`, `toDenseArray` is the formula. -/
theorem toDenseArray_eq (indices : IndexArray nnz) (hb : indices.Bounded nI)
    (values : Tensor X (Fin nnz)) (s : Store ι) (hs : size s = nnz)
    (hlx : Quot.mk _ (wrap s hs) = indices) :
    toDenseArray (I := I) indices hb values s hs hlx = toDenseFormula indices values := by
  unfold toDenseArray
  split
  · rename_i d hd
    have hn := (fit_of_scatterAddKernel_eq_some s hs values _ hd).2.2.2.2
    apply Tensor.Lemmas.ext
    intro i
    rw [getElem_scatterAddKernel s hs values _ hd i, toDenseFormula, Tensor.Lemmas.getElem_ofFn, condFold]
    congr 1
    funext acc k
    rw [(entry_eq_toNat_uget hlx hn k).symm]
    rfl
  · rfl

/-- The dense tensor of the entries `values` at the positions `indices`, added in stored order: the size rule and
one match on the storage of `indices`, whose branch runs `toDenseArray`. The function passed to `withStorage` is
one call. `CooTensor.toDenseImpl`, the run-time body of `CooTensor.toDense`, is this definition. -/
@[inline] def toDense (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz)) :
    Tensor X I :=
  withStorage indices (fun _ => toDenseFormula indices values)
    (fun s hs _ hlx => toDenseArray indices hb values s hs hlx)
    (fun s hs _ hlx => toDenseArray_eq indices hb values s hs hlx)

/-- `toDense` is its formula. -/
theorem toDense_eq (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz)) :
    toDense (I := I) indices hb values = toDenseFormula indices values :=
  withStorage_eq _ _ _ _

/-- The entry at `i` is the fold of the entries at that position, in stored order. -/
theorem getElem_toDense (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz))
    (i : I) :
    (toDense (I := I) indices hb values)[i] = condFold indices values (toFin i).1 0 := by
  rw [toDense_eq, toDenseFormula]
  exact Tensor.Lemmas.getElem_ofFn _ _

end Dispatch

end CooTensor.Internal

end NumLean
