/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Tensor.Internal.Compressed.Entry
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec

/-!
# `SparseVector.Internal.toDense`: the dispatch of the scatter kernel

`toDense p values` is the dense vector with the entry `entry values (p.indices.table.findSorted 0 p.nnz (toFin i).1)`
at the position `i` (`toDenseFormula`), and its code is the template of `Storage/Internal/IndexArray/WithStorage.lean`:

* one `withStorage` on the storage of `p.indices.table`, whose function is one call of `toDenseArray`, at the entry
  type of the storage;
* `toDenseArray` runs the scatter kernel (`Internal/SparseVector/Kernels.lean`) and falls back to the formula
  where it gives `none` (a size or a product that does not fit a `USize`). The bound of the stored positions
  that the kernel needs comes from `p.indices.bounded` through the link of the store to `p.indices.table`, so no proof by
  assumption is used. On the store of `p.indices.table` its `some` result is the formula: a stored position is found
  by the search because the indices are sorted (`findSorted_eq_some_iff`), the entries are pairwise distinct for
  the same reason, and a position that is not stored is `0`. This is `getElem_scatterKernel` of
  `KernelsSpec.lean`, so `toDenseArray_eq`, and by `withStorage_eq` `toDense_eq`.
-/

@[expose] public section

namespace NumLean

universe u v

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

/-- The meaning of `toDense`: the entry at the position `i` is the stored value found by the search, `0` if
there is none. The cold branch of the size rule and the fallback of the kernel. -/
@[noinline] def toDenseFormula (p : Pattern nI) (values : Tensor X (Fin p.nnz)) : Tensor X I :=
  Tensor.ofFn fun i => Tensor.Internal.entry values (p.indices.table.findSorted 0 p.nnz (toFin i).1)

variable {ι : Type} [IndexInteger ι]

/-- The scatter kernel on the store `s` of `p.indices.table`, as a tensor; the formula where the kernel gives
`none`. -/
@[specialize] def toDenseArray (p : Pattern nI) (values : Tensor X (Fin p.nnz)) (s : Store ι)
    (hs : size s = p.nnz) (hlx : Quot.mk _ (wrap s hs) = p.indices.table) : Tensor X I :=
  match scatterKernel (I := I) s hs values (toNat_uget_lt_of_entry_lt hlx p.indices.bounded) with
  | some d => d
  | none => toDenseFormula p values

/-- The stored positions of the store of a sorted pattern are pairwise distinct. -/
theorem uget_injective (p : Pattern nI) (s : Store ι) (hs : size s = p.nnz)
    (hlx : Quot.mk _ (wrap s hs) = p.indices.table) (k k' : USize) (hk : k.toNat < size s)
    (hk' : k'.toNat < size s)
    (h : IndexInteger.toNat (IndexInteger.uget s k hk) = IndexInteger.toNat (IndexInteger.uget s k' hk')) :
    k = k' := by
  rw [toNat_uget_eq_entry hlx, toNat_uget_eq_entry hlx] at h
  have h1 := (IndexArray.Lemmas.findSorted_eq_some_iff p.sorted _ ⟨k.toNat, lt_of_lt_of_eq hk hs⟩).2
    ⟨Nat.zero_le _, lt_of_lt_of_eq hk hs, rfl⟩
  have h2 := (IndexArray.Lemmas.findSorted_eq_some_iff p.sorted _ ⟨k'.toNat, lt_of_lt_of_eq hk' hs⟩).2
    ⟨Nat.zero_le _, lt_of_lt_of_eq hk' hs, h.symm⟩
  have := Option.some.inj (h1.symm.trans h2)
  exact USize.toNat_inj.1 (Fin.mk.inj this)

/-- On the store of `p.indices.table`, `toDenseArray` is the formula. -/
theorem toDenseArray_eq (p : Pattern nI) (values : Tensor X (Fin p.nnz)) (s : Store ι)
    (hs : size s = p.nnz) (hlx : Quot.mk _ (wrap s hs) = p.indices.table) :
    toDenseArray (I := I) p values s hs hlx = toDenseFormula p values := by
  unfold toDenseArray
  split
  · rename_i d hd
    have hn := (fit_of_scatterKernel_eq_some s hs values _ hd).2.2.2.2
    apply Tensor.Lemmas.ext
    intro i
    rw [toDenseFormula, Tensor.Lemmas.getElem_ofFn]
    cases hf : p.indices.table.findSorted 0 p.nnz (toFin i).1 with
    | none =>
      refine getElem_scatterKernel_eq_zero s hs values _ hd i fun k hk hki => ?_
      have hkn : k.toNat < p.nnz := lt_of_lt_of_eq hk hs
      have := (IndexArray.Lemmas.findSorted_eq_none_iff p.sorted _).1 hf ⟨k.toNat, hkn⟩ (Nat.zero_le _) hkn
      exact this ((toNat_uget_eq_entry hlx k hk).symm.trans hki)
    | some k =>
      have hk := (IndexArray.Lemmas.findSorted_eq_some_iff p.sorted _ k).1 hf
      have hlt : k.1.toUSize.toNat < size s := toNat_toUSize_lt_size s p.nnz k.1 hs.ge hn k.2
      have hu : IndexInteger.toNat (IndexInteger.uget s k.1.toUSize hlt) = (toFin i).1 := by
        rw [toNat_uget_eq_entry hlx]
        have e : k.1.toUSize.toNat = k.1 := USize.toNat_toUSize_of_lt k.1 (Nat.lt_trans k.isLt hn)
        exact (congrArg (IndexArray.Internal.entry p.indices.table) (Fin.ext e)).trans hk.2.2
      rw [getElem_scatterKernel s hs values _ hd (fun k k' hk hk' h => uget_injective p s hs hlx k k' hk hk' h)
        i k.1.toUSize hlt hu]
      exact congrArg (fun j : Fin p.nnz => values[j]) (Fin.ext (USize.toNat_toUSize_of_lt k.1 (Nat.lt_trans k.isLt hn)))
  · rfl

/-- The dense vector of a pattern and its values: the size rule and one match on the storage of the
indices, whose branch runs `toDenseArray`. The function passed to `withStorage` is one call.
`SparseVector.toDenseImpl`, the run-time body of `SparseVector.toDense`, is this definition. -/
@[inline] def toDense (p : Pattern nI) (values : Tensor X (Fin p.nnz)) : Tensor X I :=
  withStorage p.indices.table (fun _ => toDenseFormula p values)
    (fun s hs _ hlx => toDenseArray p values s hs hlx)
    (fun s hs _ hlx => toDenseArray_eq p values s hs hlx)

/-- `toDense` is its formula. -/
theorem toDense_eq (p : Pattern nI) (values : Tensor X (Fin p.nnz)) :
    toDense (I := I) p values = toDenseFormula p values :=
  withStorage_eq _ _ _ _

/-- The entry at `i` is the stored value found by the search, `0` if there is none. -/
theorem getElem_toDense (p : Pattern nI) (values : Tensor X (Fin p.nnz)) (i : I) :
    (toDense (I := I) p values)[i] = Tensor.Internal.entry values (p.indices.table.findSorted 0 p.nnz (toFin i).1) := by
  rw [toDense_eq, toDenseFormula]
  exact Tensor.Lemmas.getElem_ofFn _ _

end SparseVector.Internal

end NumLean
