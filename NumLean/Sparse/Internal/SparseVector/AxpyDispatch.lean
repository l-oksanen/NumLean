/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.SparseVector.ToDenseDispatch
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Algebra.Module
public import NumLean.Tensor.Algebra.ModuleLemmas

/-!
# `SparseVector.Internal.axpy`: the dispatch of the scatter-add kernel

`axpy a p v y` adds `a * v` into `y` on the pattern `p`. Its meaning is `axpyFormula`: the flat component
`q * nX + c` of the result is `a * v.data[k * nX + c] + y.data[q * nX + c]` if the position `q` is the stored
position `k` (found by `p.indices.table.findSorted`), and `y.data[q * nX + c]` otherwise. That is exactly what the
kernel computes, for every `X`: `ArrayType.scatterAddBlocks` adds componentwise with the `*` and `+` of the scalar type `K`, the
stored value on the left of the product and the accumulator on the right of the sum. The laws of `X` enter only
in `axpyFormula_eq`, which says that this is the dense `a • toDenseFormula p v + y`. `axpyFormula` is the body of
`SparseVector.axpy` at the pattern and values of the vector (`SparseVector.Lemmas.axpy_eq_axpyImpl`).

The code is the template of `Storage/Internal/IndexArray/WithStorage.lean`: one `withStorage` on the storage of `p.indices.table`,
whose function is one call of `axpyArray`. `axpyArray` runs `scatterAddKernel` (`Internal/SparseVector/Kernels.lean`)
when every size fits a `USize` (`ScatterFit`), and the formula otherwise. The bound of the stored positions that the
kernel needs is `p.indices.bounded` through the link of the store, and the distinctness that its law needs is the
sortedness of the pattern (`uget_injective`); no proof by assumption is used. `y` is used once on each path, so
the update is in place when `y` is exclusive.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v

section Spec

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The component `q % nX` of the block `k` is a position of the values. -/
theorem block_comp_lt (nnz : Nat) (q : Fin (nI * nX)) (k : Fin nnz) : k.1 * nX + q.1 % nX < nnz * nX := by
  have hnX : 0 < nX := by
    rcases Nat.eq_zero_or_pos nX with h | h
    · have := q.2; simp [h] at this
    · exact h
  exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 (Nat.mod_lt _ hnX)

variable [Mul K] [Add K]

/-- The meaning of `axpy`: the flat component `q` of the result is `a * v.data[k * nX + q % nX] + y.data[q]` if
`q / nX` is the stored position `k`, and `y.data[q]` otherwise. The cold branch of the size rule and the fallback
of the kernel. -/
@[noinline] def axpyFormula (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I) :
    Tensor X I :=
  ⟨ArrayType.ofFn (nI * nX) fun q =>
      match p.indices.table.findSorted 0 p.nnz (q.1 / nX) with
      | some k =>
        a * ArrayType.get v.data (k.1 * nX + q.1 % nX) (Tensor.Lemmas.lt_size_data v (block_comp_lt p.nnz q k)) +
          ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2)
      | none => ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2),
    ArrayType.size_ofFn ..⟩

variable {ι : Type} [IndexInteger ι]

/-- The scatter-add kernel on the store `s` of `p.indices.table` when every size fits; the formula otherwise (and
for the kernel's one test, once). -/
@[specialize] def axpyArray (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I)
    (s : Store ι) (hs : size s = p.nnz) (hlx : Quot.mk _ (wrap s hs) = p.indices.table) : Tensor X I :=
  if hfit : ScatterFit nX nI p.nnz then scatterAddKernel a s hs v (toNat_uget_lt_of_entry_lt hlx p.indices.bounded) hfit y
  else axpyFormula a p v y

/-- On the store of `p.indices.table`, `axpyArray` is the formula. -/
theorem axpyArray_eq (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I)
    (s : Store ι) (hs : size s = p.nnz) (hlx : Quot.mk _ (wrap s hs) = p.indices.table) :
    axpyArray a p v y s hs hlx = axpyFormula a p v y := by
  unfold axpyArray
  by_cases hfit : ScatterFit nX nI p.nnz
  · simp only [hfit, ↓reduceDIte]
    have hn := hfit.2.2.2.2
    apply Tensor.Lemmas.data_ext
    intro q hq
    have hnX : 0 < nX := by
      rcases Nat.eq_zero_or_pos nX with h | h
      · simp [h] at hq
      · exact h
    have hr : q / nX < nI := (Nat.div_lt_iff_lt_mul hnX).2 hq
    have hc : q % nX < nX := Nat.mod_lt _ hnX
    have e : q = q / nX * nX + q % nX := (Nat.div_add_mod' q nX).symm
    simp only [axpyFormula, ArrayType.get_ofFn]
    refine (ArrayType.get_congr _ e _ ((Tensor.Lemmas.lt_size_data (scatterAddKernel a s hs v (toNat_uget_lt_of_entry_lt hlx p.indices.bounded) hfit y))
        (Nat.mul_add_lt_mul_of_lt_of_lt_right hr hc))).trans
      ((get_scatterAddKernel a s hs v _ hfit y (q / nX) hr (q % nX) hc).trans ?_)
    have hinj : Function.Injective fun k : Fin p.nnz =>
        toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s p.nnz k.1 hs.ge hn k.2)) := by
      intro a' b' hab
      have hab' := uget_injective p s hs hlx _ _ _ _ hab
      exact Fin.ext (by
        rw [← USize.toNat_toUSize_of_lt a'.1 (Nat.lt_trans a'.2 hn),
          ← USize.toNat_toUSize_of_lt b'.1 (Nat.lt_trans b'.2 hn), hab'])
    have hidx : ∀ k : Fin p.nnz,
        toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s p.nnz k.1 hs.ge hn k.2)) = p.indices.table[k] :=
      fun k => (entry_eq_toNat_uget hlx hn k).symm
    cases hf : p.indices.table.findSorted 0 p.nnz (q / nX) with
    | none =>
      have hne := (IndexArray.Lemmas.findSorted_eq_none_iff p.sorted _).1 hf
      rw [Fin.foldl_update_of_forall_ne _ _ _ _ fun k => by
        rw [hidx k]; exact hne k (Nat.zero_le _) k.2]
      exact ArrayType.get_congr _ e.symm _ _
    | some k =>
      obtain ⟨_, _, hk3⟩ := (IndexArray.Lemmas.findSorted_eq_some_iff p.sorted _ k).1 hf
      rw [Fin.foldl_update_of_eq _ _ _ _ k hinj (by rw [hidx k]; exact hk3)]
      congr 1
      exact ArrayType.get_congr _ e.symm _ _
  · simp only [hfit, ↓reduceDIte]

end Spec

section Dispatch

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Mul K] [Add K]

/-- `y + a • x` on the pattern `p` with the values `v`: the size rule and one match on the storage of the
indices, whose branch runs `axpyArray`. The function passed to `withStorage` is one call. `SparseVector.axpyImpl`, the
run-time body of `SparseVector.axpy`, is this definition. -/
@[inline] def axpy (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I) : Tensor X I :=
  withStorage p.indices.table (fun _ => axpyFormula a p v y)
    (fun s hs _ hlx => axpyArray a p v y s hs hlx)
    (fun s hs _ hlx => axpyArray_eq a p v y s hs hlx)

/-- `axpy` is its formula. -/
theorem axpy_eq_formula (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I) :
    axpy a p v y = axpyFormula a p v y :=
  withStorage_eq _ _ _ _

end Dispatch

section Law

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K] [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K]
  [HasFlatRepr.LawfulZero X Ks]

/-- **The law of `axpyFormula`.** With the componentwise laws of `X`'s `+` and `•` (and of `0`), the componentwise
scatter-add is the dense `a • toDenseFormula p v + y`: a stored position gets `a * v[k] + y[i]`, every other
position gets `a * 0 + y[i] = y[i]`. -/
theorem axpyFormula_eq [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I) :
    axpyFormula a p v y = a • toDenseFormula p v + y := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, toDenseFormula, Tensor.Lemmas.getElem_ofFn]
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  have hnX : 0 < nX := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hscr : ((toFin i).1 * nX + c) / nX = (toFin i).1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnX, Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : ((toFin i).1 * nX + c) % nX = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [Tensor.Lemmas.getComp_getElem_eq_get]
  rw [HasFlatRepr.LawfulAdd.getComp_add, HasFlatRepr.LawfulSMul.getComp_smul,
    Tensor.Lemmas.getComp_getElem_eq_get y i c hc]
  simp only [axpyFormula, ArrayType.get_ofFn, hscr, hmod]
  cases hf : p.indices.table.findSorted 0 p.nnz (toFin i).1 with
  | none =>
    simp only [Tensor.Internal.entry]
    rw [HasFlatRepr.LawfulZero.getComp_zero, smul_eq_mul, LawfulSemiringOps.mul_zero,
      LawfulAddMonoidOps.zero_add]
  | some k =>
    simp only [Tensor.Internal.entry]
    rw [Tensor.Lemmas.getComp_getElem_eq_get v k c hc, smul_eq_mul]
    rfl

/-- `axpy_eq` for the dispatch: `axpyFormula_eq` through `axpy_eq_formula`. -/
theorem axpy_eq [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) (p : Pattern nI) (v : Tensor X (Fin p.nnz)) (y : Tensor X I) :
    axpy a p v y = a • toDenseFormula p v + y :=
  (axpy_eq_formula a p v y).trans (axpyFormula_eq a p v y)

end Law

end SparseVector.Internal

end NumLean
