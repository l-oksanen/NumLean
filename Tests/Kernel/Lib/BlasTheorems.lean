/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Relation.GridTheorems
public import Tests.Kernel.Relation.TableTheorems
public import Tests.Kernel.Lib.Examples.Blas

/-!
# The vector and matrix kernels are NumLean's operations over `ℝ`

One launch each, as a function on tensors, and its equality with NumLean's operation:

* `vecMatT_eq_vecMatMul`: `vecMatT x A = x *ᵥ A`;
* `outerT_eq_outer`: `outerT u v = u.outer v`;
* `axpyT_eq`: `axpyT a x y = a • x + y`; `addT_eq`, `subT_eq`, `negT_eq`, `scalT_eq`: `x + y`, `x - y`, `-x`, `a • x`.

The launches on device tensors against the host evaluation, bit for bit, are tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Blas

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE NumLean.Tests.KernelLang.Relations
open NumLean.Tests.KernelLang.Examples

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The vector-matrix product on tensors: one launch of `vecMat` over the columns. -/
def vecMatT {K J : Nat} (x : R^[K]) (A : R^[K, J]) : R^[J] :=
  vecMat.run ((K : Int), ((J : Int), ())) (↑x, (↑A, ())) (Fin J)

/-- The outer product on tensors: one launch of `outerK` over the grid of its entries. -/
def outerT {I J : Nat} (u : R^[I]) (v : R^[J]) : R^[I, J] :=
  outerK.run () (↑u, (↑v, ())) _

/-- `a x + y` on tensors. -/
def axpyT {n : Nat} (a : R) (x y : R^[n]) : R^[n] :=
  axpyK.run (a, ()) (↑x, (↑y, ())) (Fin n)

def addT {n : Nat} (x y : R^[n]) : R^[n] := addK.run () (↑x, (↑y, ())) (Fin n)
def subT {n : Nat} (x y : R^[n]) : R^[n] := subK.run () (↑x, (↑y, ())) (Fin n)
def negT {n : Nat} (x : R^[n]) : R^[n] := negK.run () (↑x, ()) (Fin n)
def scalT {n : Nat} (a : R) (x : R^[n]) : R^[n] := scalK.run (a, ()) (↑x, ()) (Fin n)

end

theorem addT_eq {n : Nat} (x y : ℝ^[n]) : addT x y = x + y := by
  apply Tensor.Lemmas.ext
  intro i
  refine (ElemKernel.Lemmas.getElem_run addK _ _ (Fin n) i).trans ?_
  refine (Blas.Lemmas.addK_evalAt (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view i.val [n]).trans ?_
  rw [read_view, read_view, getZ_natCast x i.val i.isLt, getZ_natCast y i.val i.isLt]
  simp

theorem subT_eq {n : Nat} (x y : ℝ^[n]) : subT x y = x - y := by
  apply Tensor.Lemmas.ext
  intro i
  refine (ElemKernel.Lemmas.getElem_run subK _ _ (Fin n) i).trans ?_
  refine (Blas.Lemmas.subK_evalAt (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view i.val [n]).trans ?_
  rw [read_view, read_view, getZ_natCast x i.val i.isLt, getZ_natCast y i.val i.isLt]
  simp

theorem negT_eq {n : Nat} (x : ℝ^[n]) : negT x = -x := by
  apply Tensor.Lemmas.ext
  intro i
  refine (ElemKernel.Lemmas.getElem_run negK _ _ (Fin n) i).trans ?_
  refine (Blas.Lemmas.negK_evalAt (AnyBuf.ofTensor x).view i.val [n]).trans ?_
  rw [read_view, getZ_natCast x i.val i.isLt]
  simp

theorem scalT_eq {n : Nat} (a : ℝ) (x : ℝ^[n]) : scalT a x = a • x := by
  apply Tensor.Lemmas.ext
  intro i
  refine (ElemKernel.Lemmas.getElem_run scalK _ _ (Fin n) i).trans ?_
  refine (Blas.Lemmas.scalK_evalAt a (AnyBuf.ofTensor x).view i.val [n]).trans ?_
  rw [read_view, getZ_natCast x i.val i.isLt]
  simp

theorem vecMatT_eq_vecMatMul {K J : Nat} (x : ℝ^[K]) (A : ℝ^[K, J]) : vecMatT x A = x *ᵥ A := by
  apply Tensor.Lemmas.ext
  intro j
  refine (ElemKernel.Lemmas.getElem_run vecMat _ _ (Fin J) j).trans ?_
  refine (Blas.Lemmas.vecMat_evalAt K J (AnyBuf.ofTensor x).view (AnyBuf.ofTensor A).view j.val [J]).trans ?_
  rw [Tensor.Lemmas.getElem_vecMatMul, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [read_view, read_view_flat', getZ_natCast x k.val k.isLt, getZ_flat_pos A (k, j)]

theorem outerT_eq_outer {I J : Nat} (u : ℝ^[I]) (v : ℝ^[J]) : outerT u v = u.outer v := by
  apply Tensor.Lemmas.ext
  intro ij
  refine (ElemKernel.Lemmas.getElem_run outerK _ _ _ ij).trans ?_
  refine (Blas.Lemmas.outerK_evalAt (AnyBuf.ofTensor u).view (AnyBuf.ofTensor v).view _ _).trans ?_
  have ho : (h(I, J) : Shape _).toList = [I, J] := rfl
  have e1 : ([I, J][1]?.getD 1) = J := rfl
  rw [Tensor.Lemmas.getElem_outer u v ij.1 ij.2, ho, e1, toFin_grid, pos_div _ _ _ ij.2.isLt,
    pos_tmod _ _ _ ij.2.isLt, read_view, read_view, getZ_natCast u ij.1.val ij.1.isLt,
    getZ_natCast v ij.2.val ij.2.isLt]

theorem axpyT_eq {n : Nat} (a : ℝ) (x y : ℝ^[n]) : axpyT a x y = a • x + y := by
  apply Tensor.Lemmas.ext
  intro i
  refine (ElemKernel.Lemmas.getElem_run axpyK _ _ (Fin n) i).trans ?_
  refine (Blas.Lemmas.axpyK_evalAt a (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view i.val [n]).trans ?_
  rw [read_view, read_view, getZ_natCast x i.val i.isLt, getZ_natCast y i.val i.isLt]
  simp

/--
info: 'NumLean.Tests.KernelLang.Blas.vecMatT_eq_vecMatMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms vecMatT_eq_vecMatMul

/--
info: 'NumLean.Tests.KernelLang.Blas.outerT_eq_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms outerT_eq_outer

/--
info: 'NumLean.Tests.KernelLang.Blas.axpyT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms axpyT_eq

end NumLean.Tests.KernelLang.Blas
