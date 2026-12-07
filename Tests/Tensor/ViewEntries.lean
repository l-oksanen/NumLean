/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! Entries of a `View` (`NumLean/Tensor/View.lean`): `View.index v j` is the index of `v.data`
that entry `j` of the view reads, and `View.getElem_extract` says `v.extract[j] = v.data[v.index j]`,
for every element type, when both index types are row-major (`TensorIndexType.RowMajor`).
`InjectiveView.getElem_set` and `InjectiveView.getElem_set_ne` describe writing through an injective
view: a vector written into a row view of a matrix is that row, the other rows are unchanged.

The identity view (`View.index_toView`) and the swap view (`Tensor.Lemmas.index_mkView_swapLayout`) evaluate
by `simp`; at `Float64` the `#guard`s check the lemma on concrete data, entries of a tensor of tensors
included. -/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tests.ViewEntries

open NumLean Tensor

/-! ## Identity view -/

example (x : ℝ^[3, 4]) (i : Fin 3 × Fin 4) : x.asView.extract[i] = x[i] := by
  simp

example (x : ℝ^[3, 4]) (i : Fin 3 × Fin 4) : x.asView.index i = i :=
  View.index_toView x i

/-- A general element type: entries are themselves tensors. -/
example {n : ℕ} (x : Tensor (ℝ^[2]) (Fin n × Fin 3)) (i : Fin n × Fin 3) :
    x.asView.extract[i] = x[i] := by
  simp

example {n : ℕ} (x : Tensor (ℝ^[2]) (Fin n)) (i : Fin n) (k : Fin 2) :
    x.asView.extract[i][k] = x[i][k] := by
  rw [View.getElem_extract, View.index_toView, View.data_toView]

/-! ## Swap view -/

/-- Entry `(a, b)` of the swap view of `A` is `A[b, a]`. -/
example (A : ℝ^[3, 4]) (a : Fin 4) (b : Fin 3) :
    (A.mkView (Layout.swap h(4) h(3)) (J := Fin 4 × Fin 3)).extract[a, b] = A[b, a] := by
  simp

example {m n : ℕ} (A : Tensor (ℝ^[2]) (Fin m × Fin n)) (a : Fin n) (b : Fin m) :
    (A.mkView (Layout.swap h(n) h(m)) (J := Fin n × Fin m)).extract[a, b] = A[b, a] := by
  rw [View.getElem_extract, index_mkView_swapLayout, View.data_mkView]

/-! ## Writing through an injective view -/

/-- Entry `j` of the row view `A[2, :]&` reads `A` at `(2, j)`. -/
theorem index_row2 (A : ℝ^[3, 4]) (j : Fin 4) : (A[2, :]&).toView.index j = (2, j) := by
  simp only [View.index, View.toInjective, Tensor.mkView, TensorIndexType.fromFinHTuple,
    Equiv.symm_apply_eq]
  apply FinHTuple.Lemmas.ext
  simp [FinHTupleMap.Lemmas.evalFin_val, TensorIndexType.toFinHTuple, TensorIndexTypeOfRank.tensorEquiv,
    FinHTuple.prodEquiv, FinHTuple.equivFin, IndexType.equivFin]
  rfl

/-- Writing `u` into row `2` of `A`: the written row is `u`. -/
example (A : ℝ^[3, 4]) (u : ℝ^[4]) (j : Fin 4) :
    ((A[2, :]&).set u.asView).data[((2 : Fin 3), j)] = u[j] := by
  rw [← index_row2 A j, InjectiveView.getElem_set, View.index_toView, View.data_toView]

/-- Writing `u` into row `2` of `A`: row `0` is unchanged. -/
example (A : ℝ^[3, 4]) (u : ℝ^[4]) (j : Fin 4) :
    ((A[2, :]&).set u.asView).data[((0 : Fin 3), j)] = A[((0 : Fin 3), j)] := by
  rw [InjectiveView.getElem_set_ne]
  · rfl
  · intro j'
    rw [index_row2]
    simp

/-- The generic forms by `simp`: a general destination view and element type. -/
example {n : ℕ} (dst : InjectiveView (ℝ^[2]) (Fin n) (Fin 3 × Fin n)) (u : Tensor (ℝ^[2]) (Fin n))
    (j : Fin n) : (dst.set u.asView).data[dst.toView.index j] = u[j] := by
  simp

example {n : ℕ} (dst : InjectiveView (ℝ^[2]) (Fin n) (Fin 3 × Fin n)) (u : Tensor (ℝ^[2]) (Fin n))
    (i : Fin 3 × Fin n) (hi : ∀ j, dst.toView.index j ≠ i) :
    (dst.set u.asView).data[i] = dst.data[i] := by
  simp [hi]

/-! ## Evaluation -/

def A34 : Float64^[3, 4] := Tensor.ofFn fun ij => 0.5 + ij.1.val * 1.25 - ij.2.val * 0.7

def swapA34 : View Float64 (Fin 4 × Fin 3) (Fin 3 × Fin 4) :=
  A34.mkView (Layout.swap h(4) h(3)) (J := Fin 4 × Fin 3)

#guard (List.finRange 4).all fun a => (List.finRange 3).all fun b =>
  (swapA34.extract[a, b]).toBits == (A34[swapA34.index (a, b)]).toBits &&
    swapA34.index (a, b) == (b, a)

def N23 : Tensor (Float64^[2]) (Fin 2 × Fin 3) :=
  Tensor.ofFn fun ij => ⊞[ij.1.val * 3.0 + ij.2.val, -1.5 * ij.2.val]

#guard (List.finRange 3).all fun a => (List.finRange 2).all fun b =>
  let v := N23.mkView (Layout.swap h(3) h(2)) (J := Fin 3 × Fin 2)
  (v.extract[a, b]).toVector.toArray.map Float.toBits ==
    (N23[v.index (a, b)]).toVector.toArray.map Float.toBits

def u4 : Float64^[4] := ⊞[1.5, -0.3, 7.0, -1e10]

#guard
  let dst := A34[2, :]&
  let B := (dst.set u4.asView).data
  (List.finRange 4).all fun j =>
    B[dst.toView.index j].toBits == u4[j].toBits && B[((0 : Fin 3), j)].toBits == A34[((0 : Fin 3), j)].toBits &&
      B[((1 : Fin 3), j)].toBits == A34[((1 : Fin 3), j)].toBits

end NumLean.Tests.ViewEntries
