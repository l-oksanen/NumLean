module

public import NumLean
public meta import NumLean

/-! Entries of a `View` (`NumLean/Data/Tensor/View.lean`): `View.index v j` is the index of `v.data`
that entry `j` of the view reads, and `View.getElem_extract` says `v.extract[j] = v.data[v.index j]`,
for every element type, when both index types are row-major (`TensorIndexType.RowMajor`).

The identity view (`View.index_toView`) and the swap view (`Tensor.index_mkView_swapLayout`) evaluate
by `simp`; at `Float64` the `#guard`s check the lemma on concrete data, entries of a tensor of tensors
included. -/

@[expose] public section

namespace NumLean.Tests.ViewEntries

open NumLean Tensor

/-! ## Identity view -/

example (x : ℝ^[3, 4]) (i : Fin 3 × Fin 4) : x.toView.toView.extract[i] = x[i] := by
  simp

example (x : ℝ^[3, 4]) (i : Fin 3 × Fin 4) : x.toView.toView.index i = i :=
  View.index_toView x i

/-- A general element type: entries are themselves tensors. -/
example {n : ℕ} (x : Tensor (ℝ^[2]) (Fin n × Fin 3)) (i : Fin n × Fin 3) :
    x.asView.extract[i] = x[i] := by
  simp

example {n : ℕ} (x : Tensor (ℝ^[2]) (Fin n)) (i : Fin n) (k : Fin 2) :
    x.toView.toView.extract[i][k] = x[i][k] := by
  rw [View.getElem_extract, View.index_toView, View.data_toView]

/-! ## Swap view -/

/-- Entry `(a, b)` of the swap view of `A` is `A[b, a]`. -/
example (A : ℝ^[3, 4]) (a : Fin 4) (b : Fin 3) :
    (A.mkView (swapLayout 3 4) (J := Fin 4 × Fin 3)).extract[a, b] = A[b, a] := by
  simp

example {m n : ℕ} (A : Tensor (ℝ^[2]) (Fin m × Fin n)) (a : Fin n) (b : Fin m) :
    (A.mkView (swapLayout m n) (J := Fin n × Fin m)).extract[a, b] = A[b, a] := by
  rw [View.getElem_extract, index_mkView_swapLayout, View.data_mkView]

/-! ## Evaluation -/

def A34 : Float64^[3, 4] := Tensor.ofFn fun ij => 0.5 + ij.1.val * 1.25 - ij.2.val * 0.7

def swapA34 : View Float64 (Fin 4 × Fin 3) (Fin 3 × Fin 4) :=
  A34.mkView (swapLayout 3 4) (J := Fin 4 × Fin 3)

#guard (List.finRange 4).all fun a => (List.finRange 3).all fun b =>
  (swapA34.extract[a, b]).toBits == (A34[swapA34.index (a, b)]).toBits &&
    swapA34.index (a, b) == (b, a)

def N23 : Tensor (Float64^[2]) (Fin 2 × Fin 3) :=
  Tensor.ofFn fun ij => ⊞[ij.1.val * 3.0 + ij.2.val, -1.5 * ij.2.val]

#guard (List.finRange 3).all fun a => (List.finRange 2).all fun b =>
  let v := N23.mkView (swapLayout 2 3) (J := Fin 3 × Fin 2)
  (v.extract[a, b]).toVector.toArray.map Float.toBits ==
    (N23[v.index (a, b)]).toVector.toArray.map Float.toBits

end NumLean.Tests.ViewEntries
