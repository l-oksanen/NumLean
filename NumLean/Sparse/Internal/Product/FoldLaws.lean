module

public import NumLean.Tensor.CompressedLemmas

/-!
# The folds that state the products as sums over an index type

The facts behind `NumLean/Sparse/LinAlg.lean`. A fold of a compressed layout that adds
`v * y n` is the sum over all the inner (or outer) indices of the entry of the layout times `y`, and
reading `y` at `fromFin` turns the sum over `Fin n` into the sum over the index type: the stored
entries are visited once each, and the entries that are not stored are `0`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

universe u v

variable {R : Type u} {Ks : Type} {K : Type} {nX nOuter nInner : Nat} [HasDefaultFlatRepr R Ks]
  [ArrayType Ks K] [HasFlatRepr R Ks nX] [CommRing R]

/-- The fold over the segment `o` that adds `v * y[n]` is the sum over the inner indices `j` of
`L.get o (toFin j) * y j`. -/
theorem foldSegment_mul_eq_sum {J : Type v} [IndexType J nInner] [Fintype J] (L : CompressedLayout R nOuter nInner)
    (o : Fin nOuter) (y : J → R) :
    L.foldSegment o 0 (fun acc n v => acc + v * y (fromFin n)) =
      ∑ j : J, L.get o (toFin j) * y j := by
  rw [CompressedLayout.Lemmas.foldSegment_add_eq_sum L o 0 (fun n v => v * y (fromFin n)) fun n => zero_mul _, zero_add]
  rw [← IndexType.sum_fromFin (n := nInner) fun j : J => L.get o (toFin j) * y j]
  simp [IndexType.toFin_fromFin]

/-- The fold over the entries of the inner index `n` that adds `v * y[o]` is the sum over the outer
indices `i` of `L.get (toFin i) n * y i`. -/
theorem foldInner_mul_eq_sum {I : Type v} [IndexType I nOuter] [Fintype I] (L : CompressedLayout R nOuter nInner)
    (n : Fin nInner) (y : I → R) :
    L.foldInner n 0 (fun acc o v => acc + v * y (fromFin o)) =
      ∑ i : I, L.get (toFin i) n * y i := by
  rw [CompressedLayout.Lemmas.foldInner_add_eq_sum L n 0 (fun o v => v * y (fromFin o)) fun n => zero_mul _, zero_add]
  rw [← IndexType.sum_fromFin (n := nOuter) fun i : I => L.get (toFin i) n * y i]
  simp [IndexType.toFin_fromFin]

end CompressedLayout.Internal

end NumLean
