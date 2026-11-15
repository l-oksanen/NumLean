module

public import NumLean.Tensor.Algebra.NormedRCLike

@[expose] public section

/-!
# Lemmas of the normed tensors

`dot_zero_left`, the simp lemmas of `toRnIsometryEquiv`, and the continuity of the entries
(`dist_getElem_le_dist`, `continuous_getElem`), for `Tensor/Algebra/Normed.lean` and
`Tensor/Algebra/NormedRCLike.lean`.
-/

namespace NumLean.Tensor

open Tensor


variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

open TensorRingOps

section Normed

variable [HasDefaultFlatRepr K Ks]

variable {R : Type} [ROps R] [RCOps R K] [ToReal R] [LawfulROps R] [LawfulRCOps (R := R) K]

variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

omit [LawfulROps R] in
open scoped Bridge in
@[simp]
theorem dot_zero_left (y : Tensor X I) : (0 : Tensor X I).dot (R := K) y = 0 := by
  have h : star (0 : K) = 0 := by
    simpa [LawfulRCOps.starAddMonoidHom_apply] using
      map_zero (LawfulRCOps.starAddMonoidHom (R := R) (K := K))
  rw [dot_eq_sum_data]; simp [h]

end Normed

section NormedReal

section Map

variable [ROps K] [ToReal K] [LawfulROps K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

@[simp]
theorem toRnIsometryEquiv_apply (x : Tensor X I) : toRnIsometryEquiv x = x.toRn := rfl

@[simp]
theorem toRnIsometryEquiv_symm_apply (w : EuclideanSpace ℝ (Fin (nI * nX))) :
    (toRnIsometryEquiv.symm w : Tensor X I) = fromRn w := rfl

end Map

end NormedReal

section NormedX

variable [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr K Ks]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
  [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] [HasFlatRepr.LawfulInner X Ks]

theorem dist_getElem_le_dist (i : I) (xs ys : Tensor X I) : dist xs[i] ys[i] ≤ dist xs ys := by
  classical
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_sum]
  simp only [getElem_sub]
  exact Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖xs[j] - ys[j]‖) (Finset.mem_univ i)

theorem continuous_getElem (i : I) : Continuous fun xs : Tensor X I ↦ xs[i] := by
  rw [Metric.continuous_iff]
  intro xs ε hε
  refine ⟨ε, hε, ?_⟩
  intro ys hys
  exact lt_of_le_of_lt (dist_getElem_le_dist (i := i) ys xs) hys

end NormedX

end NumLean.Tensor
