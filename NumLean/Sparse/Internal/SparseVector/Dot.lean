module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Tensor.Gather
public import NumLean.Storage.IndexArrayLemmas

/-!
# `SparseVector.dot`: the dense dot product through the stored positions

`SparseVector.dot x y` is `Tensor.dot` of the stored values with the gathered entries of `y`. Its law
`dot_eq_dot_toDense` is `dot_gatherAt_eq_dot` below, stated over the components of a sparse vector
(values `v`, sorted indices `idx` below `nI`) and any dense vector `d` with the entries `v[k]` at the
positions `idx[k]` and `0` elsewhere. Both sides are sums over the entries and their flat components
(`dot_eq_sum_getComp`); the dense sum is the sum over the stored positions, an injective image of
`Fin m` (`Fintype.sum_of_injective`), because the other entries of `d` are `0`.
-/

@[expose] public section

namespace NumLean

universe v

namespace SparseVector.Internal

open IndexType
open scoped Bridge

variable {X : Type} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K]

/-- `Tensor.dot` as a sum over the entries and their flat components. -/
theorem dot_eq_sum_getComp (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ i : I, ∑ j : Fin nX,
        star (HasFlatRepr.getComp (Ks := Ks) x[i] j.1 j.2) *
          HasFlatRepr.getComp (Ks := Ks) y[i] j.1 j.2 := by
  rw [Tensor.dot_eq_sum_data, Tensor.sum_fin_flat (I := I)]
  simp only [Tensor.flatEquiv_apply_get, Tensor.getComp_getElem_eq_get]

/-- The dot product of values `v` with the entries of `y` gathered at sorted positions `idx` is the
dot product of `y` with a dense vector `d` that holds `v[k]` at the position `idx[k]` and `0`
elsewhere. Needs `star 0 = 0` for the positions that are not stored. -/
theorem dot_gatherAt_eq_dot [Zero X] [HasFlatRepr.LawfulZero X Ks] (hstar : star (0 : K) = 0)
    {m : Nat} (v : Tensor X (Fin m)) (idx : IndexArray m) (hs : idx.Sorted 0 m)
    (hb : idx.Bounded nI) (y d : Tensor X I)
    (hd : ∀ k : Fin m, d[(fromFin ⟨idx[k], hb k⟩ : I)] = v[k])
    (hz : ∀ i : I, (∀ k : Fin m, idx[k] ≠ (toFin i).1) → d[i] = 0) :
    v.dot (R := K) ((y.reindex (J := Fin nI) rfl).gatherAt idx hb) = d.dot (R := K) y := by
  rw [dot_eq_sum_getComp, dot_eq_sum_getComp]
  refine Fintype.sum_of_injective (fun k : Fin m => (fromFin ⟨idx[k], hb k⟩ : I)) ?_ _ _ ?_ ?_
  · intro a b h
    have h' := congrArg (fun i : I => (toFin i).1) h
    simp only [toFin_fromFin] at h'
    exact hs.injective h'
  · intro i hi
    have h0 : d[i] = 0 := hz i fun k hk => hi ⟨k, by
      change (fromFin ⟨idx[k], hb k⟩ : I) = i
      rw [← fromFin_toFin i]
      exact congrArg fromFin (Fin.ext hk)⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h0, HasFlatRepr.LawfulZero.getComp_zero, hstar, LawfulSemiringOps.zero_mul]
  · intro k
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd k, Tensor.getElem_gatherAt, Tensor.getElem_reindex]
    rfl

end SparseVector.Internal

end NumLean
