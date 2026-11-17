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

/-!
# `SparseVector`: the entries that the pattern-preserving operations fix

The positions that are not stored hold `0`, so an operation on the values gives the operation on the
dense vector only if it fixes `0`: `a • 0 = 0`, `-0 = 0`, `0 + 0 = 0`. They hold for any `X` with the
laws of its flat representation, through the tensor on a one-point index type, where the operations
act on the flat data.
-/

@[expose] public section

namespace NumLean

universe u

namespace SparseVector.Internal



variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K] [Zero X]

omit [Star K] in
theorem neg_zero_scalar : -(0 : K) = 0 := by
  have := LawfulAddGroupOps.neg_add_cancel (0 : K)
  rwa [LawfulAddMonoidOps.add_zero] at this

theorem smul_zero_of_flat [SMul K X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) : a • (0 : X) = 0 := by
  have h : a • (0 : Tensor X Unit) = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_smul, Tensor.get_data_zero]
    exact LawfulSemiringOps.mul_zero a
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_smul, Tensor.getElem_zero] using this

theorem neg_zero_of_flat [Neg X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulNeg X Ks] :
    -(0 : X) = 0 := by
  have h : -(0 : Tensor X Unit) = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_neg, Tensor.get_data_zero]
    exact neg_zero_scalar
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_neg, Tensor.getElem_zero] using this

theorem add_zero_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks] :
    (0 : X) + 0 = 0 := by
  have h : (0 : Tensor X Unit) + 0 = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.add_zero (0 : K)
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero] using this

theorem add_zero_right_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]
    (y : X) : y + 0 = y := by
  let t : Tensor X Unit := Tensor.ofFn fun _ => y
  have h : t + (0 : Tensor X Unit) = t := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.add_zero _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero, t, Tensor.getElem_ofFn] using this

theorem zero_add_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]
    (y : X) : (0 : X) + y = y := by
  let t : Tensor X Unit := Tensor.ofFn fun _ => y
  have h : (0 : Tensor X Unit) + t = t := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.zero_add _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero, t, Tensor.getElem_ofFn] using this

omit [Zero X] in
theorem add_assoc_of_flat [Add X] [HasFlatRepr.LawfulAdd X Ks] (a b c : X) :
    a + b + c = a + (b + c) := by
  let ta : Tensor X Unit := Tensor.ofFn fun _ => a
  let tb : Tensor X Unit := Tensor.ofFn fun _ => b
  let tc : Tensor X Unit := Tensor.ofFn fun _ => c
  have h : ta + tb + tc = ta + (tb + tc) := by
    apply Tensor.data_ext
    intro k hk
    simp only [Tensor.get_data_add]
    exact LawfulAddMonoidOps.add_assoc _ _ _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, ta, tb, tc, Tensor.getElem_ofFn] using this

end SparseVector.Internal

namespace SparseVector.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X]

variable {n : Nat} (v : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))

/-- The entry of `v` at a found position, `0` if nothing is found: the body of `SparseVector.get`. -/
def entry (r : Option (Fin n)) : X :=
  match r with
  | some k => v[k]
  | none => 0

/-- The entry found in values `w` that are `F` of the values `v`, for an `F` that fixes `0`. -/
theorem entry_map (r : Option (Fin n)) (w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (F : X → X) (hF : F 0 = 0) (hvw : ∀ k : Fin n, w[k] = F v[k]) :
    entry w r = F (entry v r) := by
  rcases r with _ | k
  · exact hF.symm
  · exact hvw k

/-- `entry_map` for a sum of two value tensors. -/
theorem entry_add [Add X] (r : Option (Fin n)) (v' w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (h0 : (0 : X) + 0 = 0) (hw : ∀ k : Fin n, w[k] = v[k] + v'[k]) :
    entry w r = entry v r + entry v' r := by
  rcases r with _ | k
  · exact h0.symm
  · exact hw k

end SparseVector.Internal

end NumLean
