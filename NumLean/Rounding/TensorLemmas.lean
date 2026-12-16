/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Tensor
public import NumLean.Rounding.Internal.Products
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Kernel.SoftmaxLemmas
public import NumLean.Mathlib.Analysis.Backward
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Variants of the tensor error bounds

The consequences of the entrywise bounds of `NumLean/Rounding/Tensor.lean`. The norm forms:
`matVecMul_sup_error_le` (sup norm) and `matVecMul_euclidean_error_le` (`EuclideanSpace`),
`matMul_sup_error_le` (Mathlib's elementwise norm) and `matMul_frobenius_error_le` (Frobenius norm),
each with the underflow term scaled by the size of the result. The backward forms `dot_backward`
(`fl(x·y) = (x+Δx)·y + e`) and `matVecMul_backward` (`fl(Ax) = (A+ΔA)x + e`) perturb the first
operand entrywise relatively. The finite-entry laws of `Tensor.maxEntry` and `Tensor.minEntry` (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq` and the min versions) are here too: they need `LawfulRoundingROps`. The Euclidean norms are the `ℓ²` norms of
`toLp 2 v : EuclideanSpace ℝ I`.
-/

namespace NumLean.Tensor

open NumLean.Tensor.Lemmas

open Tensor IndexType

section Dot

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type} {nI : Nat} [IndexType I nI]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingTensorRingOps Rs R]

variable [LawfulRoundingROps R]

open Matrix in
/-- Backward form of `dot_error_le`: `fl(x·y) = (x + Δx)·y + e` with
`|Δxᵢ| ≤ γ N |xᵢ|` and `|e| ≤ (1 + γ(N-1)) N η`. -/
theorem Lemmas.dot_backward [Fintype I] (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    let N := nI
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let ε := Rounding.loopUnderflow u η N
    ∃ Δx : I → ℝ, (∀ i, |Δx i| ≤ γ * |x.toRealVec i|) ∧
      ∃ e : ℝ, |e| ≤ ε ∧ toReal (x.dot y) = (x.toRealVec + Δx) ⬝ᵥ y.toRealVec + e := by
  dsimp only
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := Rounding.gamma_nonneg hu hn
  have hD := Rounding.loopUnderflow_nonneg hu hη (Rounding.GammaValid.mono hu (Nat.sub_le nI 1) hn)
  obtain ⟨θ, hθ, e, he, hF⟩ := Real.exists_backward_of_forward
    (fun i => x.toRealVec i * y.toRealVec i) (toReal (x.dot y)) _ _ hγ hD
    (by simpa [dotProduct, abs_mul] using dot_error_le x y hfin hn)
  refine ⟨fun i => θ i * x.toRealVec i, fun i => ?_, e, he, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
  · rw [hF]
    simp only [dotProduct, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

open NumLean.Tensor.Lemmas

end Dot

section MatVecMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Sup-norm form of `matVecMul_error_le`. -/
theorem Lemmas.matVecMul_sup_error_le [Fintype I] [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec‖ ≤
      γ * ‖|A.toRealMatrix| *ᵥ |x.toRealVec|‖ + ε := by
  dsimp only
  have hγ := LawfulRoundingROps.gamma_nonneg hn
  have hη := LawfulRoundingROps.gemvUnderflow_nonneg (N := nJ) hn (by omega)
  have hw : 0 ≤ ‖|A.toRealMatrix| *ᵥ |x.toRealVec|‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine (matVecMul_error_le A x i (hfin i) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (norm_le_pi_norm _ i)

open Matrix WithLp in
open scoped Matrix.EntrywiseOrder in
/-- `ℓ²` form of `matVecMul_error_le`: the norms are those of
`EuclideanSpace ℝ I`, the points `toLp 2 v`. -/
theorem Lemmas.matVecMul_euclidean_error_le [Fintype I] [Fintype J] (A : Tensor R (I × J))
    (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖toLp 2 ((A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec)‖ ≤
      γ * ‖toLp 2 (|A.toRealMatrix| *ᵥ |x.toRealVec|)‖ + Real.sqrt nI * ε := by
  dsimp only
  have := EuclideanSpace.norm_le_of_abs_le _ _ _ _
      (LawfulRoundingROps.gamma_nonneg hn)
      (LawfulRoundingROps.gemvUnderflow_nonneg (N := nJ) hn (by omega))
      (Internal.Tensor.matVecMul_abs_nonneg A x)
      fun i => matVecMul_error_le A x i (hfin i) hn
  rwa [IndexType.card_eq (I := I)] at this

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Backward form of `matVecMul_error_le`: `fl(A x) = (A + ΔA) x + e`
with `|ΔAᵢⱼ| ≤ γ(N+2) |Aᵢⱼ|` and `|eᵢ| ≤ gemvUnderflow u η N 1`, `N = nJ`. -/
theorem Lemmas.matVecMul_backward [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ∃ ΔA : Matrix I J ℝ, (∀ i j, |ΔA i j| ≤ γ * |A.toRealMatrix i j|) ∧
      ∃ e : I → ℝ, (∀ i, |e i| ≤ ε) ∧
        (A *ᵥ x).toRealVec = (A.toRealMatrix + ΔA) *ᵥ x.toRealVec + e := by
  dsimp only
  have hγ := LawfulRoundingROps.gamma_nonneg hn
  have hη := LawfulRoundingROps.gemvUnderflow_nonneg (N := nJ) hn (by omega)
  have hrow : ∀ i : I, ∃ θ : J → ℝ,
      (∀ j, |θ j| ≤ Rounding.gamma (unitRoundoff R) (nJ + 2)) ∧
      ∃ e : ℝ, |e| ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 ∧
        (A *ᵥ x).toRealVec i = ∑ j, A.toRealMatrix i j * x.toRealVec j * (1 + θ j) + e := fun i =>
    Real.exists_backward_of_forward (fun j => A.toRealMatrix i j * x.toRealVec j) _ _ _ hγ hη
      (by simpa [Matrix.mulVec, dotProduct, abs_mul] using matVecMul_error_le A x i (hfin i) hn)
  choose θ hθ e he hF using hrow
  refine ⟨Matrix.of fun i j => θ i j * A.toRealMatrix i j, fun i j => ?_, e, he, ?_⟩
  · simp only [Matrix.of_apply]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i j) (abs_nonneg _)
  · funext i
    rw [hF i]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

end MatVecMul

section MatMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

section Sup

open scoped Matrix.Norms.Elementwise

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Elementwise sup-norm form of `matMul_error_le`. -/
theorem Lemmas.matMul_sup_error_le [Fintype I] [Fintype L] [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L))
    (hfin : ∀ (i : I) (k : L), ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ B).toRealMatrix - A.toRealMatrix * B.toRealMatrix‖ ≤
      γ * ‖|A.toRealMatrix| * |B.toRealMatrix|‖ + ε := by
  dsimp only
  have hγ := LawfulRoundingROps.gamma_nonneg hn
  have hη := LawfulRoundingROps.gemvUnderflow_nonneg (N := nJ) hn (by omega)
  have hw : 0 ≤ ‖|A.toRealMatrix| * |B.toRealMatrix|‖ := norm_nonneg _
  refine (Matrix.norm_le_iff (by positivity)).2 fun i k => ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  refine (matMul_error_le A B i k (hfin i k) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (Matrix.norm_apply_le_norm _)

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Frobenius form of `matMul_error_le`: the Euclidean norm of the entries, the matrix analogue of
`matVecMul_euclidean_error_le`. -/
theorem Lemmas.matMul_frobenius_error_le [Fintype L] [Fintype I] [Fintype J] (A : Tensor R (I × J))
    (B : Tensor R (J × L))
    (hfin : ∀ (i : I) (k : L), ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ B).toRealMatrix - A.toRealMatrix * B.toRealMatrix‖ ≤
      γ * ‖|A.toRealMatrix| * |B.toRealMatrix|‖ + Real.sqrt (nI * nL) * ε := by
  dsimp only
  have := Matrix.frobenius_norm_le_of_abs_le _ _ _ _
      (LawfulRoundingROps.gamma_nonneg hn)
      (LawfulRoundingROps.gemvUnderflow_nonneg (N := nJ) hn (by omega))
      (Internal.Tensor.matMul_abs_nonneg A B)
      fun i k => matMul_error_le A B i k (hfin i k) hn
  rwa [IndexType.card_eq (I := I), IndexType.card_eq (I := L)] at this

end Frobenius

end MatMul

section MaxEntry

variable {K Ks : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] [KernelLang.KernelOps K] {n : ℕ} (x : Tensor K (Fin (n + 1)))

variable [ToReal K] [LawfulRoundingROps K]

/-- `Rounding.foldl_max_spec` at `ROps.max` and the entries of a nonempty vector: the fold of
`maxEntry` is finite, bounds every entry and is attained. -/
private theorem Lemmas.maxEntry_spec (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry ∧ toReal x[0] ≤ toReal x.maxEntry ∧
      (∀ i : Fin n, toReal x[i.succ] ≤ toReal x.maxEntry) ∧
      (toReal x.maxEntry = toReal x[0] ∨ ∃ i : Fin n, toReal x.maxEntry = toReal x[i.succ]) :=
  maxEntry_eq_foldl x ▸ Rounding.foldl_max_spec (toReal := toReal) (IsFinite := (ROps.IsFinite ·))
    LawfulRoundingROps.isFinite_max LawfulRoundingROps.toReal_max (fun i => x[i.succ])
    (fun i => hx _) _ (hx 0)

theorem Lemmas.isFinite_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry :=
  (maxEntry_spec x hx).1

theorem Lemmas.toReal_le_toReal_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) (i : Fin (n + 1)) :
    toReal x[i] ≤ toReal x.maxEntry := by
  obtain ⟨-, h0, hall, -⟩ := maxEntry_spec x hx
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h0
  · exact hall i

theorem Lemmas.exists_toReal_maxEntry_eq (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] := by
  obtain ⟨-, -, -, h⟩ := maxEntry_spec x hx
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, h⟩
  · exact ⟨i.succ, hi⟩


/-- `Rounding.foldl_max_spec` on the negated entries: `minEntry` is finite, below every entry
and attained. -/
private theorem Lemmas.minEntry_spec (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.minEntry ∧ toReal x.minEntry ≤ toReal x[0] ∧
      (∀ i : Fin n, toReal x.minEntry ≤ toReal x[i.succ]) ∧
      (toReal x.minEntry = toReal x[0] ∨ ∃ i : Fin n, toReal x.minEntry = toReal x[i.succ]) := by
  have hneg : ∀ i : Fin (n + 1), ROps.IsFinite (-x[i]) := fun i =>
    LawfulRoundingROps.isFinite_neg.2 (hx i)
  have H : ∀ F : K, F = Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[(0 : Fin (n + 1))]) →
      ROps.IsFinite F ∧ toReal (-x[0]) ≤ toReal F ∧
        (∀ i : Fin n, toReal (-x[i.succ]) ≤ toReal F) ∧
        (toReal F = toReal (-x[0]) ∨ ∃ i : Fin n, toReal F = toReal (-x[i.succ])) := by
    intro F hF
    subst hF
    exact Rounding.foldl_max_spec (toReal := toReal)
      (IsFinite := (ROps.IsFinite ·)) LawfulRoundingROps.isFinite_max
      LawfulRoundingROps.toReal_max (fun i : Fin n => -x[i.succ]) (fun i => hneg _) _ (hneg 0)
  have hH := H _ rfl
  rw [minEntry_eq_neg_foldl]
  generalize Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[(0 : Fin (n + 1))]) = F at hH
  obtain ⟨hf, h0, hall, hor⟩ := hH
  have hn : ∀ i : Fin (n + 1), toReal (-x[i]) = -toReal x[i] := fun i =>
    LawfulRoundingROps.toReal_neg (hx i)
  have hF : toReal (-F) = -toReal F := LawfulRoundingROps.toReal_neg hf
  have hn0 : toReal (-x[0]) = -toReal x[0] := LawfulRoundingROps.toReal_neg (hx 0)
  rw [hn0] at h0 hor
  refine ⟨LawfulRoundingROps.isFinite_neg.2 hf, ?_, fun i => ?_, ?_⟩
  · rw [hF]; linarith
  · have := hall i
    rw [hn] at this
    rw [hF]; linarith
  · rcases hor with h | ⟨i, hi⟩
    · left
      rw [hF, h]
      ring
    · right
      refine ⟨i, ?_⟩
      rw [hF, hi, hn]
      ring

theorem Lemmas.isFinite_minEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.minEntry :=
  (minEntry_spec x hx).1

theorem Lemmas.toReal_minEntry_le_toReal (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) (i : Fin (n + 1)) :
    toReal x.minEntry ≤ toReal x[i] := by
  obtain ⟨-, h0, hall, -⟩ := minEntry_spec x hx
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h0
  · exact hall i

theorem Lemmas.exists_toReal_minEntry_eq (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ∃ i : Fin (n + 1), toReal x.minEntry = toReal x[i] := by
  obtain ⟨-, -, -, h⟩ := minEntry_spec x hx
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, h⟩
  · exact ⟨i.succ, hi⟩

end MaxEntry

end NumLean.Tensor
