module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Rounding.Sqrt

@[expose] public section

/-!
# The tensor norm `rnorm` under rounding

`Tensor.instRNorm` is `rnorm x = ROps.sqrt (RCOps.re (x.dot x))`, `x.dot x` the sesquilinear
`tensorDot x.flat id x.flat id` over the `N = nI * nX` scalar components of `x`. The bound is the
prototype `BLAS.nrm2_err`: the dot law bounds `|fl(x·x) - s|` with `s = ∑ ‖xₖ‖²`, the square root
is correctly rounded (`sqrt_error_le`), and `Rounding.abs_sqrt_sub_sqrt_le_of_perturb` turns
`|s' - s| ≤ γ s + D` into `|√s' - √s| ≤ 2 γ √s + √(2 D)`. The result is a **derived theorem**, not a
field of the kernel law classes.

* `rnorm_error_le` (real storage scalar `R`, `LawfulRoundingTensorRingOps Ks R`, `re a = a`):
  `|toReal (rnorm x) - √s| ≤ (2 γ N + u (1 + 2 γ N)) √s + (1 + u) √(2 (1 + γ(N-1)) N η) + η`;
* `rnorm_error_le_complex` (`LawfulRoundingComplexTensorRingOps Ks K`, `s = ∑ ‖x̃ₖ‖²`): the same with
  `γ' = √2 γ(N+1)` for `γ N` and `D = √2 (1 + γ(N-1)) N (2 (1 + u) η)`. The finiteness of the
  imaginary part of `x.dot x` is a separate hypothesis: the finiteness of `rnorm x` only gives the
  real part.
-/

namespace NumLean.Tensor

open Tensor TensorRingOps IndexType

universe u v

/-- A `Fin` index into a tensor over `Fin n` is the `Nat` index. -/
theorem getElem_fin_eq_getElem_nat {R Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
    {n : Nat} (xs : Tensor R (Fin n)) (k : Fin n) : xs[k] = xs[(k.val : Nat)]'k.isLt := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, Tensor.getElem_toVector]
  rfl

theorem getElem_nat_congr {R Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {n : Nat}
    (xs : Tensor R (Fin n)) {a b : Nat} (h : a = b) (ha : a < n) (hb : b < n) :
    xs[a]'ha = xs[b]'hb := by
  subst h; rfl

theorem getElem_layout_eq_fin {R Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {r : Rank}
    {shape : Shape r} {N : Nat} (xs : Tensor R (Fin N)) (xmap : Layout shape h(N))
    (j : FinHTuple shape) (k : Fin N) (hk : (xmap j : Nat) = k.val) :
    (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = xs[k] :=
  (getElem_nat_congr xs hk _ k.isLt).trans (getElem_fin_eq_getElem_nat xs k).symm

/-- The identity layout at a `Fin` index. -/
theorem layout_id_fromFin (N : Nat) (j : Fin (HTuple.numel (h(N) : HTuple Nat _))) :
    ((Layout.id h(N) : Layout h(N) h(N)) (fromFin (I := FinHTuple h(N)) j) : Nat) = j.val := by
  simp [fromFin, FinHTuple.equivFin]
  rfl

theorem conj_mul_self_eq (z : ℂ) : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  rfl

section Real

variable {X : Type u} {I : Type v} {Ks : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [ToReal R] [TensorRingOps Ks R] [LawfulRoundingROps R]
  [LawfulRoundingTensorRingOps Ks R]

theorem rnorm_error_le (hre : ∀ a : R, RCOps.re (R := R) (K := R) a = a) (x : Tensor X I)
    (hfin : ROps.isFinite (RNorm.rnorm x : R) = true)
    (hn : (((nI * nX : ℕ) : ℝ) * unitRoundoff R < 1)) :
    |toReal (RNorm.rnorm x : R) -
        Real.sqrt (∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2)| ≤
      (2 * Rounding.gamma (unitRoundoff R) (nI * nX) +
          unitRoundoff R * (1 + 2 * Rounding.gamma (unitRoundoff R) (nI * nX))) *
        Real.sqrt (∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2) +
      (1 + unitRoundoff R) * Real.sqrt (2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) *
        (nI * nX : ℕ) * underflowBound R)) + underflowBound R := by
  rw [rnorm_def] at hfin ⊢
  rw [hre] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hsq := LawfulRoundingROps.sqrt_error_le hfin
  have hd := LawfulRoundingTensorRingOps.tensorDot_error_le (Ks := Ks) (R := R)
    (x.flat : Tensor R (Fin (nI * nX))) (Layout.id h(nI * nX)) (x.flat : Tensor R (Fin (nI * nX)))
    (Layout.id h(nI * nX)) hdfin (by simpa using hn)
  set s₀ := ∑ k : Fin (nI * nX), toReal ((x.flat : Tensor R (Fin (nI * nX)))[k]) ^ 2 with hs₀
  have hd' : |toReal (x.dot x) - s₀| ≤
      Rounding.gamma (unitRoundoff R) (nI * nX) * s₀ +
        (1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
          underflowBound R := by
    convert hd using 3
    · rfl
    · exact (Finset.sum_congr rfl fun j _ => by
        have hj := getElem_layout_eq_fin (x.flat : Tensor R (Fin (nI * nX))) (Layout.id h(nI * nX))
          (fromFin j) (show Fin (nI * nX) from j) (layout_id_fromFin (nI * nX) j)
        rw [sq]
        exact congrArg₂ (· * ·) (congrArg toReal hj) (congrArg toReal hj)).symm
    · rfl
    · exact (Finset.sum_congr rfl fun j _ => by
        have hj := getElem_layout_eq_fin (x.flat : Tensor R (Fin (nI * nX))) (Layout.id h(nI * nX))
          (fromFin j) (show Fin (nI * nX) from j) (layout_id_fromFin (nI * nX) j)
        exact (congrArg (fun t => |toReal t * toReal t|) hj).trans (by rw [abs_mul_self, sq])).symm
    · rfl
  have hn0 : (((nI * nX - 1 : ℕ) : ℝ) * unitRoundoff R < 1) :=
    Rounding.natCast_mul_lt_one_of_le hu (Nat.sub_le _ _) hn
  have hs₀' : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ := Rounding.gamma_nonneg hu hn
  have hγ0 := Rounding.gamma_nonneg hu hn0
  have hD : 0 ≤ (1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
      underflowBound R := by positivity
  have hp := Rounding.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀' hγ hD hd'
  set E := 2 * Rounding.gamma (unitRoundoff R) (nI * nX) * Real.sqrt s₀ +
    Real.sqrt (2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
      underflowBound R))
  set s := toReal (x.dot x)
  have hss : Real.sqrt s ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt (x.dot x)) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt (x.dot x)) - Real.sqrt s| + |Real.sqrt s - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : unitRoundoff R * Real.sqrt s ≤ unitRoundoff R * (Real.sqrt s₀ + E) :=
    mul_le_mul_of_nonneg_left hss hu
  have hS := Real.sqrt_nonneg s₀
  have hSD := Real.sqrt_nonneg (2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) *
    ((nI * nX : ℕ) : ℝ) * underflowBound R))
  nlinarith

end Real

section Complex

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [RCOps R K] [ROps R] [ToReal R] [TensorRingOps Ks K] [LawfulRoundingROps R]
  [LawfulRoundingComplexTensorRingOps Ks K]

theorem rnorm_error_le_complex (x : Tensor X I)
    (hfin : ROps.isFinite (RNorm.rnorm x : R) = true)
    (hfin_im : ROps.isFinite (RCOps.im (x.dot x : K)) = true)
    (hn : ((nI * nX + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toReal (RNorm.rnorm x : R) -
        Real.sqrt (∑ k : Fin (nI * nX),
          ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2)| ≤
      (2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)) +
          unitRoundoff R * (1 + 2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)))) *
        Real.sqrt (∑ k : Fin (nI * nX),
          ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2) +
      (1 + unitRoundoff R) * Real.sqrt (2 * (Real.sqrt 2 *
        ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
          (2 * (1 + unitRoundoff R) * underflowBound R)))) + underflowBound R := by
  rw [rnorm_def] at hfin ⊢
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hdfin := LawfulRoundingROps.isFinite_sqrt hfin
  have hsq := LawfulRoundingROps.sqrt_error_le hfin
  have hd := LawfulRoundingComplexTensorRingOps.tensorDot_error_le (Ks := Ks) (K := K)
    (x.flat : Tensor K (Fin (nI * nX))) (Layout.id h(nI * nX)) (x.flat : Tensor K (Fin (nI * nX)))
    (Layout.id h(nI * nX)) ⟨hdfin, hfin_im⟩ (by simpa using hn)
  set s₀ := ∑ k : Fin (nI * nX), ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2
    with hs₀
  have hd' : ‖RCOps.toComplex (x.dot x) - (s₀ : ℂ)‖ ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1) * s₀ +
        Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
          (2 * (1 + unitRoundoff R) * underflowBound R)) := by
    convert hd using 3
    · rfl
    · rw [hs₀, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by
        have hj := getElem_layout_eq_fin (x.flat : Tensor K (Fin (nI * nX))) (Layout.id h(nI * nX))
          (fromFin j) (show Fin (nI * nX) from j) (layout_id_fromFin (nI * nX) j)
        have hz := congrArg RCOps.toComplex hj
        exact (conj_mul_self_eq _).symm.trans
          (congrArg₂ (fun a b => (starRingEnd ℂ) a * b) hz.symm hz.symm)
    · rfl
    · exact (Finset.sum_congr rfl fun j _ => by
        have hj := getElem_layout_eq_fin (x.flat : Tensor K (Fin (nI * nX))) (Layout.id h(nI * nX))
          (fromFin j) (show Fin (nI * nX) from j) (layout_id_fromFin (nI * nX) j)
        have hz := congrArg (fun t => ‖RCOps.toComplex t‖) hj
        exact (congrArg₂ (· * ·) hz hz).trans (sq _).symm).symm
    · rfl
  have hre' : |toReal (RCOps.re (x.dot x)) - s₀| ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1) * s₀ +
        Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) * ((nI * nX : ℕ) : ℝ) *
          (2 * (1 + unitRoundoff R) * underflowBound R)) := by
    refine le_trans ?_ hd'
    have := Complex.abs_re_le_norm (RCOps.toComplex (x.dot x) - (s₀ : ℂ))
    simpa [RCOps.toComplex] using this
  have hn1 : (((nI * nX + 1 : ℕ) : ℝ) * unitRoundoff R < 1) :=
    Rounding.natCast_mul_lt_one_of_le hu (by omega) hn
  have hn0 : (((nI * nX - 1 : ℕ) : ℝ) * unitRoundoff R < 1) :=
    Rounding.natCast_mul_lt_one_of_le hu (by omega) hn
  have hs₀' : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ := mul_nonneg (Real.sqrt_nonneg 2) (Rounding.gamma_nonneg hu hn1)
  have hγ0 := Rounding.gamma_nonneg hu hn0
  have hD : 0 ≤ Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) *
      ((nI * nX : ℕ) : ℝ) * (2 * (1 + unitRoundoff R) * underflowBound R)) := by positivity
  have hp := Rounding.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀' hγ hD hre'
  set E := 2 * (Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (nI * nX + 1)) * Real.sqrt s₀ +
    Real.sqrt (2 * (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) *
      ((nI * nX : ℕ) : ℝ) * (2 * (1 + unitRoundoff R) * underflowBound R))))
  set s := toReal (RCOps.re (x.dot x))
  have hss : Real.sqrt s ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt (RCOps.re (x.dot x))) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt (RCOps.re (x.dot x))) - Real.sqrt s| + |Real.sqrt s - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : unitRoundoff R * Real.sqrt s ≤ unitRoundoff R * (Real.sqrt s₀ + E) :=
    mul_le_mul_of_nonneg_left hss hu
  have hS := Real.sqrt_nonneg s₀
  have hSD := Real.sqrt_nonneg (2 * (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (nI * nX - 1)) *
      ((nI * nX : ℕ) : ℝ) * (2 * (1 + unitRoundoff R) * underflowBound R))))
  nlinarith

end Complex

end NumLean.Tensor
