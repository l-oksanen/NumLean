module

public import NumLean.Data.Scalars.AdaptiveFloat.InputRange
public import NumLean.Data.Scalars.AdaptiveFloat.Scalar
public import NumLean.Data.STensor.Map
@[expose] public section

/-!
# The exact determinant

`STensor.det` at `AdaptiveFloat F`, for a matrix whose entries are `Within r.magExp r.gridExp`
(`EntriesWithin`) under the side conditions `r.SupportsDegree F n`, is exact, for every `n`, by one
induction on the Laplace recursion `STensor.detFn`.

* `altSum_spec`: the alternating sum of `k + 1` values `Within T g` is `Within (T + 2 k) g`, with the
  exact value. By `STensor.unrolledAltSum_induction`, because `AdaptiveFloat F` is not a ring and
  `unrolledAltSum_eq_sum` does not apply.
* `detFn_spec`: the recursion, on component functions. The grading is
  `Within (r.detMagExp k) (k g)`, with `detMagExp k = k U + k² - 1` (`detMagExp_succ`).
* `within_det`, `eval_det`, `nonoverlapping_det`, `sign_det`, `size_det_eq_zero_iff`: the theorems on
  `STensor`. The value is stated through the image `A.toReal` in `ℝ`, because `matrixEquiv` needs a
  `CommRing`. An exactly singular matrix gives the empty value.
-/

namespace NumLean

open Tensor FinHTuple

namespace AdaptiveFloat

variable {F : Type} {b : ℕ} [ByteRepr F b] [NeZero b] [ROps F] [IEEEBinary F]

/-- **The alternating sum is exact and graded.** The sum `f 0 - f 1 + f 2 - …` of `k + 1` values
`Within T g` is `Within (T + 2 k) g`: each of the `k` operations adds `2` to the exponent
(`sum_spec`, `sub_spec`), if that fits (`FitsMargin`) and each operand is within the budget of `grow`
calls (`GrowBudget`). -/
theorem altSum_spec {k : ℕ} (f : Fin (k + 1) → AdaptiveFloat F) {T g : ℤ}
    (hf : ∀ j, Within T g (f j)) (hV : FitsMargin F (T + 2 * k))
    (hk : ∀ j, GrowBudget F (f j).size) :
    Within (T + 2 * k) g (STensor.unrolledAltSum f) ∧
      (STensor.unrolledAltSum f).eval = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * (f j).eval := by
  -- the partial sums are over `range`, as the motive has no bound on its index
  let G : ℕ → ℝ := fun i => if h : i < k + 1 then (-1) ^ i * (f ⟨i, h⟩).eval else 0
  have hsum : ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * (f j).eval = ∑ i ∈ Finset.range (k + 1), G i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [G, j.isLt, ↓reduceDIte, Fin.eta]
  have hexp : ∀ j : ℕ, max (T + 2 * (j : ℤ)) T + 2 = T + 2 * ((j + 1 : ℕ) : ℤ) := fun j => by
    rw [max_eq_left (by omega)]
    push_cast
    ring
  rw [hsum]
  refine STensor.unrolledAltSum_induction
    (motive := fun j x => Within (T + 2 * (j : ℤ)) g x ∧ x.eval = ∑ i ∈ Finset.range (j + 1), G i)
    f (zero_add_eq _) ⟨by simpa using hf 0, by simp [G]⟩ ?_ ?_
  · intro j hj x hx hpar
    have hfit : FitsMargin F (max (T + 2 * (j : ℤ)) T + 2) :=
      hV.mono (by rw [hexp]; omega)
    obtain ⟨hs, hse⟩ := sum_spec hx.1 (hf ⟨j + 1, hj⟩) hfit (hk _)
    rw [hexp, min_self] at hs
    refine ⟨hs, ?_⟩
    have hG : G (j + 1) = (f ⟨j + 1, hj⟩).eval := by
      simp only [G, hj, ↓reduceDIte, (Nat.even_iff.2 hpar).neg_one_pow, one_mul]
    rw [Finset.sum_range_succ, ← hx.2, hG]
    exact hse
  · intro j hj x hx hpar
    have hfit : FitsMargin F (max (T + 2 * (j : ℤ)) T + 2) :=
      hV.mono (by rw [hexp]; omega)
    obtain ⟨hs, hse⟩ := sub_spec hx.1 (hf ⟨j + 1, hj⟩) hfit (hk _)
    rw [hexp, min_self] at hs
    refine ⟨hs, ?_⟩
    have hG : G (j + 1) = -(f ⟨j + 1, hj⟩).eval := by
      simp only [G, hj, ↓reduceDIte, (Nat.odd_iff.2 hpar).neg_one_pow, neg_one_mul]
    rw [Finset.sum_range_succ, ← hx.2, hG, ← sub_eq_add_neg]
    exact hse

variable {r : InputRange}

/-- **The Laplace recursion is exact and graded**, for every size: if the entries `a i j` are
`Within r.magExp r.gridExp` and `r.SupportsDegree F (m + 1)`, then `detFn (m + 1) a` is
`Within (r.detMagExp (m + 1)) ((m + 1) * r.gridExp)` and its value is the determinant of the values
of the entries. -/
theorem detFn_spec {m : ℕ} (hr : r.SupportsDegree F (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → AdaptiveFloat F)
    (ha : ∀ i j, Within r.magExp r.gridExp (a i j)) :
    let d := STensor.detFn (m + 1) a
    Within (r.detMagExp (m + 1)) ((m + 1 : ℕ) * r.gridExp) d ∧
      d.eval = (Matrix.of fun i j => (a i j).eval).det := by
  induction m with
  | zero =>
    intro d
    have hd : d = a 0 0 := rfl
    rw [hd, InputRange.detMagExp_one]
    exact ⟨by simpa using ha 0 0, by simp [Matrix.det_unique]⟩
  | succ m ih =>
    intro d
    have hU := hr.mag_nonneg
    have hg := hr.grid_nonpos
    let S := r.detSize (m + 1 + 1)
    let T : ℤ := r.magExp + r.detMagExp (m + 1) + 1
    have hT : T + 2 * ((m + 1 : ℕ) : ℤ) = r.detMagExp (m + 1 + 1) :=
      (r.detMagExp_succ (m + 1)).symm
    have hTle : T ≤ r.detMagExp (m + 1 + 1) := by rw [← hT]; omega
    have hgrid : r.gridExp + ((m + 1 : ℕ) : ℤ) * r.gridExp = ((m + 1 + 1 : ℕ) : ℤ) * r.gridExp := by
      push_cast; ring
    have hexact : ProductExact F (r.gridExp + ((m + 1 : ℕ) : ℤ) * r.gridExp) := by
      rw [hgrid]; exact hr.productExact
    have hfit : FitsMargin F (r.magExp + r.detMagExp (m + 1) + 1) := hr.fitsMargin.mono hTle
    -- the minors, by the induction hypothesis
    let minor (j : Fin (m + 1 + 1)) : AdaptiveFloat F :=
      STensor.detFn (m + 1) fun i k => a i.succ (j.succAbove k)
    have hminor (j : Fin (m + 1 + 1)) := ih hr.pred (fun i k => a i.succ (j.succAbove k))
      (fun i k => ha _ _)
    -- the sizes of the operands of `mul`
    have hentry (i j : Fin (m + 1 + 1)) : (a i j).size ≤ S := by
      have h1 : Within (r.detMagExp 1) ((1 : ℕ) * r.gridExp) (a i j) := by
        rw [InputRange.detMagExp_one]; simpa using ha i j
      exact (InputRange.size_le_detSize h1).trans (InputRange.detSize_mono hU hg (by omega))
    have hminorSize (j : Fin (m + 1 + 1)) : (minor j).size ≤ S :=
      (InputRange.size_le_detSize (hminor j).1).trans (InputRange.detSize_mono hU hg (by omega))
    have hbudget (j : Fin (m + 1 + 1)) :
        GrowBudget F (4 * (a 0 j).size * (minor j).size + 1) := by
      refine hr.growBudget.mono ?_
      have := Nat.mul_le_mul (hentry 0 j) (hminorSize j)
      have hS : r.detSize (m + 1 + 1) = S := rfl
      rw [hS]
      nlinarith
    -- the terms of the alternating sum
    let term (j : Fin (m + 1 + 1)) : AdaptiveFloat F := a 0 j * minor j
    have hterm (j : Fin (m + 1 + 1)) :
        Within T (((m + 1 + 1 : ℕ) : ℤ) * r.gridExp) (term j) ∧
          (term j).eval = (a 0 j).eval * (minor j).eval := by
      have h := mul_spec (ha 0 j) (hminor j).1 hexact hfit (hbudget j)
      rw [hgrid] at h
      exact h
    have htermSize (j : Fin (m + 1 + 1)) : GrowBudget F (term j).size := by
      refine hr.growBudget.mono ?_
      have h := InputRange.size_le_detSize ((hterm j).1.mono hTle le_rfl)
      have hS : r.detSize (m + 1 + 1) = S := rfl
      rw [hS] at h ⊢
      nlinarith
    have hd : d = STensor.unrolledAltSum term := rfl
    obtain ⟨hw, hv⟩ := altSum_spec term (fun j => (hterm j).1)
      (by rw [hT]; exact hr.fitsMargin) htermSize
    rw [hT] at hw
    rw [hd]
    refine ⟨hw, ?_⟩
    rw [hv, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hterm j).2, (hminor j).2, mul_assoc]
    rfl

/-- The entries of `A` are `Within r.magExp r.gridExp`: the hypothesis of the exact determinant. -/
def EntriesWithin {n : ℕ} (r : InputRange) (A : STensor (AdaptiveFloat F) h(n, n)) : Prop :=
  ∀ (i j : ℕ) (hi : i < n) (hj : j < n), Within r.magExp r.gridExp (A[i, j])

variable {n : ℕ} {A : STensor (AdaptiveFloat F) h(n, n)}

/-- **The grading of the exact determinant**: for `n ≥ 1`, `det A` is
`Within (r.detMagExp n) (n * r.gridExp)`. At `n = 0`, `det A = 1`, which is not on that range. -/
theorem within_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) (hn : 1 ≤ n) :
    Within (r.detMagExp n) (n * r.gridExp) A.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [STensor.det_eq_detFn]
  exact (detFn_spec hr _ fun i j => hA i j i.2 j.2).1

/-- **The exact determinant**: the value of `det A` is the determinant of the image of `A` in `ℝ`,
for every `n`. -/
theorem eval_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.eval = (STensor.matrixEquiv A.toReal).det := by
  rw [STensor.det_eq_detFn]
  cases n with
  | zero =>
    show (1 : AdaptiveFloat F).eval = _
    rw [eval_one]
    simp
  | succ m =>
    rw [(detFn_spec hr (fun i j => A[(i, j)]) fun i j => hA i j i.2 j.2).2]
    congr 1

/-- The components of `det A` are nonoverlapping, for every `n`. -/
theorem nonoverlapping_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.Nonoverlapping := by
  cases n with
  | zero =>
    rw [STensor.det_eq_detFn]
    exact nonoverlapping_one
  | succ m => exact (within_det hA hr (by omega)).nonoverlapping

/-- The sign of `det A` is the exact sign of the determinant of the image of `A` in `ℝ`. -/
theorem sign_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.sign = SignType.sign (STensor.matrixEquiv A.toReal).det := by
  rw [sign_eq_sign_eval (nonoverlapping_det hA hr), eval_det hA hr]

/-- An exactly singular matrix, and only such a matrix, gives the empty value. -/
theorem size_det_eq_zero_iff (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.size = 0 ↔ (STensor.matrixEquiv A.toReal).det = 0 := by
  rw [← eval_det hA hr, eval_eq_zero_iff (nonoverlapping_det hA hr)]

end AdaptiveFloat

end NumLean
