module

public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloatSpec
public import NumLean.Scalar.AdaptiveFloat.Instances
public import NumLean.SmallTensor.Internal.Scalars.AdaptiveFloat
public import NumLean.SmallTensor.MapLemmas
public import NumLean.SmallTensor.DetLemmas
/-!
# The exact determinant

`SmallTensor.det` at `AdaptiveFloat F`, for a matrix whose entries are `Within r.magExp r.gridExp`
(`EntriesWithin`) under the side conditions `r.SupportsDegree F n`, is exact, for every `n`, by one
induction on the Laplace recursion `SmallTensor.detFn`.

* `signedFold_spec` (private): the one induction, by `SmallTensor.unrolledAltSum_induction`, because
  `AdaptiveFloat F` is not a ring and `unrolledAltSum_eq_sum` does not apply. It is generic in the
  subtraction `x - y` (it adds `ε * y`, `ε ^ 2 = 1`) and in the sign `ε`.
* `altSum_spec`: the alternating sum of `k + 1` values `Within T g` is `Within (T + 2 k) g`, with the
  exact value: `signedFold_spec` with `ε = -1` and `sub_spec`.
* `sumAll_spec`: the same for the sum with every sign `+` (`SmallTensor.unrolledSum`), with the grading
  `Within (T + 2 k) g`: `signedFold_spec` with `ε = 1` at `SmallTensor.addAsSub` and `sum_spec`.
* `laplaceTerm_spec`: the side conditions of one term `a 0 j * minor j` of the Laplace expansion,
  shared by `detFn_spec` and `permFn_spec`.
* `laplaceFn_spec` (private): the one induction on the Laplace recursion, generic in the subtraction
  `x - y`, the sign `ε` and the matrix function `M` of the values (row expansion as an argument).
* `detFn_spec`: the recursion, on component functions, `laplaceFn_spec` with `ε = -1`,
  `Matrix.det` and `altSum_spec`. The grading is `Within (r.detMagExp k) (k g)`, with
  `detMagExp k = k U + k² - 1` (`detMagExp_succ`).
* `permFn_spec`: the same recursion for the permanent (every sign `+`: `laplaceFn_spec` with `ε = 1`
  at `SmallTensor.addAsSub`, `Matrix.permanent`), under the same `SupportsDegree` (the same grading and
  step count), `within_perm`, `eval_perm`, `nonoverlapping_perm`.
* `within_det`, `eval_det`, `nonoverlapping_det`, `sign_det`, `size_det_eq_zero_iff`: the theorems on
  `SmallTensor`. The value is stated through the image `A.toReal` in `ℝ`, because `matrixEquiv` needs a
  `CommRing`. An exactly singular matrix gives the empty value.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace AdaptiveFloat

variable {F : Type} {b : ℕ} [ByteRepr F b] [NeZero b] [ROps F] [IEEEBinary F]

/-- **The signed fold is exact and graded**, for any subtraction `x - y` of `AdaptiveFloat F` that
adds `ε * y` (with `ε ^ 2 = 1`) in the graded way of `hsub`. The fold `unrolledAltSum f` adds the
terms `f 0, f 1, f 2, …` with the signs `+` (even index) and `-` (odd index), so its value is
`∑ j, ε ^ j * (f j).eval` and it is `Within (T + 2 k) g` if every `f j` is `Within T g`, the margin
fits (`FitsMargin`) and every operand is within the budget of `grow` calls (`GrowBudget`). The even
steps are `sum_spec`; the odd steps are `hsub`. `altSum_spec` (`ε = -1`) and `sumAll_spec`
(`ε = 1`, `SmallTensor.addAsSub`) are its instances. -/
private theorem signedFold_spec [Sub (AdaptiveFloat F)] {ε : ℝ} (hε : ε ^ 2 = 1)
    (hsub : ∀ (x y : AdaptiveFloat F) (U₁ U₂ g₁ g₂ : ℤ), Within U₁ g₁ x → Within U₂ g₂ y →
      FitsMargin F (max U₁ U₂ + 2) → GrowBudget F y.size →
      Within (max U₁ U₂ + 2) (min g₁ g₂) (x - y) ∧ (x - y).eval = x.eval + ε * y.eval)
    {k : ℕ} (f : Fin (k + 1) → AdaptiveFloat F) {T g : ℤ}
    (hf : ∀ j, Within T g (f j)) (hV : FitsMargin F (T + 2 * k))
    (hk : ∀ j, GrowBudget F (f j).size) :
    Within (T + 2 * k) g (SmallTensor.unrolledAltSum f) ∧
      (SmallTensor.unrolledAltSum f).eval = ∑ j : Fin (k + 1), ε ^ (j : ℕ) * (f j).eval := by
  -- the partial sums are over `range`, as the motive has no bound on its index
  let G : ℕ → ℝ := fun i => if h : i < k + 1 then ε ^ i * (f ⟨i, h⟩).eval else 0
  have hsum : ∑ j : Fin (k + 1), ε ^ (j : ℕ) * (f j).eval = ∑ i ∈ Finset.range (k + 1), G i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [G, j.isLt, ↓reduceDIte, Fin.eta]
  have hexp : ∀ j : ℕ, max (T + 2 * (j : ℤ)) T + 2 = T + 2 * ((j + 1 : ℕ) : ℤ) := fun j => by
    rw [max_eq_left (by omega)]
    push_cast
    ring
  have hpow_even : ∀ m : ℕ, m % 2 = 0 → ε ^ m = 1 := fun m hm => by
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
    rw [pow_mul, hε, one_pow]
  have hpow_odd : ∀ m : ℕ, m % 2 = 1 → ε ^ m = ε := fun m hm => by
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    rw [pow_succ, pow_mul, hε, one_pow, one_mul]
  rw [hsum]
  refine SmallTensor.unrolledAltSum_induction
    (motive := fun j x => Within (T + 2 * (j : ℤ)) g x ∧ x.eval = ∑ i ∈ Finset.range (j + 1), G i)
    f (zero_add_eq _) ⟨by simpa using hf 0, by simp [G]⟩ ?_ ?_
  · intro j hj x hx hpar
    have hfit : FitsMargin F (max (T + 2 * (j : ℤ)) T + 2) :=
      hV.mono (by rw [hexp]; omega)
    obtain ⟨hs, hse⟩ := sum_spec hx.1 (hf ⟨j + 1, hj⟩) hfit (hk _)
    rw [hexp, min_self] at hs
    refine ⟨hs, ?_⟩
    have hG : G (j + 1) = (f ⟨j + 1, hj⟩).eval := by
      simp only [G, hj, ↓reduceDIte, hpow_even _ hpar, one_mul]
    rw [Finset.sum_range_succ, ← hx.2, hG]
    exact hse
  · intro j hj x hx hpar
    have hfit : FitsMargin F (max (T + 2 * (j : ℤ)) T + 2) :=
      hV.mono (by rw [hexp]; omega)
    obtain ⟨hs, hse⟩ := hsub x _ _ _ _ _ hx.1 (hf ⟨j + 1, hj⟩) hfit (hk _)
    rw [hexp, min_self] at hs
    refine ⟨hs, ?_⟩
    have hG : G (j + 1) = ε * (f ⟨j + 1, hj⟩).eval := by
      simp only [G, hj, ↓reduceDIte, hpow_odd _ hpar]
    rw [Finset.sum_range_succ, ← hx.2, hG]
    exact hse

/-- **The alternating sum is exact and graded.** The sum `f 0 - f 1 + f 2 - …` of `k + 1` values
`Within T g` is `Within (T + 2 k) g`: each of the `k` operations adds `2` to the exponent
(`sum_spec`, `sub_spec`), if that fits (`FitsMargin`) and each operand is within the budget of `grow`
calls (`GrowBudget`). -/
theorem altSum_spec {k : ℕ} (f : Fin (k + 1) → AdaptiveFloat F) {T g : ℤ}
    (hf : ∀ j, Within T g (f j)) (hV : FitsMargin F (T + 2 * k))
    (hk : ∀ j, GrowBudget F (f j).size) :
    Within (T + 2 * k) g (SmallTensor.unrolledAltSum f) ∧
      (SmallTensor.unrolledAltSum f).eval = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * (f j).eval :=
  signedFold_spec (ε := -1) (by norm_num)
    (fun x y _ _ _ _ hx hy hfit hky => by
      obtain ⟨hs, hse⟩ := sub_spec hx hy hfit hky
      exact ⟨hs, by rw [show x - y = sub x y from rfl, hse]; ring⟩)
    f hf hV hk

/-- **The sum is exact and graded.** The sum `f 0 + f 1 + …` of `k + 1` values `Within T g` is
`Within (T + 2 k) g`, under the same side conditions as `altSum_spec`. By `signedFold_spec` at
`SmallTensor.addAsSub`, as `unrolledAltSum` there is `unrolledSum` (`SmallTensor.unrolledAltSum_addAsSub`). -/
theorem sumAll_spec {k : ℕ} (f : Fin (k + 1) → AdaptiveFloat F) {T g : ℤ}
    (hf : ∀ j, Within T g (f j)) (hV : FitsMargin F (T + 2 * k))
    (hk : ∀ j, GrowBudget F (f j).size) :
    Within (T + 2 * k) g (SmallTensor.unrolledSum f) ∧
      (SmallTensor.unrolledSum f).eval = ∑ j : Fin (k + 1), (f j).eval := by
  have h := @signedFold_spec F _ _ _ _ _ SmallTensor.addAsSub 1 (by norm_num)
    (fun x y _ _ _ _ hx hy hfit hky => by
      obtain ⟨hs, hse⟩ := sum_spec hx hy hfit hky
      exact ⟨hs, by rw [one_mul]; exact hse⟩)
    k f T g hf hV hk
  rw [SmallTensor.unrolledAltSum_addAsSub] at h
  simpa using h

variable {r : InputRange}

/-- **One term of the Laplace expansion**: if the entries are `Within r.magExp r.gridExp`, the minor
is `Within (r.detMagExp (m + 1)) ((m + 1) * r.gridExp)` and `r.SupportsDegree F (m + 2)`, then the
term `a 0 j * minor` is `Within (r.magExp + r.detMagExp (m + 1) + 1) ((m + 2) * r.gridExp)` with
value the product of the values, and it is within the budget of `grow` calls of the sum of the
terms. The side conditions are derived here once, for the determinant and the permanent. -/
theorem laplaceTerm_spec {m : ℕ} (hr : r.SupportsDegree F (m + 1 + 1))
    (a : Fin (m + 1 + 1) → Fin (m + 1 + 1) → AdaptiveFloat F)
    (ha : ∀ i j, Within r.magExp r.gridExp (a i j))
    (minor : Fin (m + 1 + 1) → AdaptiveFloat F)
    (hminor : ∀ j, Within (r.detMagExp (m + 1)) ((m + 1 : ℕ) * r.gridExp) (minor j))
    (j : Fin (m + 1 + 1)) :
    Within (r.magExp + r.detMagExp (m + 1) + 1) (((m + 1 + 1 : ℕ) : ℤ) * r.gridExp)
        (a 0 j * minor j) ∧
      (a 0 j * minor j).eval = (a 0 j).eval * (minor j).eval ∧
      GrowBudget F (a 0 j * minor j).size := by
  have hU := hr.mag_nonneg
  have hg := hr.grid_nonpos
  let S := r.detSize (m + 1 + 1)
  have hT : r.magExp + r.detMagExp (m + 1) + 1 + 2 * ((m + 1 : ℕ) : ℤ) =
      r.detMagExp (m + 1 + 1) := (r.detMagExp_succ (m + 1)).symm
  have hTle : r.magExp + r.detMagExp (m + 1) + 1 ≤ r.detMagExp (m + 1 + 1) := by
    rw [← hT]; omega
  have hgrid : r.gridExp + ((m + 1 : ℕ) : ℤ) * r.gridExp = ((m + 1 + 1 : ℕ) : ℤ) * r.gridExp := by
    push_cast; ring
  have hexact : ProductExact F (r.gridExp + ((m + 1 : ℕ) : ℤ) * r.gridExp) := by
    rw [hgrid]; exact hr.productExact
  have hfit : FitsMargin F (r.magExp + r.detMagExp (m + 1) + 1) := hr.fitsMargin.mono hTle
  -- the sizes of the operands of `mul`
  have hentry : (a 0 j).size ≤ S := by
    have h1 : Within (r.detMagExp 1) ((1 : ℕ) * r.gridExp) (a 0 j) := by
      rw [InputRange.detMagExp_one]; simpa using ha 0 j
    exact (InputRange.size_le_detSize h1).trans (InputRange.detSize_mono hU hg (by omega))
  have hminorSize : (minor j).size ≤ S :=
    (InputRange.size_le_detSize (hminor j)).trans (InputRange.detSize_mono hU hg (by omega))
  have hbudget : GrowBudget F (4 * (a 0 j).size * (minor j).size + 1) := by
    refine hr.growBudget.mono ?_
    have := Nat.mul_le_mul hentry hminorSize
    have hS : r.detSize (m + 1 + 1) = S := rfl
    rw [hS]
    nlinarith
  have h := mul_spec (ha 0 j) (hminor j) hexact hfit hbudget
  rw [hgrid] at h
  refine ⟨h.1, h.2, ?_⟩
  refine hr.growBudget.mono ?_
  have h' : (a 0 j * minor j).size ≤ r.detSize (m + 1 + 1) :=
    InputRange.size_le_detSize (h.1.mono hTle le_rfl)
  have hS : r.detSize (m + 1 + 1) = S := rfl
  rw [hS] at h' ⊢
  nlinarith

/-- **The Laplace recursion is exact and graded**, for any subtraction `x - y` of `AdaptiveFloat F`
(the one `SmallTensor.detFn` uses) and sign `ε`: if `hfold` is the signed-fold theorem at that
subtraction (`altSum_spec` for `ε = -1`, `sumAll_spec` for `ε = 1`) and `M` is the matrix function
of the values, given by its expansion along the first row, `hM2`, and `hM1` at size one, then `detFn (m + 1) a` is
`Within (r.detMagExp (m + 1)) ((m + 1) * r.gridExp)` and its value is `M` of the values of the
entries. One induction on `m`, with `laplaceTerm_spec` for the terms. `detFn_spec` and `permFn_spec`
are its two instances. -/
private theorem laplaceFn_spec [Sub (AdaptiveFloat F)] {ε : ℝ}
    (M : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hM1 : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, M A = A 0 0)
    (hM2 : ∀ {n : ℕ} (A : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ),
      M A = ∑ j : Fin (n + 1 + 1), ε ^ (j : ℕ) * (A 0 j * M (A.submatrix Fin.succ j.succAbove)))
    (hfold : ∀ {k : ℕ} (f : Fin (k + 1) → AdaptiveFloat F) {T g : ℤ},
      (∀ j, Within T g (f j)) → FitsMargin F (T + 2 * k) → (∀ j, GrowBudget F (f j).size) →
      Within (T + 2 * k) g (SmallTensor.unrolledAltSum f) ∧
        (SmallTensor.unrolledAltSum f).eval = ∑ j : Fin (k + 1), ε ^ (j : ℕ) * (f j).eval)
    {m : ℕ} (hr : r.SupportsDegree F (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → AdaptiveFloat F)
    (ha : ∀ i j, Within r.magExp r.gridExp (a i j)) :
    let d := SmallTensor.detFn (m + 1) a
    Within (r.detMagExp (m + 1)) ((m + 1 : ℕ) * r.gridExp) d ∧
      d.eval = M (Matrix.of fun i j => (a i j).eval) := by
  induction m with
  | zero =>
    intro d
    have hd : d = a 0 0 := rfl
    rw [hd, InputRange.detMagExp_one]
    exact ⟨by simpa using ha 0 0, by rw [hM1]; rfl⟩
  | succ m ih =>
    intro d
    have hT : r.magExp + r.detMagExp (m + 1) + 1 + 2 * ((m + 1 : ℕ) : ℤ) =
        r.detMagExp (m + 1 + 1) := (r.detMagExp_succ (m + 1)).symm
    -- the minors, by the induction hypothesis
    let minor (j : Fin (m + 1 + 1)) : AdaptiveFloat F :=
      SmallTensor.detFn (m + 1) fun i k => a i.succ (j.succAbove k)
    have hminor (j : Fin (m + 1 + 1)) := ih hr.pred (fun i k => a i.succ (j.succAbove k))
      (fun i k => ha _ _)
    -- the terms of the signed sum
    let term (j : Fin (m + 1 + 1)) : AdaptiveFloat F := a 0 j * minor j
    have hterm (j : Fin (m + 1 + 1)) := laplaceTerm_spec hr a ha minor (fun j => (hminor j).1) j
    have hd : d = SmallTensor.unrolledAltSum term := rfl
    obtain ⟨hw, hv⟩ := hfold term (fun j => (hterm j).1)
      (by rw [hT]; exact hr.fitsMargin) (fun j => (hterm j).2.2)
    rw [hT] at hw
    rw [hd]
    refine ⟨hw, ?_⟩
    rw [hv, hM2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hterm j).2.1, (hminor j).2]
    rfl

/-- **The Laplace recursion is exact and graded**, for every size: if the entries `a i j` are
`Within r.magExp r.gridExp` and `r.SupportsDegree F (m + 1)`, then `detFn (m + 1) a` is
`Within (r.detMagExp (m + 1)) ((m + 1) * r.gridExp)` and its value is the determinant of the values
of the entries. -/
theorem detFn_spec {m : ℕ} (hr : r.SupportsDegree F (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → AdaptiveFloat F)
    (ha : ∀ i j, Within r.magExp r.gridExp (a i j)) :
    let d := SmallTensor.detFn (m + 1) a
    Within (r.detMagExp (m + 1)) ((m + 1 : ℕ) * r.gridExp) d ∧
      d.eval = (Matrix.of fun i j => (a i j).eval).det :=
  laplaceFn_spec (ε := -1) (fun A => A.det) (fun A => by simp [Matrix.det_unique])
    (fun A => by rw [Matrix.det_succ_row_zero]; simp only [mul_assoc]) altSum_spec hr a ha

/-- **The permanent recursion is exact and graded**, for every size, under the same conditions as
`detFn_spec`: every sign is `+`, so the grading and the step count are those of the determinant. -/
theorem permFn_spec {m : ℕ} (hr : r.SupportsDegree F (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → AdaptiveFloat F)
    (ha : ∀ i j, Within r.magExp r.gridExp (a i j)) :
    let d := SmallTensor.permFn (m + 1) a
    Within (r.detMagExp (m + 1)) ((m + 1 : ℕ) * r.gridExp) d ∧
      d.eval = (Matrix.of fun i j => (a i j).eval).permanent :=
  @laplaceFn_spec F _ _ _ _ _ r SmallTensor.addAsSub 1 (fun A => A.permanent)
    (fun A => by simp [Matrix.permanent_unique])
    (fun A => by rw [Matrix.permanent_succ_row_zero]; simp)
    (fun {k} f {T g} hf hV hk => by
      obtain ⟨h1, h2⟩ := sumAll_spec f hf hV hk
      rw [← SmallTensor.unrolledAltSum_addAsSub] at h1 h2
      simpa using ⟨h1, h2⟩)
    m hr a ha

/-- The entries of `A` are `Within r.magExp r.gridExp`: the hypothesis of the exact determinant. -/
def EntriesWithin {n : ℕ} (r : InputRange) (A : SmallTensor (AdaptiveFloat F) h(n, n)) : Prop :=
  ∀ (i j : ℕ) (hi : i < n) (hj : j < n), Within r.magExp r.gridExp (A[i, j])

variable {n : ℕ} {A : SmallTensor (AdaptiveFloat F) h(n, n)}

/-- **The grading of the exact determinant**: for `n ≥ 1`, `det A` is
`Within (r.detMagExp n) (n * r.gridExp)`. At `n = 0`, `det A = 1`, which is not on that range. -/
theorem within_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) (hn : 1 ≤ n) :
    Within (r.detMagExp n) (n * r.gridExp) A.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [SmallTensor.det_eq_detFn]
  exact (detFn_spec hr _ fun i j => hA i j i.2 j.2).1

/-- **The exact determinant**: the value of `det A` is the determinant of the image of `A` in `ℝ`,
for every `n`. -/
theorem eval_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.eval = (SmallTensor.matrixEquiv A.toReal).det := by
  rw [SmallTensor.det_eq_detFn]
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
    rw [SmallTensor.det_eq_detFn]
    exact nonoverlapping_one
  | succ m => exact (within_det hA hr (by omega)).nonoverlapping

/-- The sign of `det A` is the exact sign of the determinant of the image of `A` in `ℝ`. -/
theorem sign_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.sign = SignType.sign (SmallTensor.matrixEquiv A.toReal).det := by
  rw [sign_eq_sign_eval (nonoverlapping_det hA hr), eval_det hA hr]

/-- An exactly singular matrix, and only such a matrix, gives the empty value. -/
theorem size_det_eq_zero_iff (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.size = 0 ↔ (SmallTensor.matrixEquiv A.toReal).det = 0 := by
  rw [← eval_det hA hr, eval_eq_zero_iff (nonoverlapping_det hA hr)]

/-- **The grading of the exact permanent**: for `n ≥ 1`, `perm A` is
`Within (r.detMagExp n) (n * r.gridExp)`. At `n = 0`, `perm A = 1`, which is not on that range. -/
theorem within_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) (hn : 1 ≤ n) :
    Within (r.detMagExp n) (n * r.gridExp) A.perm := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [SmallTensor.perm_eq_permFn]
  exact (permFn_spec hr _ fun i j => hA i j i.2 j.2).1

/-- **The exact permanent**: the value of `perm A` is the permanent of the image of `A` in `ℝ`, for
every `n`. -/
theorem eval_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.perm.eval = (SmallTensor.matrixEquiv A.toReal).permanent := by
  rw [SmallTensor.perm_eq_permFn]
  cases n with
  | zero =>
    show (1 : AdaptiveFloat F).eval = _
    rw [eval_one]
    simp [Matrix.permanent_isEmpty]
  | succ m =>
    rw [(permFn_spec hr (fun i j => A[(i, j)]) fun i j => hA i j i.2 j.2).2]
    congr 1

/-- The components of `perm A` are nonoverlapping, for every `n`. -/
theorem nonoverlapping_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.perm.Nonoverlapping := by
  cases n with
  | zero =>
    rw [SmallTensor.perm_eq_permFn]
    exact nonoverlapping_one
  | succ m => exact (within_perm hA hr (by omega)).nonoverlapping

end AdaptiveFloat

end NumLean
