module

public import NumLean.Data.Scalars.AdaptiveFloat.Sum
@[expose] public section

/-!
# Scaling an expansion by a float

`scale e b` multiplies every component of `e` by `b` with `twoProd` and grows both parts into an
accumulator: `2 * e.size` calls of `grow`. It is composed from `grow` only, so its proof is
`growAll_spec` plus the facts about `twoProd` below. Shewchuk's Scale-Expansion would need strong
nonoverlap and round-to-even.

* `scaleParts e b`: the list model of the parts, `scale_eq_growAll`.
* `abs_fst_add_abs_snd_twoProd_le`: `|p| + |l| ≤ growFactor F * |a b|` for `(p, l) = twoProd a b`.
* `twoProd_hunder`: a product of numbers on grids with `ProductExact` is zero or above
  `exactProductBound F`, the underflow hypothesis of `twoProd_spec`.
* `scale_spec`: the graded exactness theorem.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- `e * b`: `twoProd` of every component with `b`, both parts grown into the accumulator. -/
@[inline] def scale (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  foldComps (fun acc x =>
    let st := IEEEBinary.twoProd x b
    grow (grow acc st.1) st.2) empty e

/-- The list model of the parts `scale` grows: the two parts of `twoProd x b` for every component
`x` of the list, in order. -/
def scaleParts (l : List F) (b : F) : List F :=
  l.flatMap fun x => [(IEEEBinary.twoProd x b).1, (IEEEBinary.twoProd x b).2]

theorem scaleParts_nil (b : F) : scaleParts ([] : List F) b = [] := rfl

theorem scaleParts_cons (x : F) (l : List F) (b : F) :
    scaleParts (x :: l) b =
      (IEEEBinary.twoProd x b).1 :: (IEEEBinary.twoProd x b).2 :: scaleParts l b := by
  simp [scaleParts]

theorem length_scaleParts (l : List F) (b : F) : (scaleParts l b).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [scaleParts_cons]; simp only [List.length_cons, ih]; omega

theorem growAll_scaleParts (acc : AdaptiveFloat F) (l : List F) (b : F) :
    growAll acc (scaleParts l b) =
      l.foldl (fun acc x =>
        let st := IEEEBinary.twoProd x b
        grow (grow acc st.1) st.2) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => rw [scaleParts_cons, growAll_cons, growAll_cons, ih]; rfl

/-- `scale` is `growAll` of the parts. -/
theorem scale_eq_growAll (e : AdaptiveFloat F) (b : F) :
    scale e b = growAll empty (scaleParts e.toList b) := by
  rw [growAll_scaleParts, scale, foldComps_eq_foldl]

/-! ### Facts about `twoProd` -/

/-- The parts of `twoProd` have magnitude sum at most `growFactor F * |a b|`. -/
theorem abs_fst_add_abs_snd_twoProd_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hover : |toReal a * toReal b| ≤ maxFinite F)
    (hunder : toReal a * toReal b = 0 ∨ exactProductBound F ≤ |toReal a * toReal b|) :
    |toReal (twoProd a b).1| + |toReal (twoProd a b).2| ≤ growFactor F * |toReal a * toReal b| := by
  obtain ⟨-, -, hsum, hrel⟩ := twoProd_spec ha hb hover hunder
  have hu : 0 < unitRoundoff F := unitRoundoff_pos
  have hu4 : unitRoundoff F ≤ 1 / 4 := by
    have := unitRoundoff_le_two_zpow_neg (F := F) (k := 2) (two_le_precision F)
    norm_num at this ⊢
    simpa using this
  set p := toReal (twoProd a b).1
  set l := toReal (twoProd a b).2
  set u := unitRoundoff F
  have hp : |p| ≤ |toReal a * toReal b| + |l| := by
    have : p = toReal a * toReal b - l := by linarith
    rw [this]
    exact (abs_sub _ _).trans le_rfl
  have hp0 := abs_nonneg p
  have hab := abs_nonneg (toReal a * toReal b)
  rw [growFactor_eq]
  -- `(1 - u) |p| ≤ |a b|`, and `(1 + u) ≤ (1 + 8 u) (1 - u)`
  have h1 : (1 - u) * |p| ≤ |toReal a * toReal b| := by nlinarith
  nlinarith [mul_nonneg hu.le hp0, mul_nonneg hu.le hab]

/-- A product of numbers on the grids `2 ^ g₁` and `2 ^ g₂`, with `ProductExact F (g₁ + g₂)`, is
zero or at least `exactProductBound F`: the underflow hypothesis of `twoProd_spec`. -/
theorem twoProd_hunder {a b : F} {g₁ g₂ : ℤ} (ha : Rounding.OnGrid g₁ (toReal a))
    (hb : Rounding.OnGrid g₂ (toReal b)) (hexact : ProductExact F (g₁ + g₂)) :
    toReal a * toReal b = 0 ∨ exactProductBound F ≤ |toReal a * toReal b| := by
  by_cases h0 : toReal a * toReal b = 0
  · exact Or.inl h0
  · exact Or.inr (hexact.exactProductBound_le.trans ((ha.mul hb).two_zpow_le_abs h0))

/-! ### The parts, by induction on the list -/

/-- The per-component hypotheses of `twoProd_spec`. -/
abbrev TwoProdOK (x b : F) : Prop :=
  ROps.IsFinite x ∧ |toReal x * toReal b| ≤ maxFinite F ∧
    (toReal x * toReal b = 0 ∨ exactProductBound F ≤ |toReal x * toReal b|)

theorem isFinite_scaleParts {l : List F} {b : F} (hb : ROps.IsFinite b)
    (hP : ∀ x ∈ l, TwoProdOK x b) : ∀ y ∈ scaleParts l b, ROps.IsFinite y := by
  induction l with
  | nil => simp [scaleParts_nil]
  | cons x l ih =>
    obtain ⟨hx, hov, hun⟩ := hP x (by simp)
    obtain ⟨hp, he, -, -⟩ := twoProd_spec hx hb hov hun
    intro y hy
    rw [scaleParts_cons] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hp
    rcases List.mem_cons.1 hy with rfl | hy
    · exact he
    · exact ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)) y hy

theorem onGrid_scaleParts {l : List F} {b : F} {g₁ g₂ : ℤ} (hb : ROps.IsFinite b)
    (hP : ∀ x ∈ l, TwoProdOK x b) (hlg : ∀ x ∈ l, Rounding.OnGrid g₁ (toReal x))
    (hbg : Rounding.OnGrid g₂ (toReal b)) :
    ∀ y ∈ scaleParts l b, Rounding.OnGrid (g₁ + g₂) (toReal y) := by
  induction l with
  | nil => simp [scaleParts_nil]
  | cons x l ih =>
    obtain ⟨hx, hov, hun⟩ := hP x (by simp)
    obtain ⟨hp, he⟩ := onGrid_twoProd hx hb hov hun (hlg x (by simp)) hbg
    intro y hy
    rw [scaleParts_cons] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hp
    rcases List.mem_cons.1 hy with rfl | hy
    · exact he
    · exact ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))
        (fun z hz => hlg z (List.mem_cons_of_mem _ hz)) y hy

theorem sum_scaleParts {l : List F} {b : F} (hb : ROps.IsFinite b)
    (hP : ∀ x ∈ l, TwoProdOK x b) :
    ((scaleParts l b).map toReal).sum = (l.map toReal).sum * toReal b := by
  induction l with
  | nil => simp [scaleParts_nil]
  | cons x l ih =>
    obtain ⟨hx, hov, hun⟩ := hP x (by simp)
    obtain ⟨-, -, hsum, -⟩ := twoProd_spec hx hb hov hun
    rw [scaleParts_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)), List.map_cons, List.sum_cons]
    linarith

theorem magSum_scaleParts_le {l : List F} {b : F} (hb : ROps.IsFinite b)
    (hP : ∀ x ∈ l, TwoProdOK x b) :
    Rounding.magSum ((scaleParts l b).map toReal) ≤
      growFactor F * (Rounding.magSum (l.map toReal) * |toReal b|) := by
  induction l with
  | nil => simp [scaleParts_nil]
  | cons x l ih =>
    obtain ⟨hx, hov, hun⟩ := hP x (by simp)
    have h1 := abs_fst_add_abs_snd_twoProd_le hx hb hov hun
    have h2 := ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))
    rw [scaleParts_cons, List.map_cons, List.map_cons, Rounding.magSum_cons, Rounding.magSum_cons,
      List.map_cons, Rounding.magSum_cons, abs_mul] at *
    nlinarith

/-! ### `scale_spec` -/

/-- What `scale e b` guarantees on the grid `2 ^ g`: the result `s` is nonoverlapping, on the grid,
exact, within the magnitude bound `growFactor F ^ (2 * e.size + 1) * (e.magSum * |b|)`, and has at
most `2 * e.size` components. -/
structure ScaleSpec (e : AdaptiveFloat F) (b : F) (g : ℤ) (s : AdaptiveFloat F) : Prop where
  /-- the components of the result are nonoverlapping -/
  nonoverlapping : s.Nonoverlapping
  /-- the components of the result are on the grid `2 ^ g` -/
  onGrid : ∀ x ∈ s.values, Rounding.OnGrid g x
  /-- the value is exact -/
  eval_eq : s.eval = e.eval * toReal b
  /-- the magnitude sum is at most `growFactor F ^ (2 * e.size + 1)` times that of the products -/
  magSum_le : s.magSum ≤ growFactor F ^ (2 * e.size + 1) * (e.magSum * |toReal b|)
  /-- there are at most two components per component of `e` -/
  size_le : s.size ≤ 2 * e.size

/-- **`scale` is exact and graded.** If `e` is `Within U₁ g₁`, `b` is a finite float of magnitude
at most `2 ^ U₂` on the grid `2 ^ g₂`, the products are above the exact range
(`ProductExact F (g₁ + g₂)`), the magnitude fits (`FitsMargin`) and the `2 * e.size + 1` calls of
`grow` are within budget (`GrowBudget`), then `scale e b` is nonoverlapping, on the grid
`2 ^ (g₁ + g₂)`, has value `e.eval * toReal b`, magnitude sum at most
`growFactor F ^ (2 * e.size + 1) * (e.magSum * |toReal b|)`, and at most `2 * e.size` components. -/
theorem scale_spec {e : AdaptiveFloat F} {b : F} {U₁ U₂ g₁ g₂ : ℤ} (he : Within U₁ g₁ e)
    (hb : ROps.IsFinite b) (hbU : |toReal b| ≤ 2 ^ U₂) (hbg : Rounding.OnGrid g₂ (toReal b))
    (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (2 * e.size + 1)) : ScaleSpec e b (g₁ + g₂) (scale e b) := by
  have hc : 1 ≤ growFactor F := one_le_growFactor
  have hcpow := hk.growFactor_pow_le
  have hmem : ∀ x ∈ e.toList, |toReal x| ≤ 2 ^ U₁ := fun x hx =>
    (Rounding.abs_le_magSum_of_mem (List.mem_map_of_mem hx)).trans he.magSum_le
  have hb0 := abs_nonneg (toReal b)
  have hP : ∀ x ∈ e.toList, TwoProdOK x b := by
    intro x hx
    have hxg : Rounding.OnGrid g₁ (toReal x) := he.onGrid _ (List.mem_map_of_mem hx)
    refine ⟨he.nonoverlapping.isFinite hx, ?_, twoProd_hunder hxg hbg hexact⟩
    have h1 : |toReal x * toReal b| ≤ 2 ^ (U₁ + U₂) := by
      rw [abs_mul, zpow_add₀ two_ne_zero]
      exact mul_le_mul (hmem x hx) hbU hb0 (by positivity)
    have h2 := hV.two_zpow_le_maxFinite
    have h3 : (2 : ℝ) ^ (U₁ + U₂) ≤ 2 ^ (U₁ + U₂ + 1 + 2) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hl := isFinite_scaleParts hb hP
  have hlg := onGrid_scaleParts hb hP (fun x hx => he.onGrid _ (List.mem_map_of_mem hx)) hbg
  have hlen := length_scaleParts e.toList b
  have hlen' : e.toList.length = e.size := length_toList e
  have hmag := magSum_scaleParts_le hb hP
  have hS : Rounding.magSum (e.toList.map toReal) = e.magSum := rfl
  rw [hS] at hmag
  have hm0 : 0 ≤ e.magSum := Rounding.magSum_nonneg _
  have hprod : e.magSum * |toReal b| ≤ 2 ^ U₁ * 2 ^ U₂ :=
    mul_le_mul he.magSum_le hbU hb0 (by positivity)
  have h2pow : (2 : ℝ) ^ U₁ * 2 ^ U₂ * 2 = 2 ^ (U₁ + U₂ + 1) := by
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; norm_num
  have hbound : growFactor F ^ (scaleParts e.toList b).length *
      ((empty : AdaptiveFloat F).magSum + Rounding.magSum ((scaleParts e.toList b).map toReal)) ≤ 2 ^ (U₁ + U₂ + 1) := by
    have hem : (empty : AdaptiveFloat F).magSum = 0 := by simp [magSum, values]
    rw [hem, zero_add, hlen, hlen']
    have hcp : 0 ≤ growFactor F ^ (2 * e.size) := by positivity
    calc growFactor F ^ (2 * e.size) * Rounding.magSum ((scaleParts e.toList b).map toReal)
        ≤ growFactor F ^ (2 * e.size) * (growFactor F * (e.magSum * |toReal b|)) :=
          mul_le_mul_of_nonneg_left hmag hcp
      _ = growFactor F ^ (2 * e.size + 1) * (e.magSum * |toReal b|) := by ring
      _ ≤ 2 * (2 ^ U₁ * 2 ^ U₂) := by
          have : 0 ≤ e.magSum * |toReal b| := by positivity
          calc _ ≤ 2 * (e.magSum * |toReal b|) := mul_le_mul_of_nonneg_right hcpow this
            _ ≤ _ := by linarith
      _ = _ := by rw [← h2pow]; ring
  have hs := growAll_spec (e := (empty : AdaptiveFloat F)) nonoverlapping_empty
    (fun x hx => by simp [values] at hx) hl hlg hV hbound
  rw [← scale_eq_growAll] at hs
  refine ⟨hs.nonoverlapping, hs.onGrid, ?_, ?_, ?_⟩
  · rw [hs.eval_eq, sum_scaleParts hb hP]
    simp [eval, values]
  · have h := hs.magSum_le
    rw [hlen, hlen'] at h
    have hem : (empty : AdaptiveFloat F).magSum = 0 := by simp [magSum, values]
    rw [hem, zero_add] at h
    have hcp : 0 ≤ growFactor F ^ (2 * e.size) := by positivity
    calc (scale e b).magSum
        ≤ growFactor F ^ (2 * e.size) * Rounding.magSum ((scaleParts e.toList b).map toReal) := h
      _ ≤ growFactor F ^ (2 * e.size) * (growFactor F * (e.magSum * |toReal b|)) :=
          mul_le_mul_of_nonneg_left hmag hcp
      _ = _ := by ring
  · have h := hs.size_le
    rw [hlen, hlen'] at h
    have : (empty : AdaptiveFloat F).size = 0 := by simp [size, empty]
    omega

end AdaptiveFloat

end NumLean
