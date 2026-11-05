module

public import NumLean.Data.Scalars.AdaptiveFloat.Sum
@[expose] public section

/-!
# Scaling and multiplying adaptive floats

`scale e b` multiplies every component of `e` by `b` with `twoProd` and grows both parts into an
accumulator: `2 * e.size` calls of `grow`. It is composed from `grow` only, so its proof is
`growAll_spec` plus the facts about `twoProd` below. Shewchuk's Scale-Expansion would need strong
nonoverlap and round-to-even.

* `scaleParts e b`: the list model of the parts, `scale_eq_growAll`.
* `abs_fst_add_abs_snd_twoProd_le`: `|p| + |l| ≤ growFactor F * |a b|` for `(p, l) = twoProd a b`.
* `twoProd_hunder`: a product of numbers on grids with `ProductExact` is zero or above
  `exactProductBound F`, the underflow hypothesis of `twoProd_spec`.
* `scale_spec`: the graded exactness theorem.

`mul e f` sums `scale e y` over the components `y` of `f`. `mulInvariant_mulFold` is the loop over a
list, `mul_bound` the fine form, `mul_spec` the graded exactness theorem. The loop goes through
`sum_bound`, not `sum_spec`, which would lose a constant at every step.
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

/-! ### `mul`: the sum of the scales -/

/-- The product `e * f`: for every component `y` of `f`, `scale e y` is summed into the accumulator.

Each component of `f` costs at most `4 * e.size` calls of `grow` (`2 * e.size` in `scale`, at most
`2 * e.size` in `sum`), so `mul` makes at most `4 * e.size * f.size` calls; `mul_spec` budgets one
more for the split of a product. -/
@[inline] def mul (e f : AdaptiveFloat F) : AdaptiveFloat F :=
  foldComps (fun acc y => sum acc (scale e y)) empty f

/-- The list model of the loop of `mul`: sum `scale e y` into `acc` for every float `y` of `l`. -/
def mulFold (e acc : AdaptiveFloat F) (l : List F) : AdaptiveFloat F :=
  l.foldl (fun acc y => sum acc (scale e y)) acc

theorem mul_eq_mulFold (e f : AdaptiveFloat F) : mul e f = mulFold e empty f.toList :=
  foldComps_eq_foldl ..

/-- The exponent of `growFactor F` in the magnitude bound of the accumulator of `mul`, after `J`
components of `f`, when `e` has `m` components. A step adds `2 * m`, see `mulInvariant_step`. The
constant `2 * m + 1` is what `scale` needs by itself. -/
def mulExponent (m J : ℕ) : ℕ := 2 * m + 1 + 2 * m * J

/-- What the accumulator `acc` of `mul` satisfies after `J` components of `f` whose magnitudes sum
to `S`: it is nonoverlapping, on the grid `2 ^ g`, within the magnitude bound
`growFactor F ^ mulExponent e.size J * (e.magSum * S)`, and has at most `2 * e.size * J` components. -/
structure MulInvariant (e : AdaptiveFloat F) (g : ℤ) (J : ℕ) (S : ℝ) (acc : AdaptiveFloat F) :
    Prop where
  /-- the components of the accumulator are nonoverlapping -/
  nonoverlapping : acc.Nonoverlapping
  /-- the components of the accumulator are on the grid `2 ^ g` -/
  onGrid : ∀ x ∈ acc.values, Rounding.OnGrid g x
  /-- the magnitude sum is bounded by that of the products, up to the growth of the `grow` calls -/
  magSum_le : acc.magSum ≤ growFactor F ^ mulExponent e.size J * (e.magSum * S)
  /-- there are at most two components per pair of components -/
  size_le : acc.size ≤ 2 * e.size * J

/-- One step of the loop of `mul`, the component `y`. The hypothesis `hbound` is the invariant's
bound after the step, which `sum_bound` needs as its overflow margin. `sum_spec` would not do: it
loses the constant the graded exponent of `mul` has no room for. -/
theorem mulInvariant_step {e acc : AdaptiveFloat F} {y : F} {U₁ U₂ g₁ g₂ : ℤ} {J : ℕ} {S : ℝ}
    (he : Within U₁ g₁ e) (hy : ROps.IsFinite y) (hyU : |toReal y| ≤ 2 ^ U₂)
    (hyg : Rounding.OnGrid g₂ (toReal y)) (hexact : ProductExact F (g₁ + g₂))
    (hV : FitsMargin F (U₁ + U₂ + 1)) (hk : GrowBudget F (2 * e.size + 1))
    (hacc : MulInvariant e (g₁ + g₂) J S acc)
    (hbound : growFactor F ^ mulExponent e.size (J + 1) * (e.magSum * (S + |toReal y|)) ≤
      2 ^ (U₁ + U₂ + 1)) :
    MulInvariant e (g₁ + g₂) (J + 1) (S + |toReal y|) (sum acc (scale e y)) ∧
      (sum acc (scale e y)).eval = acc.eval + e.eval * toReal y := by
  have hs := scale_spec he hy hyU hyg hexact hV hk
  have hc : 1 ≤ growFactor F := one_le_growFactor
  have hM : 0 ≤ e.magSum := Rounding.magSum_nonneg _
  have hM' : 0 ≤ acc.magSum := Rounding.magSum_nonneg _
  have hsM : 0 ≤ (scale e y).magSum := Rounding.magSum_nonneg _
  have hprod : 0 ≤ e.magSum * |toReal y| := mul_nonneg hM (abs_nonneg _)
  -- the parts of the accumulator and of the scale share the exponent `mulExponent e.size J`
  have hscale : (scale e y).magSum ≤
      growFactor F ^ mulExponent e.size J * (e.magSum * |toReal y|) :=
    hs.magSum_le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hc (by unfold mulExponent; omega)) hprod)
  have hstep : growFactor F ^ (scale e y).size * (acc.magSum + (scale e y).magSum) ≤
      growFactor F ^ mulExponent e.size (J + 1) * (e.magSum * (S + |toReal y|)) := by
    have hexp : mulExponent e.size (J + 1) = 2 * e.size + mulExponent e.size J := by
      unfold mulExponent; ring
    calc growFactor F ^ (scale e y).size * (acc.magSum + (scale e y).magSum)
        ≤ growFactor F ^ (2 * e.size) * (acc.magSum + (scale e y).magSum) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hs.size_le) (by positivity)
      _ ≤ growFactor F ^ (2 * e.size) *
            (growFactor F ^ mulExponent e.size J * (e.magSum * S) +
              growFactor F ^ mulExponent e.size J * (e.magSum * |toReal y|)) := by
          have := hacc.magSum_le
          gcongr
      _ = _ := by rw [hexp, pow_add]; ring
  have hsum := sum_bound hacc.nonoverlapping hs.nonoverlapping hacc.onGrid hs.onGrid hV
    (hstep.trans hbound)
  refine ⟨⟨hsum.nonoverlapping, hsum.onGrid, hsum.magSum_le.trans hstep, ?_⟩, ?_⟩
  · have h1 := hsum.size_le
    have h2 := hs.size_le
    have h3 := hacc.size_le
    rw [Nat.mul_succ]
    omega
  · rw [hsum.eval_eq, hs.eval_eq]

/-- The loop of `mul` over the list `l`, by induction: the invariant holds after every component,
as long as the bound after the last one, `hbound`, fits the margin. The value is exact. -/
theorem mulInvariant_mulFold {e acc : AdaptiveFloat F} {l : List F} {U₁ U₂ g₁ g₂ : ℤ} {J : ℕ}
    {S : ℝ} (he : Within U₁ g₁ e) (hl : ∀ y ∈ l, ROps.IsFinite y)
    (hlU : ∀ y ∈ l, |toReal y| ≤ 2 ^ U₂) (hlg : ∀ y ∈ l, Rounding.OnGrid g₂ (toReal y))
    (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (2 * e.size + 1)) (hS : 0 ≤ S)
    (hacc : MulInvariant e (g₁ + g₂) J S acc)
    (hbound : growFactor F ^ mulExponent e.size (J + l.length) *
      (e.magSum * (S + Rounding.magSum (l.map toReal))) ≤ 2 ^ (U₁ + U₂ + 1)) :
    MulInvariant e (g₁ + g₂) (J + l.length) (S + Rounding.magSum (l.map toReal))
        (mulFold e acc l) ∧
      (mulFold e acc l).eval = acc.eval + e.eval * (l.map toReal).sum := by
  induction l generalizing acc J S with
  | nil => simpa [mulFold, Rounding.magSum_nil] using hacc
  | cons y l ih =>
    have hc : 1 ≤ growFactor F := one_le_growFactor
    have hM : 0 ≤ e.magSum := Rounding.magSum_nonneg _
    have hy0 := abs_nonneg (toReal y)
    have hl0 := Rounding.magSum_nonneg (l.map toReal)
    have hlen : J + (y :: l).length = J + 1 + l.length := by simp only [List.length_cons]; omega
    have hmag : S + Rounding.magSum ((y :: l).map toReal) =
        S + |toReal y| + Rounding.magSum (l.map toReal) := by
      rw [List.map_cons, Rounding.magSum_cons]; ring
    rw [hlen, hmag] at hbound
    have hfirst : growFactor F ^ mulExponent e.size (J + 1) * (e.magSum * (S + |toReal y|)) ≤
        2 ^ (U₁ + U₂ + 1) := by
      refine le_trans ?_ hbound
      have hexp : mulExponent e.size (J + 1) ≤ mulExponent e.size (J + 1 + l.length) := by
        unfold mulExponent
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      exact mul_le_mul (pow_le_pow_right₀ hc hexp) (mul_le_mul_of_nonneg_left (by linarith) hM)
        (mul_nonneg hM (add_nonneg hS hy0)) (pow_nonneg (by linarith) _)
    obtain ⟨hinv, heval⟩ := mulInvariant_step he (hl y (by simp)) (hlU y (by simp))
      (hlg y (by simp)) hexact hV hk hacc hfirst
    obtain ⟨hinv', heval'⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (fun z hz => hlU z (List.mem_cons_of_mem _ hz))
      (fun z hz => hlg z (List.mem_cons_of_mem _ hz)) (add_nonneg hS hy0) hinv hbound
    have hfold : mulFold e acc (y :: l) = mulFold e (sum acc (scale e y)) l := rfl
    rw [hfold, hlen, hmag]
    refine ⟨hinv', ?_⟩
    rw [heval', heval, List.map_cons, List.sum_cons]
    ring

/-- What `mul e f` guarantees on the grid `2 ^ g`: the result `s` is nonoverlapping, on the grid,
exact, within the magnitude bound `growFactor F ^ (4 * e.size * f.size + 1) * (e.magSum * f.magSum)`,
and has at most `2 * e.size * f.size` components. -/
structure MulSpec (e f : AdaptiveFloat F) (g : ℤ) (s : AdaptiveFloat F) : Prop where
  /-- the components of the result are nonoverlapping -/
  nonoverlapping : s.Nonoverlapping
  /-- the components of the result are on the grid `2 ^ g` -/
  onGrid : ∀ x ∈ s.values, Rounding.OnGrid g x
  /-- the value is exact -/
  eval_eq : s.eval = e.eval * f.eval
  /-- the magnitude sum is that of the products, up to the growth of the `grow` calls -/
  magSum_le : s.magSum ≤ growFactor F ^ (4 * e.size * f.size + 1) * (e.magSum * f.magSum)
  /-- there are at most two components per pair of components -/
  size_le : s.size ≤ 2 * e.size * f.size

/-- **The fine form of `mul`**, with the hypotheses of `mul_spec`: the sharper magnitude bound in
terms of the actual `e.magSum` and `f.magSum`, and the number of components. -/
theorem mul_bound {e f : AdaptiveFloat F} {U₁ U₂ g₁ g₂ : ℤ} (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (4 * e.size * f.size + 1)) : MulSpec e f (g₁ + g₂) (mul e f) := by
  have hc : 1 ≤ growFactor F := one_le_growFactor
  have hM : 0 ≤ e.magSum := Rounding.magSum_nonneg _
  have hN : 0 ≤ f.magSum := Rounding.magSum_nonneg _
  have hlen : f.toList.length = f.size := length_toList f
  have hemptyM : (empty : AdaptiveFloat F).magSum = 0 := by simp [magSum, values]
  have hemptyE : (empty : AdaptiveFloat F).eval = 0 := by simp [eval, values]
  have hemptyS : (empty : AdaptiveFloat F).size = 0 := by simp [size, empty]
  by_cases hf0 : f.size = 0
  · -- `f` is empty: the loop does not run
    have hl : f.toList = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; exact hf0)
    have hvals : f.values = [] := by simp [values, hl]
    have hmul : mul e f = empty := by rw [mul_eq_mulFold, hl]; rfl
    have he0 := within_empty (F := F) (U := U₁) (g := g₁ + g₂)
    rw [hmul]
    refine ⟨he0.nonoverlapping, he0.onGrid, ?_, ?_, by omega⟩
    · rw [hemptyE, show f.eval = 0 by simp [eval, hvals], mul_zero]
    · rw [hemptyM]; positivity
  · have hpos : 1 ≤ f.size := by omega
    have hbudget : 2 * e.size ≤ 4 * e.size * f.size := by nlinarith
    have hprod : e.magSum * f.magSum ≤ 2 ^ U₁ * 2 ^ U₂ :=
      mul_le_mul he.magSum_le hf.magSum_le hN (by positivity)
    have h2pow : (2 : ℝ) ^ (U₁ + U₂ + 1) = 2 * (2 ^ U₁ * 2 ^ U₂) := by
      rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; norm_num; ring
    have hexp : mulExponent e.size (0 + f.toList.length) ≤ 4 * e.size * f.size + 1 := by
      rw [zero_add, hlen]; unfold mulExponent; nlinarith
    have hpow : growFactor F ^ mulExponent e.size (0 + f.toList.length) ≤
        growFactor F ^ (4 * e.size * f.size + 1) := pow_le_pow_right₀ hc hexp
    have hS : (0 : ℝ) + Rounding.magSum (f.toList.map toReal) = f.magSum := zero_add _
    have hstart : MulInvariant e (g₁ + g₂) 0 0 (empty : AdaptiveFloat F) := by
      have he0 := within_empty (F := F) (U := U₁) (g := g₁ + g₂)
      exact ⟨he0.nonoverlapping, he0.onGrid, by simp [hemptyM], by omega⟩
    obtain ⟨hinv, heval⟩ := mulInvariant_mulFold (U₁ := U₁) (U₂ := U₂) (g₁ := g₁) (g₂ := g₂)
      (J := 0) (S := 0) (acc := empty) (l := f.toList) he
      (fun y hy => hf.nonoverlapping.isFinite hy)
      (fun y hy => (Rounding.abs_le_magSum_of_mem (List.mem_map_of_mem hy)).trans hf.magSum_le)
      (fun y hy => hf.onGrid _ (List.mem_map_of_mem hy)) hexact hV (hk.mono (by omega)) le_rfl hstart
      (by
        rw [hS, h2pow]
        have hcp := hk.growFactor_pow_le
        have hnn : 0 ≤ e.magSum * f.magSum := mul_nonneg hM hN
        calc _ ≤ growFactor F ^ (4 * e.size * f.size + 1) * (e.magSum * f.magSum) :=
              mul_le_mul_of_nonneg_right hpow hnn
          _ ≤ 2 * (e.magSum * f.magSum) := mul_le_mul_of_nonneg_right hcp hnn
          _ ≤ _ := by linarith)
    rw [hS, zero_add, hlen] at hinv
    rw [mul_eq_mulFold]
    refine ⟨hinv.nonoverlapping, hinv.onGrid, ?_, ?_, hinv.size_le⟩
    · rw [heval, hemptyE, zero_add]; rfl
    · refine hinv.magSum_le.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM hN))
      rw [zero_add, hlen] at hpow
      exact hpow

/-- **`mul` is exact and graded.** If `e` is `Within U₁ g₁` and `f` is `Within U₂ g₂`, nonzero
products are above the exact range (`ProductExact F (g₁ + g₂)`), the magnitude fits (`FitsMargin`)
and the `grow` calls are within budget (`GrowBudget`), then `mul e f` is
`Within (U₁ + U₂ + 1) (g₁ + g₂)` and has value `e.eval * f.eval`.

`mul` makes at most `4 * e.size * f.size` calls of `grow`. The `+ 1` of the budget pays for the split
of a product by `twoProd`, whose parts may exceed the product by a factor `growFactor F`. The `+ 1` of
the exponent pays for the growth of the magnitude sum along the calls (`GrowBudget.growFactor_pow_le`).
The sharper form is `mul_bound`. -/
theorem mul_spec {e f : AdaptiveFloat F} {U₁ U₂ g₁ g₂ : ℤ} (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (4 * e.size * f.size + 1)) :
    Within (U₁ + U₂ + 1) (g₁ + g₂) (mul e f) ∧ (mul e f).eval = e.eval * f.eval := by
  have hs := mul_bound he hf hexact hV hk
  refine ⟨⟨hs.nonoverlapping, hs.onGrid, hs.magSum_le.trans ?_⟩, hs.eval_eq⟩
  have hM : 0 ≤ e.magSum := Rounding.magSum_nonneg _
  have hN : 0 ≤ f.magSum := Rounding.magSum_nonneg _
  have hnn : 0 ≤ e.magSum * f.magSum := mul_nonneg hM hN
  have hprod : e.magSum * f.magSum ≤ 2 ^ U₁ * 2 ^ U₂ :=
    mul_le_mul he.magSum_le hf.magSum_le hN (by positivity)
  have h2pow : (2 : ℝ) ^ (U₁ + U₂ + 1) = 2 * (2 ^ U₁ * 2 ^ U₂) := by
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; norm_num; ring
  rw [h2pow]
  calc _ ≤ 2 * (e.magSum * f.magSum) := mul_le_mul_of_nonneg_right hk.growFactor_pow_le hnn
    _ ≤ _ := by linarith

end AdaptiveFloat

end NumLean
