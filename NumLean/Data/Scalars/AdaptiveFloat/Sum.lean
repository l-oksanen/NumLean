module

public import NumLean.Data.Scalars.AdaptiveFloat.Within
@[expose] public section

/-!
# The fold of `grow`, and `sum`, `neg`, `sub`

`growAll e l` grows `e` by the floats of `l`, one `grow` each. It is the list model of the
operations built from `grow` (`sum`, `scale`, `mul`); it is for proofs only.

`growAll_spec` is the one induction behind the graded exactness theorems: if the floats of `l`
and the components of `e` are on the grid `2 ^ g`, and the worst-case magnitude after the
`l.length` calls, `growFactor F ^ l.length * (e.magSum + magSum l)`, fits `2 ^ V` with
`FitsMargin F V`, then the result is nonoverlapping, on the same grid, exact, within that bound,
and has at most `e.size + l.length` components.

* `sum e f` grows every component of `f` into `e`; the fast path `sum empty f = f`
  (`sum_empty_left`) avoids copying the first term of an unrolled sum.
* `neg e` negates every component, in place when the buffer is not shared (`size_neg`,
  `toList_neg`); `sub e f` is `sum e (neg f)`.
* `sum_bound`: `sum e f` satisfies `SumSpec` (nonoverlapping, on the grid, exact) under a bound
  `growFactor F ^ f.size * (e.magSum + f.magSum) ≤ 2 ^ V`, the form `mul` uses.
* `sum_spec`, `neg_spec`, `sub_spec`: under `Within` hypotheses and the side conditions of `Within`,
  the result is `Within` the graded bound and its value is the sum, negation, difference of the values.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- The list model of folding `grow` over a list: `grow` each float of `l` into `e`, in order. -/
def growAll (e : AdaptiveFloat F) (l : List F) : AdaptiveFloat F := l.foldl grow e

omit [IEEEBinary F] in
@[simp] theorem growAll_nil (e : AdaptiveFloat F) : growAll e [] = e := rfl

omit [IEEEBinary F] in
@[simp] theorem growAll_cons (e : AdaptiveFloat F) (b : F) (l : List F) :
    growAll e (b :: l) = growAll (grow e b) l := rfl

/-- What `growAll e l` guarantees: the result `s` is nonoverlapping, on the grid `2 ^ g`, exact,
within the magnitude bound `growFactor F ^ l.length * (e.magSum + magSum l)`, and has at most
`l.length` more components than `e`. -/
structure GrowAllSpec (e : AdaptiveFloat F) (l : List F) (g : ℤ) (s : AdaptiveFloat F) :
    Prop where
  /-- the components of the result are nonoverlapping -/
  nonoverlapping : s.Nonoverlapping
  /-- the components of the result are on the grid `2 ^ g` -/
  onGrid : ∀ x ∈ s.values, Rounding.OnGrid g x
  /-- the value is exact -/
  eval_eq : s.eval = e.eval + (l.map toReal).sum
  /-- the magnitude sum grows by at most `growFactor F` per float of `l` -/
  magSum_le : s.magSum ≤ growFactor F ^ l.length * (e.magSum + Rounding.magSum (l.map toReal))
  /-- at most one component per float of `l` is added -/
  size_le : s.size ≤ e.size + l.length

/-- **Folding `grow` over a list is exact and bounded.** `e` is nonoverlapping, and `e` and the
floats of `l` are finite and on the grid `2 ^ g`. If `growFactor F ^ l.length *
(e.magSum + magSum l)` is at most `2 ^ V` with `FitsMargin F V`, then no `grow` overflows and
`growAll e l` satisfies `GrowAllSpec`. -/
theorem growAll_spec {e : AdaptiveFloat F} {l : List F} {g V : ℤ} (he : e.Nonoverlapping)
    (heg : ∀ x ∈ e.values, Rounding.OnGrid g x) (hl : ∀ y ∈ l, ROps.IsFinite y)
    (hlg : ∀ y ∈ l, Rounding.OnGrid g (toReal y)) (hV : FitsMargin F V)
    (hbound : growFactor F ^ l.length * (e.magSum + Rounding.magSum (l.map toReal)) ≤ 2 ^ V) :
    GrowAllSpec e l g (growAll e l) := by
  induction l generalizing e with
  | nil =>
    exact ⟨he, heg, by simp, by simp, by simp⟩
  | cons b l ih =>
    have hb : ROps.IsFinite b := hl b (by simp)
    have hc : 1 ≤ growFactor F := one_le_growFactor
    have hc0 : 0 ≤ growFactor F := by linarith
    have hsum0 := Rounding.magSum_nonneg (l.map toReal)
    have hms := Rounding.magSum_nonneg e.values
    have hms' : 0 ≤ e.magSum := hms
    simp only [List.map_cons, Rounding.magSum_cons, List.length_cons] at hbound
    -- the margin of the first `grow`
    have hpow : 1 ≤ growFactor F ^ (l.length + 1) := one_le_pow₀ hc
    have habs := abs_nonneg (toReal b)
    have h1 : e.magSum + |toReal b| ≤ 2 ^ V := by
      have : e.magSum + |toReal b| ≤ e.magSum + (|toReal b| + Rounding.magSum (l.map toReal)) := by
        linarith
      nlinarith
    have hm : GrowMargin e b := by
      rw [growMargin_iff]
      have h2 := hV.two_zpow_le_maxFinite
      have h3 : (2 : ℝ) ^ (V + 2) = 4 * 2 ^ V := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      linarith
    obtain ⟨hno, heval⟩ := grow_spec he hb hm
    have hgrid := onGrid_grow he hb hm heg (hlg b (by simp))
    have hmag := magSum_grow_le he hb hm
    have hmag0 : 0 ≤ (grow e b).magSum := Rounding.magSum_nonneg _
    have hih := ih hno hgrid (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (fun y hy => hlg y (List.mem_cons_of_mem _ hy)) (by
        calc growFactor F ^ l.length * ((grow e b).magSum + Rounding.magSum (l.map toReal))
            ≤ growFactor F ^ l.length *
              (growFactor F * (e.magSum + |toReal b|) + Rounding.magSum (l.map toReal)) := by
              gcongr
          _ ≤ growFactor F ^ l.length *
              (growFactor F * (e.magSum + (|toReal b| + Rounding.magSum (l.map toReal)))) := by
              gcongr
              nlinarith
          _ = growFactor F ^ (l.length + 1) *
              (e.magSum + (|toReal b| + Rounding.magSum (l.map toReal))) := by ring
          _ ≤ _ := hbound)
    rw [growAll_cons]
    refine ⟨hih.nonoverlapping, hih.onGrid, ?_, ?_, ?_⟩
    · rw [hih.eval_eq, heval, List.map_cons, List.sum_cons]; ring
    · rw [List.map_cons, Rounding.magSum_cons, List.length_cons]
      calc (growAll (grow e b) l).magSum
          ≤ growFactor F ^ l.length * ((grow e b).magSum + Rounding.magSum (l.map toReal)) :=
            hih.magSum_le
        _ ≤ growFactor F ^ l.length *
              (growFactor F * (e.magSum + |toReal b|) + Rounding.magSum (l.map toReal)) := by
              gcongr
        _ ≤ growFactor F ^ l.length *
              (growFactor F * (e.magSum + (|toReal b| + Rounding.magSum (l.map toReal)))) := by
              gcongr
              nlinarith
        _ = _ := by ring
    · have := hih.size_le
      have h4 := size_grow_le e b
      simp only [List.length_cons]
      omega


/-! ### `sum`, `neg`, `sub` -/

/-- The sum of two values: `grow` each component of `f` into `e`.

The fast path `sum empty f = f` exists because the `unrolledAltSum` loop at `n ≥ 17` starts with
`0 + f 0`: without it the first term would be copied component by component. -/
@[inline] def sum (e f : AdaptiveFloat F) : AdaptiveFloat F :=
  if e.size = 0 then f else foldComps grow e f

/-- The negation: every component negated, in place when the buffer is not shared. -/
@[inline] def neg (e : AdaptiveFloat F) : AdaptiveFloat F :=
  ⟨Buffer.mapInPlace (fun x => -x) e.comps⟩

/-- The difference: `e` plus the negation of `f`. -/
@[inline] def sub (e f : AdaptiveFloat F) : AdaptiveFloat F := sum e (neg f)

omit [IEEEBinary F] in
theorem size_neg (e : AdaptiveFloat F) : (neg e).size = e.size := by
  simp [neg, size]

omit [IEEEBinary F] in
theorem toList_neg (e : AdaptiveFloat F) : (neg e).toList = e.toList.map (fun x => -x) := by
  apply List.ext_getElem
  · simp [toList, neg]
  · intro i h1 h2
    have h3 : i < (neg e).comps.size := by simpa [toList] using h1
    have h4 : i < e.comps.size := by simpa [toList] using h2
    have := Buffer.get_mapInPlace (fun x : F => -x) e.comps i (by simpa [neg] using h3)
    simp only [toList, neg, List.getElem_map, Array.getElem_toList] at this ⊢
    rw [← Buffer.get_eq_getElem_toArray, ← Buffer.get_eq_getElem_toArray]
    exact this

omit [IEEEBinary F] in
theorem sum_empty_left (f : AdaptiveFloat F) : sum empty f = f := by
  simp [sum, size, empty]

omit [IEEEBinary F] in
theorem sum_eq_growAll {e : AdaptiveFloat F} (f : AdaptiveFloat F) (h : e.size ≠ 0) :
    sum e f = growAll e f.toList := by
  simp only [sum, h, ite_false, foldComps_eq_foldl]
  rfl

/-! ### The graded theorems -/

/-- What `sum e f` guarantees on the grid `2 ^ g`: the result `s` is nonoverlapping, on the grid,
exact, within the magnitude bound `growFactor F ^ f.size * (e.magSum + f.magSum)`, and has at most
`f.size` more components than `e`. -/
structure SumSpec (e f : AdaptiveFloat F) (g : ℤ) (s : AdaptiveFloat F) : Prop where
  /-- the components of the result are nonoverlapping -/
  nonoverlapping : s.Nonoverlapping
  /-- the components of the result are on the grid `2 ^ g` -/
  onGrid : ∀ x ∈ s.values, Rounding.OnGrid g x
  /-- the value is exact -/
  eval_eq : s.eval = e.eval + f.eval
  /-- the magnitude sum grows by at most `growFactor F` per component of `f` -/
  magSum_le : s.magSum ≤ growFactor F ^ f.size * (e.magSum + f.magSum)
  /-- at most one component per component of `f` is added -/
  size_le : s.size ≤ e.size + f.size

/-- **The fine form of `sum`.** `e` and `f` are nonoverlapping and on the grid `2 ^ g`. If
`growFactor F ^ f.size * (e.magSum + f.magSum)` is at most `2 ^ V` with `FitsMargin F V`, then
`sum e f` satisfies `SumSpec`. This is the form `mul` uses. -/
theorem sum_bound {e f : AdaptiveFloat F} {g V : ℤ} (he : e.Nonoverlapping)
    (hf : f.Nonoverlapping) (heg : ∀ x ∈ e.values, Rounding.OnGrid g x)
    (hfg : ∀ x ∈ f.values, Rounding.OnGrid g x) (hV : FitsMargin F V)
    (hbound : growFactor F ^ f.size * (e.magSum + f.magSum) ≤ 2 ^ V) :
    SumSpec e f g (sum e f) := by
  have hlen : f.toList.length = f.size := length_toList f
  by_cases h : e.size = 0
  · have hel : e.toList = [] := List.eq_nil_of_length_eq_zero (by rw [length_toList]; exact h)
    have hev : e.values = [] := by simp [values, hel]
    have he0 : e.magSum = 0 := by simp [magSum, hev]
    have he1 : e.eval = 0 := by simp [eval, hev]
    have hc : 1 ≤ growFactor F ^ f.size := one_le_pow₀ one_le_growFactor
    have hm : 0 ≤ f.magSum := Rounding.magSum_nonneg _
    have hsum : sum e f = f := by simp [sum, h]
    rw [hsum]
    refine ⟨hf, hfg, by rw [he1, zero_add], ?_, by omega⟩
    rw [he0, zero_add]
    nlinarith
  · rw [sum_eq_growAll f h]
    have hl : ∀ y ∈ f.toList, ROps.IsFinite y := fun y hy => hf.isFinite hy
    have hlg : ∀ y ∈ f.toList, Rounding.OnGrid g (toReal y) := fun y hy =>
      hfg _ (List.mem_map_of_mem hy)
    have hS : Rounding.magSum (f.toList.map toReal) = f.magSum := rfl
    have hbound' : growFactor F ^ f.toList.length *
        (e.magSum + Rounding.magSum (f.toList.map toReal)) ≤ 2 ^ V := by
      rw [hlen, hS]; exact hbound
    have hs := growAll_spec he heg hl hlg hV hbound'
    have hmag := hs.magSum_le
    rw [hlen, hS] at hmag
    exact ⟨hs.nonoverlapping, hs.onGrid, hs.eval_eq, hmag, by have := hs.size_le; omega⟩

/-- **`sum` is exact and graded.** If `e` is `Within U₁ g₁` and `f` is `Within U₂ g₂`, `f` has at
most `2 ^ (p - 4)` components (`GrowBudget`) and the magnitude fits (`FitsMargin`), then `sum e f`
is `Within (max U₁ U₂ + 2) (min g₁ g₂)` and has value `e.eval + f.eval`. -/
theorem sum_spec {e f : AdaptiveFloat F} {U₁ U₂ g₁ g₂ : ℤ} (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hV : FitsMargin F (max U₁ U₂ + 2)) (hk : GrowBudget F f.size) :
    Within (max U₁ U₂ + 2) (min g₁ g₂) (sum e f) ∧ (sum e f).eval = e.eval + f.eval := by
  have hc := hk.growFactor_pow_le
  have hm := Rounding.magSum_nonneg e.values
  have hm' : 0 ≤ f.magSum := Rounding.magSum_nonneg _
  have hbound : growFactor F ^ f.size * (e.magSum + f.magSum) ≤ 2 ^ (max U₁ U₂ + 2) :=
    calc growFactor F ^ f.size * (e.magSum + f.magSum)
        ≤ 2 * ((2 : ℝ) ^ U₁ + 2 ^ U₂) := by
          have : e.magSum ≤ 2 ^ U₁ := he.magSum_le
          have : f.magSum ≤ 2 ^ U₂ := hf.magSum_le
          have : (0 : ℝ) ≤ e.magSum + f.magSum := by
            have : 0 ≤ e.magSum := hm
            linarith
          calc _ ≤ 2 * (e.magSum + f.magSum) := mul_le_mul_of_nonneg_right hc this
            _ ≤ _ := by linarith
      _ ≤ 2 ^ (max U₁ U₂ + 2) := two_mul_zpow_add_zpow_le
  have hs := sum_bound he.nonoverlapping hf.nonoverlapping
    (fun x hx => (he.onGrid x hx).mono (min_le_left _ _))
    (fun x hx => (hf.onGrid x hx).mono (min_le_right _ _)) hV hbound
  exact ⟨⟨hs.nonoverlapping, hs.onGrid, hs.magSum_le.trans hbound⟩, hs.eval_eq⟩

theorem values_neg {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
    (neg e).values = e.values.map (fun x => -x) := by
  unfold values
  rw [toList_neg, List.map_map]
  conv_rhs => rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact toReal_neg (he.isFinite hx)

/-- **`neg` is exact and keeps the grading.** -/
theorem neg_spec {e : AdaptiveFloat F} {U g : ℤ} (he : Within U g e) :
    Within U g (neg e) ∧ (neg e).eval = -e.eval := by
  have hv := values_neg he.nonoverlapping
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold Nonoverlapping
    rw [hv]; exact he.nonoverlapping.map_neg
  · intro x hx
    rw [hv] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (he.onGrid y hy).neg
  · unfold magSum
    rw [hv, Rounding.magSum_map_neg]; exact he.magSum_le
  · unfold eval
    rw [hv]
    simp [List.sum_neg]

/-- **`sub` is exact and graded**, with the same hypotheses and exponents as `sum_spec`. -/
theorem sub_spec {e f : AdaptiveFloat F} {U₁ U₂ g₁ g₂ : ℤ} (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hV : FitsMargin F (max U₁ U₂ + 2)) (hk : GrowBudget F f.size) :
    Within (max U₁ U₂ + 2) (min g₁ g₂) (sub e f) ∧ (sub e f).eval = e.eval - f.eval := by
  obtain ⟨hn, hne⟩ := neg_spec hf
  have hk' : GrowBudget F (neg f).size := by rw [size_neg]; exact hk
  obtain ⟨hs, hse⟩ := sum_spec he hn hV hk'
  exact ⟨hs, by rw [sub, hse, hne]; ring⟩

end AdaptiveFloat

end NumLean
