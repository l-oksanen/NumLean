module

public import NumLean.Data.Scalars.AdaptiveFloat.Within
@[expose] public section

/-!
# The fold of `grow` over a list

`growAll e l` grows `e` by the floats of `l`, one `grow` each. It is the list model of the
operations built from `grow` (`sum`, `scale`, `mul`); it is for proofs only.

`growAll_spec` is the one induction behind the graded exactness theorems: if the floats of `l`
and the components of `e` are on the grid `2 ^ g`, and the worst-case magnitude after the
`l.length` calls, `growFactor F ^ l.length * (e.magSum + magSum l)`, fits `2 ^ V` with
`FitsMargin F V`, then the result is nonoverlapping, on the same grid, exact, within that bound,
and has at most `e.size + l.length` components.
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

end AdaptiveFloat

end NumLean
