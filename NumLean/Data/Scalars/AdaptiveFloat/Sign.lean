module

public import NumLean.Data.Scalars.AdaptiveFloat.Basic
@[expose] public section

/-!
# The sign of an adaptive-precision float

For a nonoverlapping `e` the partial sum below a component is smaller than it (the list form is
`Rounding.Nonoverlapping.abs_sum_lt_abs`), so the sign of `eval e` is the sign of the last
component, and `eval e = 0` iff `e` has no components (Shewchuk 1997, §2.4).

* `signOf x`: the sign of a float, by the two comparisons of `F`.
* `AdaptiveFloat.sign e`: one read of the last component, returning Mathlib's `SignType`; nothing
  is converted to an `Array`.
* `sign_eq_sign_eval`: `e.sign = SignType.sign e.eval`.
* `eval_eq_zero_iff`: `e.eval = 0 ↔ e.size = 0`.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F]

/-- The sign of a float: `1`, `-1` or `0` (also at `-0`). -/
@[inline] def signOf (x : F) : SignType := if 0 < x then 1 else if x < 0 then -1 else 0

/-- The sign of the last component, `0` if there is none: the sign of the value when the
components are nonoverlapping (`sign_eq_sign_eval`). -/
@[inline] def sign (e : AdaptiveFloat F) : SignType :=
  if h : 0 < e.comps.size then signOf (e.comps.get (e.comps.size - 1) (by omega)) else 0

omit [ROps F] in
theorem length_toList (e : AdaptiveFloat F) : e.toList.length = e.comps.size := by
  simp [toList]

omit [ROps F] in
theorem toList_eq_nil_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) : e.toList = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_toList]; exact h)

omit [ROps F] in
theorem get_eq_getElem_toList (e : AdaptiveFloat F) (i : ℕ) (h : i < e.comps.size) :
    e.comps.get i h = e.toList[i]'(by rw [length_toList]; exact h) := by
  rw [Buffer.get_eq_getElem_toArray]
  simp [toList]

section Real

variable [IEEEBinary F]

theorem signOf_eq {x : F} (hx : ROps.IsFinite x) : signOf x = SignType.sign (toReal x) := by
  have h1 := lt_iff_toReal_lt isFinite_zero hx
  have h2 := lt_iff_toReal_lt hx isFinite_zero
  rw [toReal_zero] at h1 h2
  unfold signOf
  by_cases a : 0 < x
  · simp only [a, ↓reduceIte]; exact (sign_pos (h1.1 a)).symm
  · simp only [a, ↓reduceIte]
    by_cases c : x < 0
    · simp only [c, ↓reduceIte]; exact (sign_neg (h2.1 c)).symm
    · simp only [c, ↓reduceIte]
      exact (sign_eq_zero_iff.2 (by linarith [not_lt.1 (mt h1.2 a), not_lt.1 (mt h2.2 c)])).symm

theorem eval_eq_zero_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) : e.eval = 0 := by
  simp [eval, values, toList_eq_nil_of_size_eq_zero h]

theorem magSum_eq_zero_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) :
    e.magSum = 0 := by
  simp [magSum, values, toList_eq_nil_of_size_eq_zero h]

/-- The sign of the value is the sign of the last component. -/
theorem sign_eq_sign_eval {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
    e.sign = SignType.sign e.eval := by
  unfold sign
  by_cases h : 0 < e.comps.size
  · simp only [h, dite_true]
    have hlen := length_toList e
    obtain ⟨L, y, hl⟩ : ∃ L y, e.toList = L ++ [y] := by
      rcases List.eq_nil_or_concat e.toList with h0 | ⟨L, y, h0⟩
      · rw [h0] at hlen; simp at hlen; omega
      · exact ⟨L, y, by simpa using h0⟩
    rw [hl] at hlen
    have hidx : e.comps.size - 1 = L.length := by simp at hlen; omega
    have hy : e.comps.get (e.comps.size - 1) (by omega) = y := by
      rw [get_eq_getElem_toList, List.getElem_of_eq hl]
      simp [hidx]
    rw [hy, signOf_eq (he.isFinite (by rw [hl]; simp))]
    have hv : e.values = L.map toReal ++ [toReal y] := by simp [values, hl]
    have hn : Rounding.Nonoverlapping (L.map toReal ++ [toReal y]) := hv ▸ he
    rw [eval, hv]
    exact hn.sign_sum_append.symm
  · simp only [h, dite_false]
    rw [eval_eq_zero_of_size_eq_zero (e := e) (by unfold size; omega)]; simp

/-- The value is `0` iff there are no components. -/
theorem eval_eq_zero_iff {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
    e.eval = 0 ↔ e.size = 0 := by
  have h := Rounding.Nonoverlapping.sum_eq_zero_iff (l := e.values) he
  unfold eval
  rw [h]
  simp only [values, List.map_eq_nil_iff]
  rw [size, ← length_toList]
  exact List.length_eq_zero_iff.symm

end Real

end AdaptiveFloat

end NumLean
