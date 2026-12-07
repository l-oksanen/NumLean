/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloatLemmas
/-!
# The sign of an adaptive-precision float

For a nonoverlapping `e` the partial sum below a component is smaller than it (the list form is
`Rounding.Nonoverlapping.abs_sum_lt_abs`), so the sign of `eval e` is the sign of the last
component, and `eval e = 0` iff `e` has no components (Shewchuk 1997, §2.4).

`AdaptiveFloat.sign e` (one read of the last component, returning Mathlib's `SignType`) is defined in
`NumLean/Scalar/AdaptiveFloat.lean`, the float sign `signOf` in
`NumLean/Scalar/Internal/AdaptiveFloat/Loops.lean`. This file proves
`Internal.AdaptiveFloat.sign_eq_sign_eval`, the proof of `sign_eq_sign_eval`
(`e.sign = SignType.sign e.eval`) of `NumLean/Scalar/AdaptiveFloat/Spec.lean`, where
`eval_eq_zero_iff` (`e.eval = 0 ↔ e.size = 0`) is too.
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F]

section Real

variable [IEEEBinary F]

theorem Lemmas.eval_eq_zero_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) : e.eval = 0 := by
  simp [eval, values, toList_eq_nil_of_size_eq_zero h]

open NumLean.AdaptiveFloat.Lemmas

theorem Lemmas.magSum_eq_zero_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) :
    e.magSum = 0 := by
  simp [magSum, values, toList_eq_nil_of_size_eq_zero h]

/-- The proof of `AdaptiveFloat.Lemmas.sign_eq_sign_eval` (`NumLean/Scalar/AdaptiveFloat/Spec.lean`). -/
theorem _root_.NumLean.Internal.AdaptiveFloat.sign_eq_sign_eval
    {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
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

end Real

end AdaptiveFloat

end NumLean
