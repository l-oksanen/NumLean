/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloat
/-!
# Basic lemmas of `AdaptiveFloat`

Tier 2 for `NumLean/Scalar/AdaptiveFloat.lean`: the values of `empty` and `ofFloat`, the rational
value `evalRat` (`cast_evalRat`), the components of a nonoverlapping value are finite
(`Nonoverlapping.isFinite`), the list view of the packed components (`length_toList`,
`get_eq_getElem_toList`) and the closed form of `GrowMargin` (`growMargin_iff`).
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n]

@[simp] theorem Lemmas.toList_empty : (empty : AdaptiveFloat F).toList = [] := by
  simp [empty, toList]

open NumLean.AdaptiveFloat.Lemmas

@[simp] theorem Lemmas.size_empty : (empty : AdaptiveFloat F).size = 0 := by
  simp [size, empty]

theorem Lemmas.length_toList (e : AdaptiveFloat F) : e.toList.length = e.comps.size := by
  simp [toList]

theorem Lemmas.toList_eq_nil_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) : e.toList = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_toList]; exact h)

theorem Lemmas.get_eq_getElem_toList (e : AdaptiveFloat F) (i : ℕ) (h : i < e.comps.size) :
    e.comps.get i h = e.toList[i]'(by rw [length_toList]; exact h) := by
  rw [Buffer.Lemmas.get_eq_getElem_toArray]
  simp [toList]

section Real

variable [ROps F] [IEEEBinary F]

theorem Lemmas.cast_evalRat (e : AdaptiveFloat F) : ((e.evalRat : ℚ) : ℝ) = e.eval := by
  unfold evalRat eval values
  induction e.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, IEEEBinary.cast_toRat]

theorem Nonoverlapping.isFinite {e : AdaptiveFloat F} (he : e.Nonoverlapping) {x : F}
    (hx : x ∈ e.toList) : ROps.IsFinite x :=
  isFinite_of_toReal_ne_zero (he.ne_zero _ (List.mem_map_of_mem hx))

@[simp] theorem Lemmas.values_empty : (empty : AdaptiveFloat F).values = [] := by
  simp [values]

@[simp] theorem Lemmas.eval_empty : (empty : AdaptiveFloat F).eval = 0 := by
  simp [eval]

@[simp] theorem Lemmas.magSum_empty : (empty : AdaptiveFloat F).magSum = 0 := by
  simp [magSum]

theorem Lemmas.nonoverlapping_empty : (empty : AdaptiveFloat F).Nonoverlapping := by
  simpa [Nonoverlapping, values] using Rounding.Nonoverlapping.nil

omit [IEEEBinary F] in
theorem Lemmas.toList_ofFloat (a : F) :
    (ofFloat a).toList = if isNonzero a then [a] else [] := by
  unfold ofFloat
  split_ifs <;> simp [toList, empty, Buffer.Lemmas.toArray_push]

theorem Lemmas.eval_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).eval = toReal a := by
  unfold eval values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simp [h]
  · simp [h, toReal_eq_zero_of_not_isNonzero ha h]

theorem Lemmas.nonoverlapping_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).Nonoverlapping := by
  unfold Nonoverlapping values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simpa [h] using Rounding.Nonoverlapping.singleton ((isNonzero_iff ha).1 h)
  · simpa [h] using Rounding.Nonoverlapping.nil

/-- `GrowMargin` is what makes every `twoSum` of the loop satisfy the margins of `twoSum_spec`
(`2 |q| ≤ maxFinite F` and `2 |x| ≤ maxFinite F`, see `growStep`). -/
theorem Lemmas.growMargin_iff {e : AdaptiveFloat F} {b : F} :
    GrowMargin e b ↔ 2 * (|toReal b| + 2 * e.magSum) ≤ maxFinite F := Iff.rfl

end Real

section FoldComps

variable {β : Type}

/-- `foldComps` is the left fold over `toList`, for all arguments. -/
theorem Lemmas.foldComps_eq_foldl (g : β → F → β) (init : β) (e : AdaptiveFloat F) :
    foldComps g init e = e.toList.foldl g init := by
  unfold foldComps foldCompsCore
  split_ifs with hm
  · rw [foldComps_loop_eq]
    simp [toList]
  · rfl

end FoldComps

section Ops

variable [ROps F] [IEEEBinary F]

omit [IEEEBinary F] in
/-- The components of `grow e b` are `growList b` of those of `e`, for all `e` and `b`. -/
theorem Lemmas.toList_grow (e : AdaptiveFloat F) (b : F) : (grow e b).toList = growList b e.toList := by
  unfold grow growCore
  split_ifs with hm
  · simp only [toList]
    rw [toList_grow_loop]
    simp
  · simp [toList]


end Ops

end AdaptiveFloat

end NumLean
