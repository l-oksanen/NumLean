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

@[simp] theorem toList_empty : (empty : AdaptiveFloat F).toList = [] := by
  simp [empty, toList]

@[simp] theorem size_empty : (empty : AdaptiveFloat F).size = 0 := by
  simp [size, empty]

theorem length_toList (e : AdaptiveFloat F) : e.toList.length = e.comps.size := by
  simp [toList]

theorem toList_eq_nil_of_size_eq_zero {e : AdaptiveFloat F} (h : e.size = 0) : e.toList = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_toList]; exact h)

theorem get_eq_getElem_toList (e : AdaptiveFloat F) (i : ℕ) (h : i < e.comps.size) :
    e.comps.get i h = e.toList[i]'(by rw [length_toList]; exact h) := by
  rw [Buffer.get_eq_getElem_toArray]
  simp [toList]

section Real

variable [ROps F] [IEEEBinary F]

theorem cast_evalRat (e : AdaptiveFloat F) : ((e.evalRat : ℚ) : ℝ) = e.eval := by
  unfold evalRat eval values
  induction e.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, IEEEBinary.cast_toRat]

theorem Nonoverlapping.isFinite {e : AdaptiveFloat F} (he : e.Nonoverlapping) {x : F}
    (hx : x ∈ e.toList) : ROps.IsFinite x :=
  isFinite_of_toReal_ne_zero (he.ne_zero _ (List.mem_map_of_mem hx))

@[simp] theorem values_empty : (empty : AdaptiveFloat F).values = [] := by
  simp [values]

@[simp] theorem eval_empty : (empty : AdaptiveFloat F).eval = 0 := by
  simp [eval]

@[simp] theorem magSum_empty : (empty : AdaptiveFloat F).magSum = 0 := by
  simp [magSum]

theorem nonoverlapping_empty : (empty : AdaptiveFloat F).Nonoverlapping := by
  simpa [Nonoverlapping, values] using Rounding.Nonoverlapping.nil

omit [IEEEBinary F] in
theorem toList_ofFloat (a : F) :
    (ofFloat a).toList = if isNonzero a then [a] else [] := by
  unfold ofFloat
  split_ifs <;> simp [toList, empty, Buffer.toArray_push]

theorem eval_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).eval = toReal a := by
  unfold eval values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simp [h]
  · simp [h, toReal_eq_zero_of_not_isNonzero ha h]

theorem nonoverlapping_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).Nonoverlapping := by
  unfold Nonoverlapping values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simpa [h] using Rounding.Nonoverlapping.singleton ((isNonzero_iff ha).1 h)
  · simpa [h] using Rounding.Nonoverlapping.nil

/-- `GrowMargin` is what makes every `twoSum` of the loop satisfy the margins of `twoSum_spec`
(`2 |q| ≤ maxFinite F` and `2 |x| ≤ maxFinite F`, see `growStep`). -/
theorem growMargin_iff {e : AdaptiveFloat F} {b : F} :
    GrowMargin e b ↔ 2 * (|toReal b| + 2 * e.magSum) ≤ maxFinite F := Iff.rfl

end Real

end AdaptiveFloat

end NumLean
