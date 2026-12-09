/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.Ops
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Buffer
public import NumLean.Rounding.ErrorFreeLemmas
public import NumLean.Rounding.Internal.IEEE.OfBits

/-!
# Float-level helpers and component loops of `AdaptiveFloat`

The zero test `isNonzero`, the sign `signOf`, the list model `growList` of Grow-Expansion with its
run-time loop `grow.loop`, the run-time fold `foldComps.loop` and the carry bound `growBound`.
None of them mentions the type `AdaptiveFloat`, so they sit below it and serve
`NumLean/Scalar/AdaptiveFloat.lean`.
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- The run-time zero test; `-0` counts as zero. `IEEEBinary` has laws for `<` and none for `==`. -/
@[inline] def isNonzero (x : F) : Bool := decide (x < 0) || decide (0 < x)

theorem Lemmas.isNonzero_iff {x : F} (hx : ROps.IsFinite x) : isNonzero x = true ↔ toReal x ≠ 0 := by
  simp only [isNonzero, Bool.or_eq_true, decide_eq_true_eq]
  rw [lt_iff_toReal_lt hx isFinite_zero, lt_iff_toReal_lt isFinite_zero hx, toReal_zero]
  exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => h.lt_or_gt⟩

open NumLean.AdaptiveFloat.Lemmas

theorem Lemmas.toReal_eq_zero_of_not_isNonzero {x : F} (hx : ROps.IsFinite x)
    (h : ¬ isNonzero x = true) : toReal x = 0 :=
  by_contra fun h0 => h ((isNonzero_iff hx).2 h0)

omit [IEEEBinary F] in
/-- The sign of a float: `1`, `-1` or `0` (also at `-0`). -/
@[inline] def signOf (x : F) : SignType := if 0 < x then 1 else if x < 0 then -1 else 0

theorem Lemmas.signOf_eq {x : F} (hx : ROps.IsFinite x) : signOf x = SignType.sign (toReal x) := by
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

/-- The list model of `grow`: Grow-Expansion of `q` into the list, dropping zero errors. -/
def growList (q : F) (xs : List F) : List F :=
  match xs with
  | [] => if isNonzero q then [q] else []
  | x :: xs =>
    let st := IEEEBinary.twoSum q x
    if isNonzero st.2 then st.2 :: growList st.1 xs else growList st.1 xs

/-- The loop of `grow` over the components `i, i + 1, …, mu - 1` of `e`, carrying the running sum
`q` and the output `out`. -/
@[specialize] def grow.loop (e : Buffer F) (mu : USize) (hmu : mu.toNat = e.size) (i : USize)
    (q : F) (out : Buffer F) : Buffer F :=
  if hi : i < mu then
    have hi' : i.toNat < e.size := hmu ▸ USize.lt_iff_toNat_lt.mp hi
    let st := IEEEBinary.twoSum q (e.uget i hi')
    grow.loop e mu hmu (i + 1) st.1 (if isNonzero st.2 then out.push st.2 else out)
  else if isNonzero q then out.push q else out
termination_by e.size - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt hi; omega

omit [IEEEBinary F] in
/-- `grow.loop` computes `growList` on the components from `i` on, appended to `out`. -/
theorem Lemmas.toList_grow_loop (e : Buffer F) (mu : USize) (hmu : mu.toNat = e.size) (i : USize)
    (q : F) (out : Buffer F) :
    (grow.loop e mu hmu i q out).toArray.toList =
      out.toArray.toList ++ growList q (e.toArray.toList.drop i.toNat) := by
  fun_induction grow.loop e mu hmu i q out with
  | case1 i q out hi hi' st ih =>
    have hlen : i.toNat < e.toArray.toList.length := by simpa using hi'
    have hdrop : e.toArray.toList.drop i.toNat =
        e.uget i hi' :: e.toArray.toList.drop (i + 1).toNat := by
      rw [USize.toNat_add_one_of_lt hi, List.drop_eq_getElem_cons hlen, Buffer.Lemmas.uget_eq_get,
        Buffer.Lemmas.get_eq_getElem_toArray]
      simp only [Array.getElem_toList]
    simp only [dite_eq_ite] at ih
    rw [ih, hdrop, growList]
    split_ifs <;> simp_all [Buffer.Lemmas.toArray_push, st]
  | case2 i q out hi hq =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat)), growList]
    simp [hq, Buffer.Lemmas.toArray_push]
  | case3 i q out hi hq =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat)), growList]
    simp [hq]

/-! ### `foldComps`: the run-time loop over the components -/

section FoldComps

omit [ROps F] [IEEEBinary F]

variable {β : Type}

/-- The loop of `foldComps` over the components `i, i + 1, …, mu - 1` of `e`, with accumulator
`acc`: a `USize` loop reading `e.uget i _`, no conversion of the payload. -/
@[specialize] def foldComps.loop (g : β → F → β) (e : Buffer F) (mu : USize)
    (hmu : mu.toNat = e.size) (i : USize) (acc : β) : β :=
  if hi : i < mu then
    have hi' : i.toNat < e.size := hmu ▸ USize.lt_iff_toNat_lt.mp hi
    foldComps.loop g e mu hmu (i + 1) (g acc (e.uget i hi'))
  else acc
termination_by e.size - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt hi; omega

/-- `foldComps.loop` is `List.foldl` on the components from `i` on. -/
theorem Lemmas.foldComps_loop_eq (g : β → F → β) (e : Buffer F) (mu : USize) (hmu : mu.toNat = e.size)
    (i : USize) (acc : β) :
    foldComps.loop g e mu hmu i acc = (e.toArray.toList.drop i.toNat).foldl g acc := by
  fun_induction foldComps.loop g e mu hmu i acc with
  | case1 i acc hi hi' ih =>
    have hlen : i.toNat < e.toArray.toList.length := by simpa using hi'
    have hdrop : e.toArray.toList.drop i.toNat =
        e.uget i hi' :: e.toArray.toList.drop (i + 1).toNat := by
      rw [USize.toNat_add_one_of_lt hi, List.drop_eq_getElem_cons hlen, Buffer.Lemmas.uget_eq_get,
        Buffer.Lemmas.get_eq_getElem_toArray]
      simp only [Array.getElem_toList]
    rw [ih, hdrop, List.foldl_cons]
  | case2 i acc hi =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat))]
    rfl

end FoldComps

/-- The bound on every carry and component of the loop `growList q xs`:
`|q| + 2 (|x₀| + |x₁| + ⋯)`. -/
noncomputable def growBound (q : F) (xs : List F) : ℝ :=
  |toReal q| + 2 * Rounding.magSum (xs.map toReal)

end AdaptiveFloat

end NumLean
