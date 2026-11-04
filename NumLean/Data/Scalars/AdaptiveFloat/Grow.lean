module

public import NumLean.Data.Scalars.AdaptiveFloat.Basic
@[expose] public section

/-!
# Grow-Expansion

`AdaptiveFloat.grow e b` adds a float `b` to `e` with one `twoSum` per component, as in Shewchuk's
Grow-Expansion (*Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
Predicates*, 1997, §2.4, Theorem 10): the running sum `q` starts at `b`, each component `x`
gives `(q', t) = twoSum q x`, the error `t` is output when it is nonzero and `q'` continues, and
the last `q` is output when it is nonzero.

* `growList q l` is the list model, for proofs only.
* `grow.loop` is the run-time loop over the packed components, a `USize` loop in the style of
  `Buffer.ofUFn.loop`.
* `toList_grow : (grow e b).toList = growList b e.toList` holds for all `e` and `b`.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- The list model of `grow`: Grow-Expansion of `q` into the list, dropping zero errors. -/
def growList (q : F) : List F → List F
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
theorem toList_grow_loop (e : Buffer F) (mu : USize) (hmu : mu.toNat = e.size) (i : USize)
    (q : F) (out : Buffer F) :
    (grow.loop e mu hmu i q out).toArray.toList =
      out.toArray.toList ++ growList q (e.toArray.toList.drop i.toNat) := by
  fun_induction grow.loop e mu hmu i q out with
  | case1 i q out hi hi' st ih =>
    have hlen : i.toNat < e.toArray.toList.length := by simpa using hi'
    have hdrop : e.toArray.toList.drop i.toNat =
        e.uget i hi' :: e.toArray.toList.drop (i + 1).toNat := by
      rw [USize.toNat_add_one_of_lt hi, List.drop_eq_getElem_cons hlen, Buffer.uget_eq_get,
        Buffer.get_eq_getElem_toArray]
      simp only [Array.getElem_toList]
    simp only [dite_eq_ite] at ih
    rw [ih, hdrop, growList]
    split_ifs <;> simp [Buffer.toArray_push, st]
  | case2 i q out hi hq =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat)), growList]
    simp [hq, Buffer.toArray_push]
  | case3 i q out hi hq =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat)), growList]
    simp [hq]

/-- `grow` with the bound `e.comps.size < USize.size` checked: the verified loop. Otherwise (no
allocation holds that many components) the spec fallback. -/
@[inline] def growCore (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  if hm : e.comps.size < USize.size then
    ⟨grow.loop e.comps (USize.ofNatLT _ hm) (USize.toNat_ofNatLT ..) 0 b
      (Buffer.emptyWithCapacity (e.comps.size + 1))⟩
  else
    ⟨Buffer.ofArray (growList b e.toList).toArray⟩

/-- Run-time body of `grow`, attached with `@[implemented_by]`: the same loop with the bound
`e.comps.size.toUSize`. Sound because a buffer has fewer than `USize.size` elements (its bytes
fit in memory), so `toUSize` does not wrap, and `lcProof` is the equation `mu.toNat = e.size`
that the spec branch of `growCore` has checked. -/
@[inline] unsafe def growImpl (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  ⟨grow.loop e.comps e.comps.size.toUSize lcProof 0 b
    (Buffer.emptyWithCapacity (e.comps.size + 1))⟩

/-- **Grow-Expansion** (Shewchuk 1997, §2.4): `e + b` with one `twoSum` per component, zero
errors dropped. Only the run-time bound `mu` is outside the proof: the loop itself is the verified
one (`toList_grow`). -/
@[implemented_by growImpl] def grow (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  growCore e b

omit [IEEEBinary F] in
/-- The components of `grow e b` are `growList b` of those of `e`, for all `e` and `b`. -/
theorem toList_grow (e : AdaptiveFloat F) (b : F) : (grow e b).toList = growList b e.toList := by
  unfold grow growCore
  split_ifs with hm
  · simp only [toList]
    rw [toList_grow_loop]
    simp
  · simp [toList]

/-! ### The carry bound and exactness -/

/-- The bound on every carry and component of the loop `growList q xs`:
`|q| + 2 (|x₀| + |x₁| + ⋯)`. -/
noncomputable def growBound (q : F) (xs : List F) : ℝ :=
  |toReal q| + 2 * Rounding.magSum (xs.map toReal)

/-- No overflow in `grow e b`: twice the bound is at most `maxFinite F`. -/
def GrowMargin (e : AdaptiveFloat F) (b : F) : Prop :=
  2 * growBound b e.toList ≤ maxFinite F

/-- `GrowMargin` is what makes every `twoSum` of the loop satisfy the margins of `twoSum_spec`
(`2 |q| ≤ maxFinite F` and `2 |x| ≤ maxFinite F`, see `growStep`). -/
theorem growMargin_iff {e : AdaptiveFloat F} {b : F} :
    GrowMargin e b ↔ 2 * (|toReal b| + 2 * e.magSum) ≤ maxFinite F := Iff.rfl

theorem growBound_nonneg (q : F) (xs : List F) : 0 ≤ growBound q xs := by
  unfold growBound
  have := Rounding.magSum_nonneg (xs.map toReal)
  positivity

/-- The margins of one step of the loop. -/
theorem growBound_margins {q x : F} {xs : List F} (h : 2 * growBound q (x :: xs) ≤ maxFinite F) :
    2 * |toReal q| ≤ maxFinite F ∧ 2 * |toReal x| ≤ maxFinite F := by
  unfold growBound at h
  rw [List.map_cons, Rounding.magSum_cons] at h
  have := Rounding.magSum_nonneg (xs.map toReal)
  have := abs_nonneg (toReal q)
  have := abs_nonneg (toReal x)
  constructor <;> linarith

/-- The carry of one step stays within the bound. -/
theorem growBound_fst_twoSum_le {q x : F} {xs : List F} (hq : ROps.IsFinite q)
    (hx : ROps.IsFinite x) (hA : 2 * |toReal q| ≤ maxFinite F) (hB : 2 * |toReal x| ≤ maxFinite F) :
    growBound (twoSum q x).1 xs ≤ growBound q (x :: xs) := by
  have := abs_fst_twoSum_le hq hx hA hB
  unfold growBound
  rw [List.map_cons, Rounding.magSum_cons]
  linarith

/-- One step of the loop: with the margin of `q :: x :: xs`, `twoSum q x` is finite and exact, and
the carry satisfies the margin of the rest. -/
theorem growStep {q x : F} {xs : List F} (hq : ROps.IsFinite q) (hx : ROps.IsFinite x)
    (hm : 2 * growBound q (x :: xs) ≤ maxFinite F) :
    ROps.IsFinite (twoSum q x).1 ∧ ROps.IsFinite (twoSum q x).2 ∧
      toReal (twoSum q x).1 + toReal (twoSum q x).2 = toReal q + toReal x ∧
      2 * growBound (twoSum q x).1 xs ≤ maxFinite F := by
  obtain ⟨hA, hB⟩ := growBound_margins hm
  obtain ⟨hs, ht, hsum, -⟩ := twoSum_spec hq hx hA hB
  exact ⟨hs, ht, hsum, (by linarith [growBound_fst_twoSum_le (xs := xs) hq hx hA hB])⟩

/-- Every element of `growList q xs` is finite. -/
theorem isFinite_of_mem_growList {q : F} {xs : List F} (hq : ROps.IsFinite q)
    (hxs : ∀ x ∈ xs, ROps.IsFinite x) (hm : 2 * growBound q xs ≤ maxFinite F) :
    ∀ y ∈ growList q xs, ROps.IsFinite y := by
  induction xs generalizing q with
  | nil =>
    intro y hy
    unfold growList at hy
    split_ifs at hy
    · rw [List.mem_singleton.1 hy]; exact hq
    · simp at hy
  | cons x xs ih =>
    intro y hy
    obtain ⟨hs, ht, -, hm'⟩ := growStep hq (hxs x (by simp)) hm
    unfold growList at hy
    simp only at hy
    split_ifs at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ht
      · exact ih hs (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hm' y hy
    · exact ih hs (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hm' y hy

/-- `growList` is exact: it sums to `toReal q` plus the sum of the list. -/
theorem sum_growList {q : F} {xs : List F} (hq : ROps.IsFinite q)
    (hxs : ∀ x ∈ xs, ROps.IsFinite x) (hm : 2 * growBound q xs ≤ maxFinite F) :
    ((growList q xs).map toReal).sum = toReal q + (xs.map toReal).sum := by
  induction xs generalizing q with
  | nil =>
    unfold growList
    split_ifs with h
    · simp
    · have : toReal q = 0 := by
        by_contra h0
        exact h ((isNonzero_iff hq).2 h0)
      simp [this]
  | cons x xs ih =>
    obtain ⟨hs, ht, hsum, hm'⟩ := growStep hq (hxs x (by simp)) hm
    have hrest := ih hs (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hm'
    unfold growList
    simp only
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, hrest, List.map_cons, List.sum_cons]
      linarith
    · have : toReal (twoSum q x).2 = 0 := by
        by_contra h0
        exact h ((isNonzero_iff ht).2 h0)
      rw [hrest, List.map_cons, List.sum_cons]
      linarith

end AdaptiveFloat

end NumLean
