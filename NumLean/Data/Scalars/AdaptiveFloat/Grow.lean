module

public import NumLean.Data.Scalars.AdaptiveFloat.Basic
public import NumLean.Data.Scalars.AdaptiveFloat.Sign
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
* `grow_spec` (Theorem 10): for a nonoverlapping `e`, a finite `b` and `GrowMargin e b`, `grow e b`
  is nonoverlapping and has value `e.eval + toReal b` (`eval_grow`, `nonoverlapping_grow`).
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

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
theorem foldComps_loop_eq (g : β → F → β) (e : Buffer F) (mu : USize) (hmu : mu.toNat = e.size)
    (i : USize) (acc : β) :
    foldComps.loop g e mu hmu i acc = (e.toArray.toList.drop i.toNat).foldl g acc := by
  fun_induction foldComps.loop g e mu hmu i acc with
  | case1 i acc hi hi' ih =>
    have hlen : i.toNat < e.toArray.toList.length := by simpa using hi'
    have hdrop : e.toArray.toList.drop i.toNat =
        e.uget i hi' :: e.toArray.toList.drop (i + 1).toNat := by
      rw [USize.toNat_add_one_of_lt hi, List.drop_eq_getElem_cons hlen, Buffer.uget_eq_get,
        Buffer.get_eq_getElem_toArray]
      simp only [Array.getElem_toList]
    rw [ih, hdrop, List.foldl_cons]
  | case2 i acc hi =>
    have : ¬ i.toNat < e.size := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    rw [List.drop_of_length_le (by simpa using (by omega : e.size ≤ i.toNat))]
    rfl

/-- `foldComps` with the bound `e.comps.size < USize.size` checked: the verified loop. Otherwise
(no allocation holds that many components) the spec fallback. -/
@[inline] def foldCompsCore (g : β → F → β) (init : β) (e : AdaptiveFloat F) : β :=
  if hm : e.comps.size < USize.size then
    foldComps.loop g e.comps (USize.ofNatLT _ hm) (USize.toNat_ofNatLT ..) 0 init
  else
    e.toList.foldl g init

/-- Run-time body of `foldComps`, attached with `@[implemented_by]`: the same loop with the bound
`e.comps.size.toUSize`. Sound for the reason given at `growImpl`: a buffer has fewer than
`USize.size` elements, and `lcProof` is the equation `mu.toNat = e.size` that the spec branch of
`foldCompsCore` has checked. -/
@[inline] unsafe def foldCompsImpl (g : β → F → β) (init : β) (e : AdaptiveFloat F) : β :=
  foldComps.loop g e.comps e.comps.size.toUSize lcProof 0 init

/-- The left fold of `g` over the components of `e`, in order, without converting the payload to a
list or an array. The one run-time loop that the operations of `AdaptiveFloat` use to read all
components (`foldComps_eq_foldl`). -/
@[implemented_by foldCompsImpl] def foldComps (g : β → F → β) (init : β) (e : AdaptiveFloat F) :
    β :=
  foldCompsCore g init e

/-- `foldComps` is the left fold over `toList`, for all arguments. -/
theorem foldComps_eq_foldl (g : β → F → β) (init : β) (e : AdaptiveFloat F) :
    foldComps g init e = e.toList.foldl g init := by
  unfold foldComps foldCompsCore
  split_ifs with hm
  · rw [foldComps_loop_eq]
    simp [toList]
  · rfl

end FoldComps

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

/-! ### The invariant -/

/-- **The invariant of Grow-Expansion** (the core of Shewchuk's Theorem 10): `growList q xs` is
nonoverlapping, and its first output lies on a grid above `ℓ`.

`ℓ` is the magnitude of the last output so far (`0` at the start) and `K` a grid of the carry `q`
above `ℓ`. The head hypothesis says the same of the next component. Only nonoverlapping is used:
no tie rule and no hypothesis on `precision F`. -/
theorem nonoverlapping_growList {q : F} {xs : List F} {ℓ : ℝ} {K : ℤ}
    (hq : ROps.IsFinite q) (hxs : Rounding.Nonoverlapping (xs.map toReal))
    (hm : 2 * growBound q xs ≤ maxFinite F)
    (hqK : Rounding.OnGrid K (toReal q)) (hℓK : ℓ < 2 ^ K)
    (hhead : ∀ x ∈ xs.head?, ∃ k : ℤ, Rounding.OnGrid k (toReal x) ∧ ℓ < 2 ^ k) :
    let out := (growList q xs).map toReal
    Rounding.Nonoverlapping out ∧ ∀ y ∈ out.head?, ∃ k : ℤ, Rounding.OnGrid k y ∧ ℓ < 2 ^ k := by
  induction xs generalizing q ℓ K with
  | nil =>
    intro out
    by_cases h : isNonzero q
    · have hout : out = [toReal q] := by simp [out, growList, h]
      rw [hout]
      exact ⟨.singleton ((isNonzero_iff hq).1 h), by simpa using ⟨K, hqK, hℓK⟩⟩
    · have hout : out = [] := by simp [out, growList, h]
      rw [hout]
      exact ⟨.nil, by simp⟩
  | cons x xs ih =>
    intro out
    rw [List.map_cons] at hxs
    have hx0 : toReal x ≠ 0 := hxs.ne_zero _ (by simp)
    have hx := isFinite_of_toReal_ne_zero hx0
    obtain ⟨hs, ht, -, hm'⟩ := growStep hq hx hm
    obtain ⟨hA, hB⟩ := growBound_margins hm
    obtain ⟨k₀, hxk₀, hℓk₀⟩ := hhead x (by simp)
    -- anything at most `|x|` is below the grid of the next component
    have hnext : ∀ ℓ' : ℝ, ℓ' ≤ |toReal x| →
        ∀ x' ∈ xs.head?, ∃ k : ℤ, Rounding.OnGrid k (toReal x') ∧ ℓ' < 2 ^ k := by
      intro ℓ' hℓ' x' hx'
      cases xs with
      | nil => simp at hx'
      | cons z zs =>
        obtain rfl : z = x' := by simpa using hx'
        obtain ⟨k, hk, hlt⟩ := (Rounding.nonoverlapping_cons_cons_iff.1 hxs).2.1
        exact ⟨k, hk, hℓ'.trans_lt hlt⟩
    have hℓx : ℓ ≤ |toReal x| := hℓk₀.le.trans (hxk₀.two_zpow_le_abs hx0)
    -- `q`, `x`, and so `s`, `t`, are on the grid `K'`, which is above `ℓ`
    have hℓK' : ℓ < 2 ^ min K k₀ := by
      rcases min_choice K k₀ with h | h <;> rw [h] <;> assumption
    obtain ⟨hsK', htK'⟩ := onGrid_twoSum hq hx hA hB (hqK.mono (min_le_left K k₀))
      (hxk₀.mono (min_le_right K k₀))
    by_cases htn : isNonzero (twoSum q x).2
    · -- `t` is kept
      have hout : out = toReal (twoSum q x).2 :: (growList (twoSum q x).1 xs).map toReal := by
        simp [out, growList, htn]
      obtain ⟨K'', hsK'', htK''⟩ := belowGrid_twoSum hq hx hA hB
      obtain ⟨hrest, hrestHead⟩ := ih hs hxs.tail hm' hsK'' htK''
        (hnext _ (abs_snd_twoSum_le_right hq hx hA hB))
      rw [hout]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (isNonzero_iff ht).1 htn
        · exact hrest.ne_zero y hy
      · cases hl : (growList (twoSum q x).1 xs).map toReal with
        | nil => exact List.isChain_singleton _
        | cons y l =>
          rw [hl] at hrest hrestHead
          exact List.isChain_cons_cons.2 ⟨hrestHead y (by simp), hrest.isChain⟩
      · intro y hy
        obtain rfl : toReal (twoSum q x).2 = y := by simpa using hy
        exact ⟨_, htK', hℓK'⟩
    · -- `t` is dropped
      have hout : out = (growList (twoSum q x).1 xs).map toReal := by
        simp [out, growList, htn]
      rw [hout]
      exact ih hs hxs.tail hm' hsK' hℓK' (hnext _ hℓx)

/-! ### The main theorem -/

/-- `grow` is exact: `(grow e b).eval = e.eval + toReal b`, if `e` is nonoverlapping and `b` is
finite, with no overflow (`GrowMargin`). -/
theorem eval_grow {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping) (hb : ROps.IsFinite b)
    (hm : GrowMargin e b) : (grow e b).eval = e.eval + toReal b := by
  have h := sum_growList hb (fun x hx => he.isFinite hx) hm
  unfold eval values
  rw [toList_grow, h]
  simp [add_comm]

/-- `grow` keeps the invariant: the result is nonoverlapping, with zeros eliminated. -/
theorem nonoverlapping_grow {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping)
    (hb : ROps.IsFinite b) (hm : GrowMargin e b) : (grow e b).Nonoverlapping := by
  have hgrid : ∀ x : F, Rounding.OnGrid (emin F) (toReal x) := fun x =>
    (isBinaryFloat_toReal x).onGrid_emin
  have hpos : (0 : ℝ) < 2 ^ emin F := zpow_pos (by norm_num) _
  have h := (nonoverlapping_growList (ℓ := 0) (K := emin F) hb he hm (hgrid b) hpos
    (fun x _ => ⟨emin F, hgrid x, hpos⟩)).1
  unfold Nonoverlapping values
  rwa [toList_grow]

/-- **Grow-Expansion is exact and keeps the invariant** (Shewchuk 1997, Theorem 10). If `e` is
nonoverlapping, `b` is finite and nothing overflows (`GrowMargin e b`), then `grow e b` is
nonoverlapping and its value is exactly `e.eval + toReal b`. Zeros are eliminated (the field
`Rounding.Nonoverlapping.ne_zero`), and increasing magnitude follows from the chain
(`Rounding.BelowGrid.abs_lt_abs`). No round-to-even and no
hypothesis on `precision F` is needed: the proof only uses that the `twoSum` rounding is to a
nearest float. -/
theorem grow_spec {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping) (hb : ROps.IsFinite b)
    (hm : GrowMargin e b) : (grow e b).Nonoverlapping ∧ (grow e b).eval = e.eval + toReal b :=
  ⟨nonoverlapping_grow he hb hm, eval_grow he hb hm⟩

/-! ### Size and grid -/

omit [IEEEBinary F] in
theorem length_growList_le (q : F) (xs : List F) : (growList q xs).length ≤ xs.length + 1 := by
  induction xs generalizing q with
  | nil =>
    unfold growList
    split_ifs <;> simp
  | cons x xs ih =>
    unfold growList
    simp only
    split_ifs
    · have := ih (IEEEBinary.twoSum q x).1
      simp only [List.length_cons]
      omega
    · have := ih (IEEEBinary.twoSum q x).1
      simp only [List.length_cons]
      omega

omit [IEEEBinary F] in
/-- `grow` adds at most one component. -/
theorem size_grow_le (e : AdaptiveFloat F) (b : F) : (grow e b).size ≤ e.size + 1 := by
  have h := length_growList_le b e.toList
  rw [← toList_grow, length_toList, length_toList] at h
  exact h

/-- Everything `growList` outputs is on the grid of the inputs. -/
theorem onGrid_growList {q : F} {xs : List F} {k : ℤ} (hq : ROps.IsFinite q)
    (hxs : ∀ x ∈ xs, ROps.IsFinite x) (hm : 2 * growBound q xs ≤ maxFinite F)
    (hqk : Rounding.OnGrid k (toReal q)) (hxk : ∀ x ∈ xs, Rounding.OnGrid k (toReal x)) :
    ∀ y ∈ growList q xs, Rounding.OnGrid k (toReal y) := by
  induction xs generalizing q with
  | nil =>
    intro y hy
    unfold growList at hy
    split_ifs at hy
    · rw [List.mem_singleton.1 hy]; exact hqk
    · simp at hy
  | cons x xs ih =>
    intro y hy
    obtain ⟨hs, ht, -, hm'⟩ := growStep hq (hxs x (by simp)) hm
    obtain ⟨hA, hB⟩ := growBound_margins hm
    obtain ⟨hsk, htk⟩ := onGrid_twoSum hq (hxs x (by simp)) hA hB hqk (hxk x (by simp))
    have hrest := ih hs (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hm' hsk
      (fun z hz => hxk z (List.mem_cons_of_mem _ hz))
    unfold growList at hy
    simp only at hy
    split_ifs at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact htk
      · exact hrest y hy
    · exact hrest y hy

/-- `grow` keeps a common grid: if `e` and `b` are on `2 ^ k`, so is `grow e b`. -/
theorem onGrid_grow {e : AdaptiveFloat F} {b : F} {k : ℤ} (he : e.Nonoverlapping)
    (hb : ROps.IsFinite b) (hm : GrowMargin e b) (heg : ∀ x ∈ e.values, Rounding.OnGrid k x)
    (hbg : Rounding.OnGrid k (toReal b)) : ∀ x ∈ (grow e b).values, Rounding.OnGrid k x := by
  intro x hx
  unfold values at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [toList_grow] at hy
  exact onGrid_growList hb (fun z hz => he.isFinite hz) hm hbg
    (fun z hz => heg _ (List.mem_map_of_mem hz)) y hy

/-! ### The magnitude bound -/

/-- The growth factor of the magnitude sum in `grow`: `1 + 2 ^ (3 - p) = 1 + 8 u`. -/
noncomputable abbrev growFactor (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  1 + 2 ^ (3 - (precision F : ℤ))

theorem growFactor_eq : growFactor F = 1 + 8 * unitRoundoff F := by
  rw [growFactor, unitRoundoff_eq_zpow, sub_eq_add_neg, zpow_add₀ two_ne_zero]
  norm_num

theorem one_le_growFactor : 1 ≤ growFactor F := by
  rw [growFactor_eq]
  have := unitRoundoff_pos (F := F)
  linarith

/-- The loop of `grow`, tracked through the magnitude sum. `S` is the magnitude sum of the errors
output so far and `A` is `|b|` plus the magnitudes of the components consumed so far: the output
magnitude sum plus `S` stays within `1 + 8 u` times `A` plus the rest. The invariant `S ≤ 4 u A`
holds because each error kept is at most `u |s|` and, being above the grid of the earlier errors,
at least their sum. -/
theorem magSum_growList_add_le {q : F} {xs : List F} {S A : ℝ} {K : ℤ}
    (hq : ROps.IsFinite q) (hxs : Rounding.Nonoverlapping (xs.map toReal))
    (hm : 2 * growBound q xs ≤ maxFinite F)
    (hqK : Rounding.OnGrid K (toReal q)) (hSK : S < 2 ^ K)
    (hhead : ∀ x ∈ xs.head?, ∃ k : ℤ, Rounding.OnGrid k (toReal x) ∧ S < 2 ^ k)
    (hS0 : 0 ≤ S) (hS : S ≤ 4 * unitRoundoff F * A) (hqA : |toReal q| ≤ A + S) :
    Rounding.magSum ((growList q xs).map toReal) + S ≤
      (1 + 8 * unitRoundoff F) * (A + Rounding.magSum (xs.map toReal)) := by
  have hu : 0 < unitRoundoff F := unitRoundoff_pos
  have hu4 : unitRoundoff F ≤ 1 / 4 := by
    have := unitRoundoff_le_two_zpow_neg (F := F) (k := 2) (two_le_precision F)
    norm_num at this ⊢
    simpa using this
  induction xs generalizing q S A K with
  | nil =>
    have hA : 0 ≤ A := by
      by_contra h
      push Not at h
      nlinarith
    simp only [List.map_nil, Rounding.magSum_nil, add_zero]
    unfold growList
    split_ifs
    · simp only [List.map_cons, List.map_nil, Rounding.magSum_cons, Rounding.magSum_nil, add_zero]
      nlinarith
    · simp only [List.map_nil, Rounding.magSum_nil, zero_add]
      nlinarith
  | cons x xs ih =>
    rw [List.map_cons] at hxs
    have hx0 : toReal x ≠ 0 := hxs.ne_zero _ (by simp)
    have hx := isFinite_of_toReal_ne_zero hx0
    obtain ⟨hs, ht, hsum, hm'⟩ := growStep hq hx hm
    obtain ⟨hA, hB⟩ := growBound_margins hm
    obtain ⟨-, -, -, htu⟩ := twoSum_spec hq hx hA hB
    obtain ⟨k₀, hxk₀, hSk₀⟩ := hhead x (by simp)
    have hSK' : S < 2 ^ min K k₀ := by
      rcases min_choice K k₀ with h | h <;> rw [h] <;> assumption
    obtain ⟨hsK', htK'⟩ := onGrid_twoSum hq hx hA hB (hqK.mono (min_le_left K k₀))
      (hxk₀.mono (min_le_right K k₀))
    have hgrid : ∀ {k : ℤ} {z : ℝ}, ∀ x' ∈ xs.head?, z ≤ |toReal x| →
        (∃ k : ℤ, Rounding.OnGrid k (toReal x') ∧ |toReal x| < 2 ^ k) := by
      intro _ _ x' hx' _
      cases xs with
      | nil => simp at hx'
      | cons z zs =>
        obtain rfl : z = x' := by simpa using hx'
        exact (Rounding.nonoverlapping_cons_cons_iff.1 hxs).2.1
    have hxabs := abs_nonneg (toReal x)
    have hsq : |toReal (twoSum q x).1| ≤ |toReal q| + |toReal x| + |toReal (twoSum q x).2| := by
      have : toReal (twoSum q x).1 = toReal q + toReal x - toReal (twoSum q x).2 := by linarith
      rw [this]
      refine (abs_sub _ _).trans ?_
      linarith [abs_add_le (toReal q) (toReal x)]
    by_cases htn : isNonzero (twoSum q x).2
    · have ht0 : toReal (twoSum q x).2 ≠ 0 := (isNonzero_iff ht).1 htn
      have hSlt : S < |toReal (twoSum q x).2| :=
        hSK'.trans_le (htK'.two_zpow_le_abs ht0)
      obtain ⟨K'', hsK'', htK''⟩ := belowGrid_twoSum hq hx hA hB
      have htabs := abs_nonneg (toReal (twoSum q x).2)
      have hsabs : |toReal (twoSum q x).1| ≤
          (A + |toReal x|) + (S + |toReal (twoSum q x).2|) := by linarith
      have hS' : S + |toReal (twoSum q x).2| ≤ 4 * unitRoundoff F * (A + |toReal x|) := by
        have h1 : S + |toReal (twoSum q x).2| ≤ 2 * (unitRoundoff F * |toReal (twoSum q x).1|) := by
          linarith
        have h2 : unitRoundoff F * |toReal (twoSum q x).1| ≤
            unitRoundoff F * ((A + |toReal x|) + (S + |toReal (twoSum q x).2|)) :=
          mul_le_mul_of_nonneg_left hsabs hu.le
        nlinarith
      have h' := ih (q := (twoSum q x).1) (S := S + |toReal (twoSum q x).2|)
        (A := A + |toReal x|) (K := K'') hs hxs.tail hm' hsK''
        (by have := Rounding.abs_add_lt_two_zpow htK' ht0 htK'' hSK'; linarith)
        (by
          intro x' hx'
          obtain ⟨k, hk, hlt⟩ := hgrid (k := 0) (z := 0) x' hx' hxabs
          refine ⟨k, hk, ?_⟩
          have := Rounding.abs_add_lt_two_zpow htK' ht0
            ((abs_snd_twoSum_le_right hq hx hA hB).trans_lt hlt) hSK'
          linarith)
        (by linarith) hS' hsabs
      have hout : (growList q (x :: xs)).map toReal =
          toReal (twoSum q x).2 :: (growList (twoSum q x).1 xs).map toReal := by
        simp [growList, htn]
      rw [hout, Rounding.magSum_cons, List.map_cons, Rounding.magSum_cons]
      nlinarith
    · have ht0 : toReal (twoSum q x).2 = 0 := by
        by_contra h0
        exact htn ((isNonzero_iff ht).2 h0)
      rw [ht0, abs_zero] at hsq
      have h' := ih (q := (twoSum q x).1) (S := S)
        (A := A + |toReal x|) (K := min K k₀) hs hxs.tail hm' hsK' hSK'
        (by
          intro x' hx'
          obtain ⟨k, hk, hlt⟩ := hgrid (k := 0) (z := 0) x' hx' hxabs
          exact ⟨k, hk, (hSk₀.trans_le (hxk₀.two_zpow_le_abs hx0)).trans hlt⟩)
        hS0 (by nlinarith) (by linarith)
      have hout : (growList q (x :: xs)).map toReal =
          (growList (twoSum q x).1 xs).map toReal := by
        simp [growList, htn]
      rw [hout, List.map_cons, Rounding.magSum_cons]
      nlinarith

/-- **The magnitude bound of `grow`**: `magSum (grow e b) ≤ (1 + 2 ^ (3 - p)) (magSum e + |b|)`. -/
theorem magSum_grow_le {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping)
    (hb : ROps.IsFinite b) (hm : GrowMargin e b) :
    (grow e b).magSum ≤ growFactor F * (e.magSum + |toReal b|) := by
  have hgrid : ∀ x : F, Rounding.OnGrid (emin F) (toReal x) := fun x =>
    (isBinaryFloat_toReal x).onGrid_emin
  have hpos : (0 : ℝ) < 2 ^ emin F := zpow_pos (by norm_num) _
  have h := magSum_growList_add_le (S := 0) (A := |toReal b|) (K := emin F) hb he hm (hgrid b) hpos
    (fun x _ => ⟨emin F, hgrid x, hpos⟩) le_rfl
    (by have := unitRoundoff_pos (F := F); positivity) (by simp)
  rw [growFactor_eq]
  unfold magSum values
  rw [toList_grow]
  simp only [add_zero] at h
  calc _ ≤ _ := h
    _ = _ := by rw [add_comm (|toReal b|)]

end AdaptiveFloat

end NumLean
