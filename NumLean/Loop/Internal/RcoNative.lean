/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range
public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Mathlib.Data.UInt

/-!
# Native-step ranges: the loop and its instances

`foldRcoNativeLoop`, the run-time loop behind `for_all` over a `Std.Rco α`: it takes the upper bound
as a parameter (`upper`, with `hupper : xs.upper = upper`) and tests against it, so `xs` occurs only
in types and in the termination measure and is erased: at run time a range costs no allocation and
the loop reads no bound from an object on each iteration. `foldRcoNativeLoop_eq_foldl` says that it
is `List.foldl` over `rcoNativeEntriesFrom`, which gives `instLawfulFoldRcoNative`. It also has the
`RcoNativeStep` instances for `Nat`, `Int`, `UInt64`, `USize`, `Int64` and `Int32`,
`instLawfulRcoNativeStep` and the
enumeration lemmas for `Nat` and `USize`. It serves `RcoNativeStep` in `NumLean/Loop/Range.lean`.

* `allRcoNative`: the early-exit test of every member of a range, built like `foldRcoNativeLoop` (the
  upper bound is a parameter of the loop, and it stops at the first `false`); `allRcoNative_eq_true` says
  that it decides `∀ a (h : a ∈ xs), p a h = true`.
* `rcoNativeEntriesFrom_usize_map_toNat`: the enumeration of a `USize` range, as that of `Nat`.
* `rangeLoop_eq_foldl`: a loop over a `USize` range, given by its unfolding equation
  `loop k s = if k < stop then loop (k + 1) (step k s) else s`, is the `Fin.foldl` of its steps at
  `start, start + 1, …, stop - 1`; `rangeLoop_eq_foldl_dep` is the same for a loop whose state carries a
  proof tied to the counter (`hout : size out = k.toNat + 1` of a loop that pushes at `k + 1`): the step
  keeps the invariant, and the loop is the fold of its steps on the state without the proof.
* `scatter_obs_eq_foldl`: the specification of every scatter kernel (a loop over the entries `k < n` of an index
  table that changes the slot `idx k`): `rangeLoop_eq_foldl` and the slot lemma `Fin.obs_foldl_eq_foldl`
  in a row. The slot lemma and the folds of the conditional updates at a slot that the table hits once or never
  (`Fin.foldl_write_of_eq`, `Fin.foldl_write_of_forall_ne`, `Fin.foldl_update_of_eq`,
  `Fin.foldl_update_of_forall_ne`) are pure `Fin.foldl` lemmas, in `NumLean/Mathlib/Data/Fin/Foldl.lean`.
-/

@[expose] public section

namespace NumLean

@[always_inline, inline, specialize] def foldRcoNativeLoop {α : Type u} {β : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ xs → β → β) : β :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    foldRcoNativeLoop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) (f i hmem acc) f
  else
    acc
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

theorem foldRcoNativeLoop_eq_foldl {α : Type u} {β : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ xs → β → β) :
    foldRcoNativeLoop xs upper hupper i hlo acc f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc) acc := by
  subst hupper
  unfold foldRcoNativeLoop rcoNativeEntriesFrom
  split
  · rename_i hhi
    exact foldRcoNativeLoop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) (f i (by exact ⟨hlo, hhi⟩) acc) f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

/-- `allRcoNative` from `i` on: the loop of `foldRcoNativeLoop` that stops at the first `false`. The upper
bound is a parameter (`upper`, with `hupper : xs.upper = upper`), as in `foldRcoNativeLoop`. -/
@[always_inline, inline, specialize] def allRcoNativeLoop {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (p : (a : α) → a ∈ xs → Bool) : Bool :=
  if hhi : i < upper then
    if p i (by exact ⟨hlo, hupper ▸ hhi⟩) then
      allRcoNativeLoop xs upper hupper (RcoNativeStep.next i)
        (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) p
    else
      false
  else
    true
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

/-- `p a h` holds for every member `a` of the range `xs`; the loop runs in the order of the range and
stops at the first failure. Like `foldRcoNativeLoop`, it takes the upper bound as a parameter, so a range
costs no allocation. -/
@[always_inline, inline, specialize] def allRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (p : (a : α) → a ∈ xs → Bool) : Bool :=
  allRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) p

theorem allRcoNativeLoop_eq_all {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (p : (a : α) → a ∈ xs → Bool) :
    allRcoNativeLoop xs upper hupper i hlo p =
      (rcoNativeEntriesFrom xs i hlo).all (fun a => p a.1 a.2) := by
  subst hupper
  unfold allRcoNativeLoop rcoNativeEntriesFrom
  split
  · rename_i hhi
    by_cases hp : p i ⟨hlo, hhi⟩ = true
    · simp only [hp, ↓reduceIte, List.all_cons, Bool.true_and]
      exact allRcoNativeLoop_eq_all xs xs.upper rfl (RcoNativeStep.next i)
        (RcoNativeStep.lower_le_next hlo hhi) p
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.false_and]
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

/-- `allRcoNative xs p` is `true` exactly when `p` holds at every member of the range. -/
theorem allRcoNative_eq_true {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] [LawfulRcoNativeStep α]
    (xs : Std.Rco α) (p : (a : α) → a ∈ xs → Bool) :
    allRcoNative xs p = true ↔ ∀ a (h : a ∈ xs), p a h = true := by
  unfold allRcoNative
  rw [allRcoNativeLoop_eq_all, List.all_eq_true]
  constructor
  · intro hall a h
    exact hall ⟨a, h⟩ (LawfulRcoNativeStep.mem_entries h)
  · intro hall a _
    exact hall a.1 a.2

/-- The loop of `foldRcoNativeLoop` on the bounds alone: the range is `⟨lower, upper⟩`, so no range
object is passed (the specialised copies of `foldRcoNativeLoop` keep `xs` as an argument that is
never read, and their callers allocate it on every entry of the loop). It is the run-time body of
`foldRcoNativeLoop` (`foldRcoNativeLoop_eq_impl`). -/
@[specialize] def foldRcoNativeCore {α : Type u} {β : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (lower upper : α) (i : α) (hlo : lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ (⟨lower, upper⟩ : Std.Rco α) → β → β) : β :=
  if hhi : i < upper then
    foldRcoNativeCore lower upper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next (xs := ⟨lower, upper⟩) hlo hhi) (f i ⟨hlo, hhi⟩ acc) f
  else
    acc
termination_by RcoNativeStep.measure ⟨lower, upper⟩ i
decreasing_by exact RcoNativeStep.measure_next_lt (xs := ⟨lower, upper⟩) hhi

theorem foldRcoNativeCore_eq {α : Type u} {β : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (lower upper : α) (i : α) (hlo : lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ (⟨lower, upper⟩ : Std.Rco α) → β → β) :
    foldRcoNativeCore lower upper i hlo acc f =
      foldRcoNativeLoop ⟨lower, upper⟩ upper rfl i hlo acc f := by
  unfold foldRcoNativeCore foldRcoNativeLoop
  split
  · rename_i hhi
    exact foldRcoNativeCore_eq lower upper (RcoNativeStep.next i) _ _ f
  · rfl
termination_by RcoNativeStep.measure ⟨lower, upper⟩ i
decreasing_by exact RcoNativeStep.measure_next_lt (xs := ⟨lower, upper⟩) (by assumption)

/-! ### The machine prefix of a `Nat` range

A `Nat` range runs on a `UInt64` counter below `2 ^ 63` (`instRcoNativeStepNat`, the `fast` fields).
The bound is tested with `hi >>> 63 = 0` and not against the literal `2 ^ 63 - 1`: a `Nat` literal of
that size is parsed from a string at run time, on every entry of the loop. -/

namespace RcoNatFast

/-- `j.toNat` with the top bit masked off: the same number below `2 ^ 63` (`maskNat_eq`). The mask
shows the C compiler that the `Nat` is a scalar, so no big-number branch stays in the loop. -/
@[inline] def maskNat (j : UInt64) : Nat := (j &&& 0x7FFFFFFFFFFFFFFF).toNat

theorem maskNat_eq {j : UInt64} (h : j.toNat < 2 ^ 63) : maskNat j = j.toNat := by
  rw [maskNat, UInt64.toNat_and]
  show j.toNat &&& (2 ^ 63 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- `hi` clamped to `2 ^ 63 - 1`, as a machine word. -/
@[inline] def hi64 (hi : Nat) : UInt64 := if hi >>> 63 = 0 then hi.toUInt64 else 0x7FFFFFFFFFFFFFFF

/-- `lo` clamped to `hi64 hi`, as a machine word. -/
@[inline] def lo64 (lo hi : Nat) : UInt64 :=
  if lo >>> 63 = 0 then (if lo.toUInt64 < hi64 hi then lo.toUInt64 else hi64 hi) else hi64 hi

theorem lt_of_shift {n : Nat} (h : n >>> 63 = 0) : n < 2 ^ 63 := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (by decide)).mp h

theorem shift_of_lt {n : Nat} (h : n < 2 ^ 63) : n >>> 63 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_eq_zero_iff_lt (by decide)).mpr h

theorem toNat_toUInt64_of_shift {n : Nat} (h : n >>> 63 = 0) : n.toUInt64.toNat = n := by
  have := lt_of_shift h
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem hi64_le (hi : Nat) : (hi64 hi).toNat ≤ hi ∧ (hi64 hi).toNat < 2 ^ 63 := by
  unfold hi64; split
  · rename_i h; rw [toNat_toUInt64_of_shift h]; exact ⟨Nat.le_refl _, lt_of_shift h⟩
  · rename_i h
    have : ¬ hi < 2 ^ 63 := fun hlt => h (shift_of_lt hlt)
    refine ⟨?_, by decide⟩
    show 2 ^ 63 - 1 ≤ hi
    omega

theorem hi64_of_shift {hi : Nat} (h : hi >>> 63 = 0) : (hi64 hi).toNat = hi := by
  simp only [hi64, h, ↓reduceIte]; exact toNat_toUInt64_of_shift h

/-- Below the clamped bound, `lo64` is `lo`. -/
theorem lo64_toNat_of_lt {lo hi : Nat} (h : lo64 lo hi < hi64 hi) : (lo64 lo hi).toNat = lo := by
  unfold lo64 at h ⊢
  split
  · rename_i hlo
    split
    · rw [toNat_toUInt64_of_shift hlo]
    · rename_i h'; simp only [hlo, h', ite_true, ite_false] at h; exact absurd h (UInt64.lt_irrefl _)
  · rename_i hlo; simp only [hlo, ite_false] at h; exact absurd h (UInt64.lt_irrefl _)

/-- At or above the clamped bound, the bound is at most `lo`. -/
theorem hi64_le_of_not_lt {lo hi : Nat} (h : ¬ lo64 lo hi < hi64 hi) : (hi64 hi).toNat ≤ lo := by
  unfold lo64 at h
  split at h
  · rename_i hlo
    split at h
    · rename_i h'; exact absurd h' h
    · rename_i h'
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h')
      rwa [toNat_toUInt64_of_shift hlo] at this
  · rename_i hlo
    have h1 := (hi64_le hi).2
    have h2 : ¬ lo < 2 ^ 63 := fun hlt => hlo (shift_of_lt hlt)
    omega

end RcoNatFast

/-- The construction of the instance `RcoNativeStep Nat` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepNat  : RcoNativeStep Nat where
  next i := i + 1
  measure xs i := xs.upper - i
  le_refl := Nat.le_refl
  lower_le_next := by
    intro xs i hlo _hhi
    exact Nat.le_trans hlo (Nat.le_succ i)
  measure_next_lt := by
    intro xs i hhi
    omega
  lt_next := by
    intro i j h
    omega
  next_le_of_lt := by
    intro i j h
    omega
  hasFast := true
  fastLower i upper := RcoNatFast.lo64 i upper
  fastUpper _ upper := RcoNatFast.hi64 upper
  ofFast _ j := RcoNatFast.maskNat j
  fastRest i upper := max i (RcoNatFast.hi64 upper).toNat
  fastDone _ upper := decide (upper >>> 63 = 0)
  fast_laws _ := by
    open RcoNatFast in
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i upper h
      have h1 := lo64_toNat_of_lt h
      have h2 := UInt64.lt_iff_toNat_lt.mp h
      have h3 := hi64_le upper
      show maskNat (lo64 i upper) = i
      rw [maskNat_eq (by omega), h1]
    · intro i upper j _ h
      have h2 := UInt64.lt_iff_toNat_lt.mp h
      have h3 := hi64_le upper
      show maskNat j < upper
      rw [maskNat_eq (by omega)]; omega
    · intro i upper j _ h h'
      have h2 := UInt64.lt_iff_toNat_lt.mp h
      have h2' := UInt64.lt_iff_toNat_lt.mp h'
      have h3 := hi64_le upper
      show maskNat (j + 1) = maskNat j + 1
      rw [maskNat_eq (by omega), maskNat_eq (by omega), UInt64.toNat_add_one_of_lt h]
    · intro i upper h
      have h1 := lo64_toNat_of_lt h
      have h2 := UInt64.lt_iff_toNat_lt.mp h
      have h3 := hi64_le upper
      have h4 : (hi64 upper - 1).toNat = (hi64 upper).toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      show max i (hi64 upper).toNat = maskNat (hi64 upper - 1) + 1
      rw [maskNat_eq (by omega), h4]; omega
    · intro i upper h
      have := hi64_le_of_not_lt h
      show max i (hi64 upper).toNat = i
      omega
    · intro i upper h
      have h1 : upper >>> 63 = 0 := by simpa using h
      have := hi64_of_shift h1
      show ¬ max i (hi64 upper).toNat < upper
      omega
    · intro lower i upper j hlo hj h
      have h0 : lo64 i upper < hi64 upper := UInt64.lt_of_le_of_lt hj h
      have h1 := lo64_toNat_of_lt h0
      have h2 := UInt64.lt_iff_toNat_lt.mp h
      have h3 := hi64_le upper
      have h4 := UInt64.le_iff_toNat_le.mp hj
      show lower ≤ maskNat j
      rw [maskNat_eq (by omega)]; omega

attribute [local instance] Internal.instRcoNativeStepNat

/-- The construction of the instance `RcoNativeStep Int` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepInt  : RcoNativeStep Int where
  next i := i + 1
  measure xs i := (xs.upper - i).toNat
  le_refl := by
    intro a
    exact Int.le_refl a
  lower_le_next := by
    intro xs i hlo _hhi
    omega
  measure_next_lt := by
    intro xs i hhi
    omega
  lt_next := by
    intro i j h
    omega
  next_le_of_lt := by
    intro i j h
    omega

attribute [local instance] Internal.instRcoNativeStepInt

/-- The construction of the instance `RcoNativeStep UInt64` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepUInt64  : RcoNativeStep UInt64 where
  next i := i + 1
  measure xs i := xs.upper.toNat - i.toNat
  le_refl := by
    intro a
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl a.toNat)
  lower_le_next := by
    intro xs i hlo hhi
    rw [UInt64.le_iff_toNat_le] at hlo ⊢
    rw [UInt64.toNat_add_one_of_lt hhi]
    omega
  measure_next_lt := by
    intro xs i hhi
    rw [UInt64.toNat_add_one_of_lt hhi]
    have hlt : i.toNat < xs.upper.toNat := UInt64.lt_iff_toNat_lt.mp hhi
    omega
  lt_next := by
    intro i j h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add_one_of_lt h]
    omega
  next_le_of_lt := by
    intro i j h
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add_one_of_lt h]
    exact UInt64.lt_iff_toNat_lt.mp h

attribute [local instance] Internal.instRcoNativeStepUInt64

/-- The construction of the instance `RcoNativeStep USize` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepUSize  : RcoNativeStep USize where
  next i := i + 1
  measure xs i := xs.upper.toNat - i.toNat
  le_refl := by
    intro a
    exact USize.le_iff_toNat_le.mpr (Nat.le_refl a.toNat)
  lower_le_next := by
    intro xs i hlo hhi
    rw [USize.le_iff_toNat_le] at hlo ⊢
    rw [USize.toNat_add_one_of_lt hhi]
    omega
  measure_next_lt := by
    intro xs i hhi
    rw [USize.toNat_add_one_of_lt hhi]
    have hlt : i.toNat < xs.upper.toNat := USize.lt_iff_toNat_lt.mp hhi
    omega
  lt_next := by
    intro i j h
    rw [USize.lt_iff_toNat_lt, USize.toNat_add_one_of_lt h]
    omega
  next_le_of_lt := by
    intro i j h
    rw [USize.le_iff_toNat_le, USize.toNat_add_one_of_lt h]
    exact USize.lt_iff_toNat_lt.mp h

attribute [local instance] Internal.instRcoNativeStepUSize

theorem int64_toInt_add_one_of_lt {i j : Int64} (h : i < j) : (i + 1).toInt = i.toInt + 1 := by
  have h1 : i.toInt < j.toInt := Int64.lt_iff_toInt_lt.mp h
  have h2 := Int64.toInt_lt j
  have h3 := Int64.le_toInt i
  rw [Int64.toInt_add, Int64.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The construction of the instance `RcoNativeStep Int64` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepInt64  : RcoNativeStep Int64 where
  next i := i + 1
  measure xs i := (xs.upper.toInt - i.toInt).toNat
  le_refl := by
    intro a
    exact Int64.le_iff_toInt_le.mpr (Int.le_refl a.toInt)
  lower_le_next := by
    intro xs i hlo hhi
    rw [Int64.le_iff_toInt_le] at hlo ⊢
    rw [int64_toInt_add_one_of_lt hhi]
    omega
  measure_next_lt := by
    intro xs i hhi
    rw [int64_toInt_add_one_of_lt hhi]
    have hlt : i.toInt < xs.upper.toInt := Int64.lt_iff_toInt_lt.mp hhi
    omega
  lt_next := by
    intro i j h
    rw [Int64.lt_iff_toInt_lt, int64_toInt_add_one_of_lt h]
    omega
  next_le_of_lt := by
    intro i j h
    rw [Int64.le_iff_toInt_le, int64_toInt_add_one_of_lt h]
    exact Int64.lt_iff_toInt_lt.mp h

attribute [local instance] Internal.instRcoNativeStepInt64

theorem int32_toInt_add_one_of_lt {i j : Int32} (h : i < j) : (i + 1).toInt = i.toInt + 1 := by
  have h1 : i.toInt < j.toInt := Int32.lt_iff_toInt_lt.mp h
  have h2 := Int32.toInt_lt j
  have h3 := Int32.le_toInt i
  rw [Int32.toInt_add, Int32.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The construction of the instance `RcoNativeStep Int32` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instRcoNativeStepInt32  : RcoNativeStep Int32 where
  next i := i + 1
  measure xs i := (xs.upper.toInt - i.toInt).toNat
  le_refl := by
    intro a
    exact Int32.le_iff_toInt_le.mpr (Int.le_refl a.toInt)
  lower_le_next := by
    intro xs i hlo hhi
    rw [Int32.le_iff_toInt_le] at hlo ⊢
    rw [int32_toInt_add_one_of_lt hhi]
    omega
  measure_next_lt := by
    intro xs i hhi
    rw [int32_toInt_add_one_of_lt hhi]
    have hlt : i.toInt < xs.upper.toInt := Int32.lt_iff_toInt_lt.mp hhi
    omega
  lt_next := by
    intro i j h
    rw [Int32.lt_iff_toInt_lt, int32_toInt_add_one_of_lt h]
    omega
  next_le_of_lt := by
    intro i j h
    rw [Int32.le_iff_toInt_le, int32_toInt_add_one_of_lt h]
    exact Int32.lt_iff_toInt_lt.mp h

attribute [local instance] Internal.instRcoNativeStepInt32

/-! ### The run-time body of the loop

`foldRcoNativeLoopImpl` runs the machine prefix of a range whose step has one
(`RcoNativeStep.hasFast`, the `Nat` instance), then `foldRcoNativeCore`; `foldRcoNativeLoop_eq_fast`
is the equation behind it. -/

section Fast

variable {α : Type u} {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]

theorem foldRcoNativeLoop_of_lt (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (acc : β) (f : (a : α) → a ∈ xs → β → β) (hhi : i < upper) :
    foldRcoNativeLoop xs upper hupper i hlo acc f =
      foldRcoNativeLoop xs upper hupper (RcoNativeStep.next i)
        (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) (f i ⟨hlo, hupper ▸ hhi⟩ acc) f := by
  rw [foldRcoNativeLoop]; simp only [hhi, ↓reduceDIte]

theorem foldRcoNativeLoop_of_not_lt (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (acc : β) (f : (a : α) → a ∈ xs → β → β) (hhi : ¬ i < upper) :
    foldRcoNativeLoop xs upper hupper i hlo acc f = acc := by
  rw [foldRcoNativeLoop]; simp only [hhi, ↓reduceDIte]

theorem foldRcoNativeLoop_congr (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) {i i' : α}
    (h : i = i') (hlo : xs.lower ≤ i) (hlo' : xs.lower ≤ i') (acc : β)
    (f : (a : α) → a ∈ xs → β → β) :
    foldRcoNativeLoop xs upper hupper i hlo acc f = foldRcoNativeLoop xs upper hupper i' hlo' acc f := by
  subst h; rfl

/-- The body of the machine prefix: the body of the loop at the element `ofFast i j`. -/
@[always_inline, inline] def rcoNativeFastBody (hfast : RcoNativeStep.hasFast α = true)
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α) (hlo : xs.lower ≤ i)
    (f : (a : α) → a ∈ xs → β → β) (j : UInt64)
    (hj : j ∈ (⟨RcoNativeStep.fastLower i upper, RcoNativeStep.fastUpper i upper⟩ : Std.Rco UInt64))
    (acc : β) : β :=
  f (RcoNativeStep.ofFast i j)
    ⟨(RcoNativeStep.fast_laws hfast).le_ofFast _ i upper j hlo (Std.Rco.mem_iff.mp hj).1
        (Std.Rco.mem_iff.mp hj).2,
      hupper ▸ (RcoNativeStep.fast_laws hfast).ofFast_lt i upper j (Std.Rco.mem_iff.mp hj).1
        (Std.Rco.mem_iff.mp hj).2⟩ acc

omit [DecidableLT α] in
theorem lower_le_fastRest (hfast : RcoNativeStep.hasFast α = true)
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α) (hlo : xs.lower ≤ i) :
    xs.lower ≤ RcoNativeStep.fastRest i upper := by
  have L := RcoNativeStep.fast_laws hfast
  by_cases h : RcoNativeStep.fastLower i upper < RcoNativeStep.fastUpper i upper
  · rw [L.fastRest_of_lt i upper h]
    have hle : RcoNativeStep.fastLower i upper ≤ RcoNativeStep.fastUpper i upper - 1 := by
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp; omega
    have hlt : RcoNativeStep.fastUpper i upper - 1 < RcoNativeStep.fastUpper i upper := by
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp; omega
    exact RcoNativeStep.lower_le_next (L.le_ofFast _ i upper _ hlo hle hlt)
      (hupper ▸ L.ofFast_lt i upper _ hle hlt)
  · rw [L.fastRest_of_not_lt i upper h]; exact hlo

theorem foldRcoNativeLoop_fast_aux (hfast : RcoNativeStep.hasFast α = true)
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α) (hlo : xs.lower ≤ i)
    (f : (a : α) → a ∈ xs → β → β) (j : UInt64)
    (hj : RcoNativeStep.fastLower i upper ≤ j) (hjlt : j < RcoNativeStep.fastUpper i upper) (acc : β)
    (hlo' : xs.lower ≤ RcoNativeStep.ofFast i j) :
    foldRcoNativeLoop xs upper hupper (RcoNativeStep.ofFast i j) hlo' acc f =
      foldRcoNativeLoop xs upper hupper (RcoNativeStep.fastRest i upper)
        (lower_le_fastRest hfast xs upper hupper i hlo)
        (foldRcoNativeLoop
          (⟨RcoNativeStep.fastLower i upper, RcoNativeStep.fastUpper i upper⟩ : Std.Rco UInt64)
          (RcoNativeStep.fastUpper i upper) rfl j hj acc
          (rcoNativeFastBody hfast xs upper hupper i hlo f)) f := by
  have L := RcoNativeStep.fast_laws hfast
  have hlt := L.ofFast_lt i upper j hj hjlt
  have hjlt' := UInt64.lt_iff_toNat_lt.mp hjlt
  rw [foldRcoNativeLoop_of_lt xs upper hupper _ hlo' acc f hlt,
    foldRcoNativeLoop_of_lt (⟨_, _⟩ : Std.Rco UInt64) _ rfl j hj acc _ hjlt]
  by_cases hnext : j + 1 < RcoNativeStep.fastUpper i upper
  · have e := L.ofFast_succ i upper j hj hjlt hnext
    have hj1 : RcoNativeStep.fastLower i upper ≤ j + 1 := by
      have := UInt64.le_iff_toNat_le.mp hj
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add_one_of_lt hjlt]; omega
    rw [foldRcoNativeLoop_congr xs upper hupper e.symm _
      (L.le_ofFast _ i upper _ hlo hj1 hnext)]
    exact foldRcoNativeLoop_fast_aux hfast xs upper hupper i hlo f (j + 1) hj1 hnext _ _
  · rw [foldRcoNativeLoop_of_not_lt (⟨_, _⟩ : Std.Rco UInt64) _ rfl (RcoNativeStep.next j) _ _ _ hnext]
    have hfu : RcoNativeStep.fastUpper i upper - 1 = j := by
      have h1 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnext)
      rw [UInt64.toNat_add_one_of_lt hjlt] at h1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp; omega
    have e : RcoNativeStep.fastRest i upper = RcoNativeStep.next (RcoNativeStep.ofFast i j) := by
      rw [L.fastRest_of_lt i upper (UInt64.lt_of_le_of_lt hj hjlt), hfu]
    exact foldRcoNativeLoop_congr xs upper hupper e.symm _ _ _ f
termination_by (RcoNativeStep.fastUpper i upper).toNat - j.toNat
decreasing_by
  rw [UInt64.toNat_add_one_of_lt hjlt]; omega

/-- A loop whose step has a machine prefix is the machine loop followed by the loop from
`fastRest`. -/
theorem foldRcoNativeLoop_eq_fast (hfast : RcoNativeStep.hasFast α = true)
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α) (hlo : xs.lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ xs → β → β) :
    foldRcoNativeLoop xs upper hupper i hlo acc f =
      foldRcoNativeLoop xs upper hupper (RcoNativeStep.fastRest i upper)
        (lower_le_fastRest hfast xs upper hupper i hlo)
        (foldRcoNativeLoop
          (⟨RcoNativeStep.fastLower i upper, RcoNativeStep.fastUpper i upper⟩ : Std.Rco UInt64)
          (RcoNativeStep.fastUpper i upper) rfl (RcoNativeStep.fastLower i upper)
          (RcoNativeStep.le_refl _) acc
          (rcoNativeFastBody hfast xs upper hupper i hlo f)) f := by
  have L := RcoNativeStep.fast_laws hfast
  by_cases h : RcoNativeStep.fastLower i upper < RcoNativeStep.fastUpper i upper
  · have e := L.ofFast_lower i upper h
    rw [foldRcoNativeLoop_congr xs upper hupper e.symm hlo (e.symm ▸ hlo)]
    exact foldRcoNativeLoop_fast_aux hfast xs upper hupper i hlo f _ _ h acc _
  · rw [foldRcoNativeLoop_of_not_lt (⟨_, _⟩ : Std.Rco UInt64) _ rfl _ _ _ _ h]
    exact foldRcoNativeLoop_congr xs upper hupper (L.fastRest_of_not_lt i upper h).symm _ _ _ f

/-- The run-time body of `foldRcoNativeLoop`: no range object (`foldRcoNativeCore` on the bounds of
`xs`), and for a step with a machine prefix (`Nat`) the prefix on a `UInt64` counter first. -/
@[always_inline, inline] def foldRcoNativeLoopImpl
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (acc : β)
    (f : (a : α) → a ∈ xs → β → β) : β :=
  if hfast : RcoNativeStep.hasFast α = true then
    let acc := foldRcoNativeCore (RcoNativeStep.fastLower i upper) (RcoNativeStep.fastUpper i upper)
      (RcoNativeStep.fastLower i upper) (RcoNativeStep.le_refl _) acc
      (rcoNativeFastBody hfast xs upper hupper i hlo f)
    if RcoNativeStep.fastDone i upper = true then acc
    else
      foldRcoNativeCore xs.lower upper (RcoNativeStep.fastRest i upper)
        (lower_le_fastRest hfast xs upper hupper i hlo) acc
        (fun a h acc => f a (by cases hupper; exact h) acc)
  else
    foldRcoNativeCore xs.lower upper i hlo acc (fun a h acc => f a (by cases hupper; exact h) acc)

end Fast

/-- Compiled code runs `foldRcoNativeLoopImpl`. -/
@[csimp] theorem foldRcoNativeLoop_eq_impl : @foldRcoNativeLoop = @foldRcoNativeLoopImpl := by
  funext α β _ _ _ _ xs upper hupper i hlo acc f
  cases hupper
  unfold foldRcoNativeLoopImpl
  split
  · rename_i hfast
    rw [foldRcoNativeLoop_eq_fast hfast, foldRcoNativeCore_eq]
    split
    · rename_i hd
      exact foldRcoNativeLoop_of_not_lt xs xs.upper rfl _ _ _ f
        ((RcoNativeStep.fast_laws hfast).not_lt_of_fastDone i xs.upper hd)
    · exact (foldRcoNativeCore_eq xs.lower xs.upper _ _ _ f).symm
  · exact (foldRcoNativeCore_eq xs.lower xs.upper i hlo acc f).symm

/-- The construction of the instance `FoldEntries (Std.Rco α) α inferInstance` (declared in
`Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible] def Internal.instFoldEntriesRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] : FoldEntries (Std.Rco α) α inferInstance where
  entries := rcoNativeEntries

attribute [local instance] Internal.instFoldEntriesRcoNative

/-- The construction of the instance `Fold (Std.Rco α)` (declared in `Loop/Range/Rco.lean`). -/
@[always_inline, inline, instance_reducible] def Internal.instFoldRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] : Fold (Std.Rco α) where
  fold xs init f :=
    foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

attribute [local instance] Internal.instFoldRcoNative

instance (priority := low) instLawfulFoldRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] [LawfulRcoNativeStep α] :
    LawfulFold (Std.Rco α) α inferInstance where
  mem_entries {xs} {a} h := by
    exact LawfulRcoNativeStep.mem_entries h
  entries_nodup xs := by
    exact LawfulRcoNativeStep.entries_nodup xs
  fold_eq_foldl xs init f := by
    change foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f =
      (rcoNativeEntries xs).foldl (fun acc a => f a.1 a.2 acc) init
    exact foldRcoNativeLoop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

section Lawful

variable {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

theorem rcoNativeEntriesFrom_ge (xs : Std.Rco α)
    (i : α) (hlo : xs.lower ≤ i) {a : {a : α // a ∈ xs}}
    (ha : a ∈ rcoNativeEntriesFrom xs i hlo) : i ≤ a.1 := by
  unfold rcoNativeEntriesFrom at ha
  split at ha
  · rename_i hhi
    simp only [List.mem_cons] at ha
    rcases ha with hhead | htail
    · subst hhead
      exact Std.le_refl i
    · exact Std.le_trans (Std.le_of_lt (RcoNativeStep.lt_next hhi))
        (rcoNativeEntriesFrom_ge xs (RcoNativeStep.next i)
          (RcoNativeStep.lower_le_next hlo hhi) htail)
  · cases ha
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem rcoNativeEntriesFrom_nodup (xs : Std.Rco α)
    (i : α) (hlo : xs.lower ≤ i) :
    (rcoNativeEntriesFrom xs i hlo).Nodup := by
  unfold rcoNativeEntriesFrom
  split
  · rename_i hhi
    rw [List.nodup_cons]
    constructor
    · intro hmem
      exact Std.not_le.mpr (RcoNativeStep.lt_next hhi)
        (rcoNativeEntriesFrom_ge xs (RcoNativeStep.next i)
          (RcoNativeStep.lower_le_next hlo hhi) hmem)
    · exact rcoNativeEntriesFrom_nodup xs (RcoNativeStep.next i)
        (RcoNativeStep.lower_le_next hlo hhi)
  · exact List.nodup_nil
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem rcoNativeEntriesFrom_mem (xs : Std.Rco α)
    (i : α) (hlo : xs.lower ≤ i) {j : α}
    (hij : i ≤ j) (hjhi : j < xs.upper) :
    ⟨j, by exact ⟨Std.le_trans hlo hij, hjhi⟩⟩ ∈ rcoNativeEntriesFrom xs i hlo := by
  unfold rcoNativeEntriesFrom
  split
  · rename_i hhi
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [List.mem_cons]
      right
      exact rcoNativeEntriesFrom_mem xs (RcoNativeStep.next i)
        (RcoNativeStep.lower_le_next hlo hhi)
        (RcoNativeStep.next_le_of_lt (Std.lt_of_le_of_ne hij (Ne.symm hji))) hjhi
  · rename_i hhi
    exact absurd (Std.lt_of_le_of_lt hij hjhi) hhi
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

/-- Every linearly ordered `RcoNativeStep` type is lawful: `Nat`, `Int`, `UInt64`, `USize`, `Int64` and
`Int32`. -/
instance instLawfulRcoNativeStep : LawfulRcoNativeStep α where
  mem_entries {xs} {a} h := by
    rw [Std.Rco.mem_iff] at h
    simpa [rcoNativeEntries] using
      rcoNativeEntriesFrom_mem xs xs.lower (RcoNativeStep.le_refl xs.lower) h.1 h.2
  entries_nodup xs :=
    rcoNativeEntriesFrom_nodup xs xs.lower (RcoNativeStep.le_refl xs.lower)

end Lawful

theorem rcoNativeEntriesFrom_nat_map_val (xs : Std.Rco Nat)
    (i : Nat) (hlo : xs.lower ≤ i) :
    (rcoNativeEntriesFrom xs i hlo).map Subtype.val = List.range' i (xs.upper - i) := by
  unfold rcoNativeEntriesFrom
  split
  · rename_i hhi
    change i :: (rcoNativeEntriesFrom xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi)).map Subtype.val =
      List.range' i (xs.upper - i)
    rw [rcoNativeEntriesFrom_nat_map_val xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi)]
    have hsub : xs.upper - i = (xs.upper - (i + 1)) + 1 := by omega
    rw [hsub]
    simp [List.range'_succ]
  · rename_i hhi
    have hsub : xs.upper - i = 0 := by omega
    simp [hsub]
termination_by xs.upper - i
decreasing_by omega

theorem rcoNativeEntries_nat_map_val (xs : Std.Rco Nat) :
    (rcoNativeEntries xs).map Subtype.val = List.range' xs.lower (xs.upper - xs.lower) := by
  exact rcoNativeEntriesFrom_nat_map_val xs xs.lower (RcoNativeStep.le_refl xs.lower)


/-- The enumeration of a `USize` range from `i` has the positions `i.toNat, …, xs.upper.toNat - 1`.
The analogue of `rcoNativeEntriesFrom_nat_map_val`. -/
theorem rcoNativeEntriesFrom_usize_map_toNat (xs : Std.Rco USize) (i : USize)
    (hlo : xs.lower ≤ i) :
    (rcoNativeEntriesFrom xs i hlo).map (fun a => a.1.toNat) =
      List.range' i.toNat (xs.upper.toNat - i.toNat) := by
  unfold rcoNativeEntriesFrom
  split
  · rename_i hhi
    have h1 := USize.toNat_add_one_of_lt hhi
    have h2 := USize.lt_iff_toNat_lt.mp hhi
    change i.toNat ::
        (rcoNativeEntriesFrom xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi)).map
          (fun a => a.1.toNat) = _
    rw [rcoNativeEntriesFrom_usize_map_toNat xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi), h1]
    have hsub : xs.upper.toNat - i.toNat = (xs.upper.toNat - (i.toNat + 1)) + 1 := by omega
    rw [hsub]
    simp [List.range'_succ]
  · rename_i hhi
    have hsub : xs.upper.toNat - i.toNat = 0 := by
      have : ¬ i.toNat < xs.upper.toNat := fun hh => hhi (USize.lt_iff_toNat_lt.mpr hh)
      omega
    simp [hsub]
termination_by xs.upper.toNat - i.toNat
decreasing_by
  have h1 := USize.toNat_add_one_of_lt (by assumption : i < xs.upper)
  have := USize.lt_iff_toNat_lt.mp (by assumption : i < xs.upper)
  rw [h1]
  omega

/-! ### A loop over a `USize` range, and the slot of a fold -/

section RangeLoop

variable {σ : Type _}

/-- The position `start + t` of a range `start ≤ k < stop` with `n = stop - start` entries, as a `USize`,
is below `stop`. -/
theorem toUSize_add_lt (start stop : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) {t : Nat}
    (ht : t < n) : (start.toNat + t).toUSize < stop := by
  have := stop.toNat_lt_size
  apply USize.lt_iff_toNat_lt.mpr
  rw [USize.toNat_toUSize_of_lt _ (by omega)]
  omega

/-- The step at the position `j` of the range below `stop`, and nothing from `stop` on. -/
private def guardedStep (stop : USize) (step : (k : USize) → k < stop → σ → σ) (j : Nat) (s : σ) : σ :=
  if h : j < stop.toNat then
    step j.toUSize (USize.lt_iff_toNat_lt.mpr (by
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans h stop.toNat_lt_size)]; exact h)) s
  else s

/-- A step does not depend on how its position is written. -/
private theorem step_congr {stop : USize} (step : (k : USize) → k < stop → σ → σ) {a b : USize}
    (e : a = b) (ha : a < stop) (hb : b < stop) (s : σ) : step a ha s = step b hb s := by
  subst e; rfl

/-- The loop from `k` is `done` of the fold of the guarded steps at `k, k + 1, …, stop - 1`; the state
carries the invariant `P k`, which a step keeps (`hP`). -/
private theorem rangeLoop_eq_foldl_guarded {β : Type _} (stop : USize) (P : USize → σ → Prop)
    (done : σ → β) (loop : (k : USize) → (s : σ) → P k s → β) (step : (k : USize) → k < stop → σ → σ)
    (hP : ∀ (k : USize) (hk : k < stop) (s : σ), P k s → P (k + 1) (step k hk s))
    (hloop : ∀ (k : USize) (s : σ) (h : P k s),
      loop k s h = if hk : k < stop then loop (k + 1) (step k hk s) (hP k hk s h) else done s)
    (k : USize) (s : σ) (h : P k s) :
    loop k s h =
      done (Fin.foldl (stop.toNat - k.toNat) (fun s t => guardedStep stop step (k.toNat + t.1) s) s) := by
  rw [hloop]
  by_cases hk : k < stop
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have h1 := USize.toNat_add_one_of_lt hk
    simp only [hk, ↓reduceDIte]
    rw [rangeLoop_eq_foldl_guarded stop P done loop step hP hloop (k + 1), h1]
    obtain ⟨m, hm⟩ : ∃ m, stop.toNat - k.toNat = m + 1 := ⟨stop.toNat - k.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show stop.toNat - (k.toNat + 1) = m by omega]
    congr 2
    · funext s t
      simp only [Fin.val_succ, show k.toNat + 1 + t.1 = k.toNat + (t.1 + 1) by omega]
    · simp only [guardedStep, Fin.val_zero, Nat.add_zero, hk', ↓reduceDIte]
      exact step_congr step (by rw [Nat.toUSize_eq]; exact USize.ofNat_toNat.symm) _ _ s
  · have : ¬ k.toNat < stop.toNat := fun h => hk (USize.lt_iff_toNat_lt.mpr h)
    simp only [hk, ↓reduceDIte, show stop.toNat - k.toNat = 0 by omega, Fin.foldl_zero]
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- **A range loop whose state carries a proof is a fold.** A loop over `start ≤ k < stop` with the `USize`
test of the kernels, whose state `s` comes with a proof of `P k s` tied to the counter (as
`hout : size out = k.toNat + 1` of a loop that pushes at `k + 1`), given by its unfolding equation `hloop`,
is `done` of the `Fin.foldl` of its steps at `start + t` for the `n = stop - start` positions `t < n`. The
step does not see the proof; it keeps the invariant (`hP`), and `done` is what the loop returns of its last
state (the projection to `out` when the state is a tuple). -/
theorem rangeLoop_eq_foldl_dep {β : Type _} (stop : USize) (P : USize → σ → Prop) (done : σ → β)
    (loop : (k : USize) → (s : σ) → P k s → β) (step : (k : USize) → k < stop → σ → σ)
    (hP : ∀ (k : USize) (hk : k < stop) (s : σ), P k s → P (k + 1) (step k hk s))
    (hloop : ∀ (k : USize) (s : σ) (h : P k s),
      loop k s h = if hk : k < stop then loop (k + 1) (step k hk s) (hP k hk s h) else done s)
    (start : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) (s : σ) (h : P start s) :
    loop start s h =
      done (Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize (toUSize_add_lt start stop hn t.2) s) s) := by
  rw [rangeLoop_eq_foldl_guarded stop P done loop step hP hloop start s h, hn]
  congr 2
  funext s t
  have := toUSize_add_lt start stop hn t.2
  have := stop.toNat_lt_size
  have h : start.toNat + t.1 < stop.toNat := by omega
  simp only [guardedStep, h, ↓reduceDIte]

/-- **A range loop is a fold.** A loop over `start ≤ k < stop` with the `USize` test of the kernels,
given by its unfolding equation `hloop` (the step may use the proof of `k < stop`), is the `Fin.foldl`
of its steps at `start + t` for the `n = stop - start` positions `t < n` (`n` is `0` when
`stop ≤ start`). `rangeLoop_eq_foldl_dep` with no proof in the state. -/
theorem rangeLoop_eq_foldl (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ (k : USize) (s : σ), loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (start : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) (s : σ) :
    loop start s =
      Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize (toUSize_add_lt start stop hn t.2) s) s :=
  rangeLoop_eq_foldl_dep stop (fun _ _ => True) id (fun k s _ => loop k s) step (fun _ _ _ _ => trivial)
    (fun k s _ => hloop k s) start hn s trivial

end RangeLoop

/-! ### The scatter lemma -/

section Scatter

variable {σ : Type _} {α : Type _} {P : Type _} [DecidableEq P] {n : Nat}

/-- **The scatter lemma.** A loop over the entries `k < n` of an index table, which changes the slot
`idx k` at the entry `k` (`hstep`), has as observation of the slot `p` the fold of the conditional
updates `g k` over the entries in order, started at the observation of the start state. -/
theorem scatter_obs_eq_foldl
    (hn : n < USize.size) (loop : USize → σ → σ) (step : (k : USize) → k.toNat < n → σ → σ)
    (obs : P → σ → α) (idx : Fin n → P) (g : Fin n → α → α)
    (hloop : ∀ (k : USize) (s : σ),
      loop k s = if hk : k.toNat < n then loop (k + 1) (step k hk s) else s)
    (hstep : ∀ (k : USize) (hk : k.toNat < n) (s : σ) (p : P),
      obs p (step k hk s) = if idx ⟨k.toNat, hk⟩ = p then g ⟨k.toNat, hk⟩ (obs p s) else obs p s)
    (s : σ) (p : P) :
    obs p (loop 0 s) =
      Fin.foldl n (fun acc k => if idx k = p then g k acc else acc) (obs p s) := by
  have hN : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt n hn
  have hlt : ∀ k : USize, k < n.toUSize → k.toNat < n := fun k hk =>
    hN ▸ USize.lt_iff_toNat_lt.mp hk
  have hloop' : ∀ (k : USize) (s : σ),
      loop k s = if hk : k < n.toUSize then loop (k + 1) (step k (hlt k hk) s) else s := by
    intro k s
    rw [hloop k s]
    have hiff : k < n.toUSize ↔ k.toNat < n := by rw [USize.lt_iff_toNat_lt, hN]
    by_cases hk : k.toNat < n
    · simp only [hk, hiff.mpr hk, ↓reduceDIte]
    · simp only [hk, mt hiff.mp hk, ↓reduceDIte]
  rw [rangeLoop_eq_foldl n.toUSize loop (fun k hk s => step k (hlt k hk) s)
    hloop' 0 (by rw [hN, USize.toNat_zero, Nat.sub_zero]) s]
  refine Fin.obs_foldl_eq_foldl _ (obs p) idx g p (fun t s => ?_) s
  have ek : (⟨((0 : USize).toNat + t.1).toUSize.toNat, hlt _
      (toUSize_add_lt 0 n.toUSize
        (by rw [hN, USize.toNat_zero, Nat.sub_zero]) t.2)⟩ : Fin n) = t :=
    Fin.ext (by
      simp only [USize.toNat_zero, Nat.zero_add]
      exact USize.toNat_toUSize_of_lt _ (by omega))
  rw [hstep, ek]

end Scatter

end NumLean
