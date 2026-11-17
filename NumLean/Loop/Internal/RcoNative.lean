module

public import NumLean.Loop.Range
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
  `start, start + 1, …, stop - 1`.
* `obs_foldl_eq_foldl`: if every step of a `Fin.foldl` changes one slot, the observation of the slot `q`
  after the fold is the fold of the conditional updates of the slot.
* `scatter_obs_eq_foldl`: the two in a row, the specification of every scatter kernel (a loop over the
  entries `k < n` of an index table that changes the slot `idx k`), with `foldl_write_of_eq`,
  `foldl_write_of_forall_ne`, `foldl_update_of_eq` and `foldl_update_of_forall_ne`, the folds of the
  conditional updates at a slot that the table hits once or never.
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

@[always_inline, inline, default_instance low] instance instFoldEntriesRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    FoldEntries (Std.Rco α) α inferInstance where
  entries := rcoNativeEntries

@[always_inline, inline, default_instance low] instance instFoldRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    Fold (Std.Rco α) where
  fold xs init f :=
    foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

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

@[always_inline, inline] instance instRcoNativeStepNat : RcoNativeStep Nat where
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

@[always_inline, inline] instance instRcoNativeStepInt : RcoNativeStep Int where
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

@[always_inline, inline] instance instRcoNativeStepUInt64 : RcoNativeStep UInt64 where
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

@[always_inline, inline] instance instRcoNativeStepUSize : RcoNativeStep USize where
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

theorem int64_toInt_add_one_of_lt {i j : Int64} (h : i < j) : (i + 1).toInt = i.toInt + 1 := by
  have h1 : i.toInt < j.toInt := Int64.lt_iff_toInt_lt.mp h
  have h2 := Int64.toInt_lt j
  have h3 := Int64.le_toInt i
  rw [Int64.toInt_add, Int64.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[always_inline, inline] instance instRcoNativeStepInt64 : RcoNativeStep Int64 where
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

theorem int32_toInt_add_one_of_lt {i j : Int32} (h : i < j) : (i + 1).toInt = i.toInt + 1 := by
  have h1 : i.toInt < j.toInt := Int32.lt_iff_toInt_lt.mp h
  have h2 := Int32.toInt_lt j
  have h3 := Int32.le_toInt i
  rw [Int32.toInt_add, Int32.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[always_inline, inline] instance instRcoNativeStepInt32 : RcoNativeStep Int32 where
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

/-- The loop from `k` is the fold of the guarded steps at `k, k + 1, …, stop - 1`. -/
private theorem rangeLoop_eq_foldl_guarded (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ (k : USize) (s : σ), loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (k : USize) (s : σ) :
    loop k s =
      Fin.foldl (stop.toNat - k.toNat) (fun s t => guardedStep stop step (k.toNat + t.1) s) s := by
  rw [hloop]
  by_cases hk : k < stop
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have h1 := USize.toNat_add_one_of_lt hk
    simp only [hk, ↓reduceDIte]
    rw [rangeLoop_eq_foldl_guarded stop loop step hloop (k + 1), h1]
    obtain ⟨m, hm⟩ : ∃ m, stop.toNat - k.toNat = m + 1 := ⟨stop.toNat - k.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show stop.toNat - (k.toNat + 1) = m by omega]
    congr 1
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

/-- **A range loop is a fold.** A loop over `start ≤ k < stop` with the `USize` test of the kernels,
given by its unfolding equation `hloop` (the step may use the proof of `k < stop`), is the `Fin.foldl`
of its steps at `start + t` for the `n = stop - start` positions `t < n` (`n` is `0` when
`stop ≤ start`). -/
theorem rangeLoop_eq_foldl (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ (k : USize) (s : σ), loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (start : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) (s : σ) :
    loop start s =
      Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize (toUSize_add_lt start stop hn t.2) s) s := by
  rw [rangeLoop_eq_foldl_guarded stop loop step hloop start, hn]
  congr 1
  funext s t
  have := toUSize_add_lt start stop hn t.2
  have := stop.toNat_lt_size
  have h : start.toNat + t.1 < stop.toNat := by omega
  simp only [guardedStep, h, ↓reduceDIte]

end RangeLoop

/-! ### The observation of one slot -/

section Slot

variable {σ α P : Type _} [DecidableEq P]

/-- **The slot lemma.** If the step `k` changes the observation of the slot `q` by `g k` when it writes to
`q` (`idx k = q`) and leaves it alone otherwise, the observation of the slot `q` after the `Fin.foldl` of
the steps is the `Fin.foldl` of the conditional updates, from the observation of the start state. -/
theorem obs_foldl_eq_foldl {n : Nat} (step : Fin n → σ → σ) (obs : σ → α) (idx : Fin n → P)
    (g : Fin n → α → α) (q : P)
    (hstep : ∀ (k : Fin n) (s : σ), obs (step k s) = if idx k = q then g k (obs s) else obs s)
    (s : σ) :
    obs (Fin.foldl n (fun s k => step k s) s) =
      Fin.foldl n (fun acc k => if idx k = q then g k acc else acc) (obs s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, hstep,
      ih (fun k => step k.castSucc) (fun k => idx k.castSucc) (fun k => g k.castSucc)
        (fun k s => hstep k.castSucc s)]

end Slot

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
  refine obs_foldl_eq_foldl _ (obs p) idx g p (fun t s => ?_) s
  have ek : (⟨((0 : USize).toNat + t.1).toUSize.toNat, hlt _
      (toUSize_add_lt 0 n.toUSize
        (by rw [hN, USize.toNat_zero, Nat.sub_zero]) t.2)⟩ : Fin n) = t :=
    Fin.ext (by
      simp only [USize.toNat_zero, Nat.zero_add]
      exact USize.toNat_toUSize_of_lt _ (by omega))
  rw [hstep, ek]

end Scatter

section Writes

variable {α : Type _} {P : Type _} [DecidableEq P] {n : Nat}

private theorem foldl_write_list_of_forall_ne (idx : Fin n → P) (w : Fin n → α) (p : P)
    (l : List (Fin n)) (x : α) (hne : ∀ k ∈ l, idx k ≠ p) :
    l.foldl (fun acc j => if idx j = p then w j else acc) x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hne a List.mem_cons_self, ite_false]
    exact ih x fun k hk => hne k (List.mem_cons_of_mem a hk)

/-- A write at the position `p`: when the table hits `p` at the entry `k` and nowhere else, the fold of
the writes `g k _ = w k` is `w k`. -/
theorem foldl_write_of_eq (idx : Fin n → P) (w : Fin n → α) (p : P) (x : α) (k : Fin n)
    (hinj : Function.Injective idx) (hk : idx k = p) :
    Fin.foldl n (fun acc j => if idx j = p then w j else acc) x = w k := by
  have key : ∀ (l : List (Fin n)) (x : α), k ∈ l →
      l.foldl (fun acc j => if idx j = p then w j else acc) x = w k := by
    intro l
    induction l with
    | nil => intro x h; simp at h
    | cons a t ih =>
      intro x h
      by_cases hkt : k ∈ t
      · simpa only [List.foldl_cons] using ih _ hkt
      · have hka : a = k := by
          rcases List.mem_cons.1 h with h | h
          · exact h.symm
          · exact absurd h hkt
        subst hka
        simp only [List.foldl_cons, hk, ite_true]
        exact foldl_write_list_of_forall_ne idx w p t _ fun j hj hjp =>
          hkt (hinj (hjp.trans hk.symm) ▸ hj)
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x (List.mem_finRange k)

/-- A position that the table never hits keeps its start value. -/
theorem foldl_write_of_forall_ne (idx : Fin n → P) (w : Fin n → α) (p : P) (x : α)
    (hne : ∀ k : Fin n, idx k ≠ p) :
    Fin.foldl n (fun acc j => if idx j = p then w j else acc) x = x := by
  rw [Fin.foldl_eq_finRange_foldl]
  exact foldl_write_list_of_forall_ne idx w p _ x fun k _ => hne k

/-- A position that the table never hits keeps its start value, for any update `g`. -/
theorem foldl_update_of_forall_ne (idx : Fin n → P) (g : Fin n → α → α) (p : P) (x : α)
    (hne : ∀ k : Fin n, idx k ≠ p) :
    Fin.foldl n (fun acc j => if idx j = p then g j acc else acc) x = x := by
  have key : ∀ (l : List (Fin n)) (x : α),
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons a t ih => intro x; simp only [List.foldl_cons, hne a, ite_false]; exact ih x
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x

/-- An update at the position `p`: when the table hits `p` at the entry `k` and nowhere else, the fold of the
conditional updates `g` is `g k` applied to the start value. -/
theorem foldl_update_of_eq (idx : Fin n → P) (g : Fin n → α → α) (p : P) (x : α) (k : Fin n)
    (hinj : Function.Injective idx) (hk : idx k = p) :
    Fin.foldl n (fun acc j => if idx j = p then g j acc else acc) x = g k x := by
  have none : ∀ (l : List (Fin n)) (x : α), k ∉ l →
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = x := by
    intro l
    induction l with
    | nil => intro x _; rfl
    | cons a t ih =>
      intro x h
      have hne : idx a ≠ p := fun h' => h (List.mem_cons.2 (Or.inl (hinj (h'.trans hk.symm)).symm))
      simp only [List.foldl_cons, hne, ite_false]
      exact ih x fun h' => h (List.mem_cons_of_mem a h')
  have key : ∀ (l : List (Fin n)) (x : α), l.Nodup → k ∈ l →
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = g k x := by
    intro l
    induction l with
    | nil => intro x _ h; simp at h
    | cons a t ih =>
      intro x hnd h
      by_cases hkt : k ∈ t
      · have hak : a ≠ k := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hkt)
        have hne : idx a ≠ p := fun h' => hak (hinj (h'.trans hk.symm))
        simp only [List.foldl_cons, hne, ite_false]
        exact ih x (List.nodup_cons.1 hnd).2 hkt
      · have hka : a = k := by
          rcases List.mem_cons.1 h with h | h
          · exact h.symm
          · exact absurd h hkt
        subst hka
        simp only [List.foldl_cons, hk, ite_true]
        exact none t _ hkt
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x (List.nodup_finRange n) (List.mem_finRange k)

end Writes

end NumLean
