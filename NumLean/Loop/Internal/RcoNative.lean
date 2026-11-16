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
enumeration lemmas for `Nat`. It serves `RcoNativeStep` in `NumLean/Loop/Range.lean`.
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

end NumLean
