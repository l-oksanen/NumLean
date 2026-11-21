module

public import NumLean.Kernel.Ring.ReduceBound
public import NumLean.Rounding.Internal.IEEE.ExactOps
public import NumLean.Rounding.ScalarLemmas

/-!
# Adding a zero is exact: IEEE floats and exact models

`AddZeroExact R` (`Ring/ReduceBound.lean`) for

* every `IEEEBinary` scalar (`Internal.addZeroExact_of_ieeeBinary`): the model's addition returns the other
  operand when one is a zero, and a zero for two zeros;
* every scalar with `unitRoundoff R = 0` (`Internal.addZeroExact_of_unitRoundoff_eq_zero`): the addition is
  exact.
-/

@[expose] public section

namespace NumLean.KernelLang.Internal

open Float.Model NumLean.IEEEBinary

/-- A finite unpacked float is not zero. -/
theorem toReal_finite_ne_zero (s : UnpackedFloat.Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    (UnpackedFloat.finite s m e hm).toReal ≠ 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (2 : ℝ) ^ e ≠ 0 := zpow_ne_zero _ (by norm_num)
  cases s <;> simp [UnpackedFloat.toReal, UnpackedFloat.Sign.toReal, hm', h2]

/-- **Adding a zero is exact on IEEE floats.** -/
theorem addZeroExact_of_ieeeBinary {F : Type} [ROps F] [IEEEBinary F] : AddZeroExact F := by
  intro a b h
  rw [isFinite_iff, unpack_add] at h
  rw [toReal_def, toReal_def, toReal_def, unpack_add]
  cases ha : unpack a with
  | notANumber =>
    rw [ha] at h
    simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | infinity s =>
    rw [ha] at h
    cases hb : unpack b with
    | infinity s' =>
      rw [hb] at h
      simp only [UnpackedFloat.add] at h
      split at h <;> simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | _ =>
      rw [hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s =>
    cases hb : unpack b with
    | notANumber =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | infinity s' =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | zero s' =>
      simp only [UnpackedFloat.add]
      split <;> simp [UnpackedFloat.toReal]
    | finite s' m e hm =>
      simp only [UnpackedFloat.add]
      rw [IEEEBinary.unpack_pack_resign hb s']
      exact ⟨fun _ => rfl, fun h0 => absurd h0 (toReal_finite_ne_zero s' m e hm)⟩
  | finite s m e hm =>
    cases hb : unpack b with
    | notANumber =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | infinity s' =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | zero s' =>
      simp only [UnpackedFloat.add]
      rw [IEEEBinary.unpack_pack_resign ha s]
      exact ⟨fun h0 => absurd h0 (toReal_finite_ne_zero s m e hm), fun _ => rfl⟩
    | finite s' m' e' hm' =>
      exact ⟨fun h0 => absurd h0 (toReal_finite_ne_zero s m e hm),
        fun h0 => absurd h0 (toReal_finite_ne_zero s' m' e' hm')⟩

/-- **Adding a zero is exact where every addition is**: a scalar with unit roundoff `0` (the exact models). -/
theorem addZeroExact_of_unitRoundoff_eq_zero {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R]
    (hu : unitRoundoff R = 0) : AddZeroExact R := by
  intro a b h
  have e := LawfulRoundingROps.add_error_le h
  rw [hu, zero_mul] at e
  have e' : toReal (a + b) = toReal a + toReal b := by
    have := abs_nonpos_iff.mp e
    linarith
  exact ⟨fun h0 => by rw [e', h0, zero_add], fun h0 => by rw [e', h0, add_zero]⟩

end NumLean.KernelLang.Internal
