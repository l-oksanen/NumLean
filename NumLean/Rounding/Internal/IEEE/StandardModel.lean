module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Constants

@[expose] public section

/-!
# The standard model

The standard model of `+`, `-`, `*`, `/` and `sqrt`: finiteness and the relative error bound, from
the model's correct rounding.
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

/-- A finite result of an operation is the real value of the model's exact result `r`: if `x` is
the unpacking of the packing of a canonical `r` and `x` is finite, then `r` is finite and `x` has
the value of `r`. -/
theorem toReal_of_unpack_pack {x : F} {r : UnpackedFloat} (hr : IsCanonical (format F) r)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (h : ROps.IsFinite x) : r.IsFinite ∧ toReal x = r.toReal := by
  have h' : (UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r)).IsFinite := by
    rw [← hx]
    exact (isFinite_iff x).mp h
  have e := unpack_pack_of_isFinite hr h'
  rw [e] at h'
  exact ⟨h', by rw [toReal_def, hx, e]⟩

theorem isFinite_add {a b : F} (h : ROps.IsFinite (a + b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_add a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isFinite_sub {a b : F} (h : ROps.IsFinite (a - b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_sub a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isFinite_mul {a b : F} (h : ROps.IsFinite (a * b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_mul a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem add_error_le {a b : F} (h : ROps.IsFinite (a + b)) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff F * |toReal a + toReal b| := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_add a b) h
  rw [unitRoundoff_eq, he, toReal_def a, toReal_def b]
  exact toReal_add_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem sub_error_le {a b : F} (h : ROps.IsFinite (a - b)) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff F * |toReal a - toReal b| := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sub a b) h
  rw [unitRoundoff_eq, he, toReal_def a, toReal_def b]
  exact toReal_sub_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem mul_error_le {a b : F} (h : ROps.IsFinite (a * b)) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff F * |toReal a * toReal b| + underflowBound F := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_mul a b) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b]
  exact toReal_mul_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem div_error_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (h : ROps.IsFinite (a / b)) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff F * |toReal a / toReal b| + underflowBound F := by
  have hc := div_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_div a b) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b]
  exact toReal_div_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb) hf

theorem isFinite_sqrt {a : F} (h : ROps.IsFinite (ROps.sqrt a)) : ROps.IsFinite a := by
  have hc := sqrt_isCanonical (spec := format F) _ (unpack_isCanonical a)
  have hf := (toReal_of_unpack_pack hc (unpack_sqrt a) h).1
  rw [isFinite_iff]
  exact isFinite_of_isFinite_sqrt _ (unpack_isCanonical a) hf

theorem sqrt_error_le {a : F} (h : ROps.IsFinite (ROps.sqrt a)) :
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff F * Real.sqrt (toReal a) + underflowBound F := by
  have hc := sqrt_isCanonical (spec := format F) _ (unpack_isCanonical a)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sqrt a) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a]
  exact toReal_sqrt_error_le _ (unpack_isCanonical a) hf

end IEEEBinary

end NumLean
