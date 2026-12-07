/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Constants

@[expose] public section

/-!
# The standard model

The standard model of `+`, `-`, `*`, `/` and `sqrt`: finiteness and the relative error bound, from
the model's correct rounding.

It serves `Rounding/Instances.lean` (through `OfIEEEBinary.lean`).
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

/-- The common shape of the laws of a binary operation: the model result `op` of the unpacked
operands is canonical, finite, and has the value of `x`. -/
private theorem model₂ {a b x : F} {op : UnpackedFloat → UnpackedFloat → UnpackedFloat}
    {Q : Prop}
    (hcan : ∀ p q, IsCanonical (format F) p → IsCanonical (format F) q →
      IsCanonical (format F) (op p q))
    (hx : unpack x = UnpackedFloat.unpack (format F)
      (UnpackedFloat.pack (format F) (op (unpack a) (unpack b)))) (h : ROps.IsFinite x)
    (k : IsCanonical (format F) (unpack a) → IsCanonical (format F) (unpack b) →
      (op (unpack a) (unpack b)).IsFinite → toReal x = (op (unpack a) (unpack b)).toReal → Q) :
    Q :=
  let ⟨hf, he⟩ :=
    toReal_of_unpack_pack (hcan _ _ (unpack_isCanonical a) (unpack_isCanonical b)) hx h
  k (unpack_isCanonical a) (unpack_isCanonical b) hf he

theorem isFinite_add {a b : F} (h : ROps.IsFinite (a + b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b :=
  model₂ (op := UnpackedFloat.add (format F)) add_isCanonical (unpack_add a b) h
    fun ca cb hf _ => by
    rw [isFinite_iff, isFinite_iff]; exact isFinite_of_isFinite_add _ _ ca cb hf

theorem isFinite_sub {a b : F} (h : ROps.IsFinite (a - b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b :=
  model₂ (op := UnpackedFloat.sub (format F)) sub_isCanonical (unpack_sub a b) h
    fun ca cb hf _ => by
    rw [isFinite_iff, isFinite_iff]; exact isFinite_of_isFinite_sub _ _ ca cb hf

theorem isFinite_mul {a b : F} (h : ROps.IsFinite (a * b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b :=
  model₂ (op := UnpackedFloat.mul (format F)) mul_isCanonical (unpack_mul a b) h
    fun ca cb hf _ => by
    rw [isFinite_iff, isFinite_iff]; exact isFinite_of_isFinite_mul _ _ ca cb hf

theorem add_error_le {a b : F} (h : ROps.IsFinite (a + b)) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff F * |toReal a + toReal b| :=
  model₂ (op := UnpackedFloat.add (format F)) add_isCanonical (unpack_add a b) h
    fun ca cb hf he => by
    rw [unitRoundoff_eq, he]; exact toReal_add_error_le _ _ ca cb hf

theorem sub_error_le {a b : F} (h : ROps.IsFinite (a - b)) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff F * |toReal a - toReal b| :=
  model₂ (op := UnpackedFloat.sub (format F)) sub_isCanonical (unpack_sub a b) h
    fun ca cb hf he => by
    rw [unitRoundoff_eq, he]; exact toReal_sub_error_le _ _ ca cb hf

theorem mul_error_le {a b : F} (h : ROps.IsFinite (a * b)) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff F * |toReal a * toReal b| + underflowBound F :=
  model₂ (op := UnpackedFloat.mul (format F)) mul_isCanonical (unpack_mul a b) h
    fun ca cb hf he => by
    rw [unitRoundoff_eq, underflowBound_eq, he]; exact toReal_mul_error_le _ _ ca cb hf

theorem div_error_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (h : ROps.IsFinite (a / b)) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff F * |toReal a / toReal b| + underflowBound F :=
  model₂ (op := UnpackedFloat.div (format F)) div_isCanonical (unpack_div a b) h
    fun ca cb hf he => by
    rw [unitRoundoff_eq, underflowBound_eq, he]
    exact toReal_div_error_le _ _ ca cb ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb) hf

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
