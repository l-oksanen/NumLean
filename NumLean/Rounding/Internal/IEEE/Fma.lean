/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Grid

@[expose] public section

/-!
# Fused multiply-add

`ROps.fma a b c` is `a * b + c` rounded **once**: the model function
`UnpackedFloat.fma` (`IEEE/Model/Fma.lean`). The operation is a field of `ROps` (the exact `a * b + c` at
an exact model, `LawfulROps.toReal_fma`); `IEEEBinary.unpack_fma` says that at an IEEE format it is the
model's single rounding, and a kernel that needs that fact is generic in `[IEEEBinary F]`, as the
exactness lemmas are. The laws below have the form of `add_error_le`, plus the nearest-float
statement `isNearestFloat_fma` that the error-free transformations are proved from. The exactness of
`fma` on the grid is stated in `NumLean/Rounding/ErrorFree.lean`; its proof is here, as
`Internal.IEEEBinary.toReal_fma_of_isBinaryFloat`.

Trusted run-time code: at `Float64` and `Float32` the logical body is core's model function
`UnpackedFloat.fma` and the compiled code is the C library's `fma`/`fmaf` (`@[extern]` in core). The C
standard requires `fma` to be correctly rounded, which is what the body says; that agreement is the one
assumption. `Tests/Scalar/Fma.lean` pins the body to the C bits in the kernel on a table of hard cases
(ties, cancellation, subnormals, overflow, signed zeros, `∞ * 0`, `NaN`) and compares the two at run time
on random operands.
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem isFinite_fma {a b c : F} (h : ROps.IsFinite (ROps.fma a b c)) :
    ROps.IsFinite a ∧ ROps.IsFinite b ∧ ROps.IsFinite c := by
  have hc := (fma_spec (spec := format F) (unpack a) (unpack b) (unpack c)
    (unpack_isCanonical c)).1 (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_fma a b c) h).1
  rw [isFinite_iff, isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_fma _ _ _ hf

/-- The standard model for `fma`: one rounding of `a * b + c`, with the underflow term of `*`. -/
theorem fma_error_le {a b c : F} (h : ROps.IsFinite (ROps.fma a b c)) :
    |toReal (ROps.fma a b c) - (toReal a * toReal b + toReal c)| ≤
      unitRoundoff F * |toReal a * toReal b + toReal c| + underflowBound F := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack (hs.1 (unpack_isCanonical a) (unpack_isCanonical b))
    (unpack_fma a b c) h
  obtain ⟨-, -, -, hb, -⟩ := hs.2 hf
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b, toReal_def c]
  exact hb

/-- `fma` returns a nearest float of the exact `a * b + c` (ties in any way). -/
theorem isNearestFloat_fma {a b c : F} (h : ROps.IsFinite (ROps.fma a b c)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a * toReal b + toReal c)
      (toReal (ROps.fma a b c)) := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack (hs.1 (unpack_isCanonical a) (unpack_isCanonical b))
    (unpack_fma a b c) h
  obtain ⟨-, -, -, -, hn⟩ := hs.2 hf
  rw [he, toReal_def a, toReal_def b, toReal_def c]
  exact hn

end IEEEBinary

namespace Internal.IEEEBinary

open UnpackedFloat NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The proof of `IEEEBinary.toReal_fma_of_isBinaryFloat` (`NumLean/Rounding/ErrorFree.lean`). -/
theorem toReal_fma_of_isBinaryFloat {a b c : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hc : ROps.IsFinite c)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b + toReal c))
    (hbd : |toReal a * toReal b + toReal c| ≤ maxFinite F) :
    ROps.IsFinite (ROps.fma a b c) ∧ toReal (ROps.fma a b c) = toReal a * toReal b + toReal c := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  have hrf := isFinite_fma_of_isFinite (spec := format F) _ _ _ ((isFinite_iff a).1 ha)
    ((isFinite_iff b).1 hb) ((isFinite_iff c).1 hc)
  exact toReal_of_unpack_pack_of_isBinaryFloat
    (hs.1 (unpack_isCanonical a) (unpack_isCanonical b)) hrf (unpack_fma a b c)
    (hs.2 hrf).2.2.2.2 hy hbd

end Internal.IEEEBinary

end NumLean
