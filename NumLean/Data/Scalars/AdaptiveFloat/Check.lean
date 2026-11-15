module

public import NumLean.Scalar.AdaptiveFloat
@[expose] public section

/-!
# A computable check of `AdaptiveFloat.Nonoverlapping`

`isNonoverlapping e` (defined in `NumLean/Scalar/AdaptiveFloat.lean`) decides `e.Nonoverlapping` in
exact rational arithmetic: `isNonoverlapping_iff`. It is slow (`IEEEBinary.toRat`, `Int.log` and rational division per component): for tests and
cold paths, never for a hot loop.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

theorem isNonoverlapping_iff (e : AdaptiveFloat F) :
    e.isNonoverlapping = true ↔ e.Nonoverlapping := by
  have hv : e.values = (e.toList.map IEEEBinary.toRat).map (fun q : ℚ => (q : ℝ)) := by
    simp [values, List.map_map, Function.comp_def, IEEEBinary.cast_toRat]
  unfold Nonoverlapping
  rw [hv, Rounding.nonoverlapping_map_cast_iff]
  simp [isNonoverlapping]

end AdaptiveFloat

end NumLean
