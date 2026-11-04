module

public import NumLean.Data.Scalars.AdaptiveFloat.Basic
@[expose] public section

/-!
# A computable check of `AdaptiveFloat.Nonoverlapping`

`isNonoverlapping e` decides `e.Nonoverlapping` in exact rational arithmetic (`isNonoverlapping_iff`).
It is slow (`IEEEBinary.toRat`, `Int.log` and rational division per component): for tests and
cold paths, never for a hot loop.
-/

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- The check of `Nonoverlapping` on the exact rational values of the components: all nonzero,
and each one on the grid `2 ^ (Int.log 2 |previous| + 1)`. Slow: for tests and cold paths. -/
def isNonoverlapping (e : AdaptiveFloat F) : Bool :=
  let l := e.toList.map IEEEBinary.toRat
  l.all (fun x => decide (x ≠ 0)) &&
    decide (l.IsChain fun x y => x ≠ 0 ∧ (y / 2 ^ (Int.log 2 |x| + 1)).den = 1)

theorem isNonoverlapping_iff (e : AdaptiveFloat F) :
    e.isNonoverlapping = true ↔ e.Nonoverlapping := by
  have hv : e.values = (e.toList.map IEEEBinary.toRat).map (fun q : ℚ => (q : ℝ)) := by
    simp [values, List.map_map, Function.comp_def, IEEEBinary.cast_toRat]
  unfold Nonoverlapping
  rw [hv, Rounding.nonoverlapping_map_cast_iff]
  simp [isNonoverlapping]

end AdaptiveFloat

end NumLean
