module

public import Init.Data.Float.Model.Unpacked.Round
@[expose] public section

/-!
# Finiteness of unpacked floats

`UnpackedFloat.IsFinite x` is the `Prop` form of the `Bool` test `x.isFinite`, in which the
correctness statements about `Float.Model` are written (the scalar-level analogue is
`ROps.IsFinite`).
-/

namespace Float.Model.UnpackedFloat

/-- `x` is finite: neither infinite nor NaN. -/
def IsFinite (x : UnpackedFloat) : Prop := x.isFinite = true

instance (x : UnpackedFloat) : Decidable x.IsFinite :=
  instDecidableEqBool x.isFinite true

@[simp] theorem isFinite_eq_true_iff {x : UnpackedFloat} : x.isFinite = true ↔ x.IsFinite :=
  Iff.rfl

end Float.Model.UnpackedFloat
