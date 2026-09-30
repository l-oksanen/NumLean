module

public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Float32.Algebra
public import NumLean.Data.Scalars.Real.Algebra
public meta import NumLean.Data.Scalars.Complex64.Algebra
public meta import NumLean.Data.Scalars.Float32.Algebra
public meta import NumLean.Data.Scalars.Real.Algebra

@[expose] public section

namespace NumLean.Tests.ScalarRoundingEval

/-- info: 2 -/
#guard_msgs in
#eval ROps.floor (R := Float) (2.75 : Float)

/-- info: -2 -/
#guard_msgs in
#eval ROps.ceil (R := Float) (-2.75 : Float)

/-- info: -3 -/
#guard_msgs in
#eval ROps.round (R := Float) (-2.5 : Float)

/-- info: 2 -/
#guard_msgs in
#eval ROps.floor (R := Float32) (2.75 : Float32)

/-- info: -2 -/
#guard_msgs in
#eval ROps.ceil (R := Float32) (-2.75 : Float32)

/-- info: -3 -/
#guard_msgs in
#eval ROps.round (R := Float32) (-2.5 : Float32)

/-- info: (1.500000, -2.250000) -/
#guard_msgs in
#eval
  let z := RCOps.make (R := Float) (K := Complex64) 1.5 (-2.25)
  (RCOps.re (R := Float) (K := Complex64) z,
    RCOps.im (R := Float) (K := Complex64) z)

def floatChecks : Bool :=
  ROps.floor (R := Float) (2.75 : Float) == 2 &&
  ROps.ceil (R := Float) (2.75 : Float) == 3 &&
  ROps.round (R := Float) (2.75 : Float) == 3 &&
  ROps.floor (R := Float) (-2.75 : Float) == -3 &&
  ROps.ceil (R := Float) (-2.75 : Float) == -2 &&
  ROps.round (R := Float) (-2.75 : Float) == -3 &&
  -- Lean native rounding sends negative halves away from zero.
  ROps.round (R := Float) (-2.5 : Float) == -3

def float32Checks : Bool :=
  ROps.floor (R := Float32) (2.75 : Float32) == 2 &&
  ROps.ceil (R := Float32) (2.75 : Float32) == 3 &&
  ROps.round (R := Float32) (2.75 : Float32) == 3 &&
  ROps.floor (R := Float32) (-2.75 : Float32) == -3 &&
  ROps.ceil (R := Float32) (-2.75 : Float32) == -2 &&
  ROps.round (R := Float32) (-2.75 : Float32) == -3 &&
  -- Lean native rounding sends negative halves away from zero.
  ROps.round (R := Float32) (-2.5 : Float32) == -3

def complex64Checks : Bool :=
  let z := RCOps.make (R := Float) (K := Complex64) 1.5 (-2.25)
  RCOps.re (R := Float) (K := Complex64) z == 1.5 &&
    RCOps.im (R := Float) (K := Complex64) z == -2.25

example (x : ℝ) : ((ROps.floor x : Int) : ℝ) ≤ ROps.toReal x :=
  LawfulROps.floor_toReal_le x

example (x : ℝ) : ROps.toReal x < (ROps.floor x : ℝ) + 1 :=
  LawfulROps.toReal_lt_floor_add_one x

example (x : ℝ) : ROps.floor x = Int.floor (ROps.toReal x) :=
  LawfulROps.floor_eq_toReal x

example (x : ℝ) : ROps.round x = round (ROps.toReal x) :=
  LawfulROps.round_eq_toReal x

example : Int.floor (-5 / 2 : ℝ) = -3 := by
  norm_num

-- Mathlib rounding sends negative halves toward zero, unlike native Float operations.
example : round (-5 / 2 : ℝ) = -2 := by
  norm_num [round]

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"Scalar rounding eval failed: {name}"

def run : IO Unit := do
  check "Float" floatChecks
  check "Float32" float32Checks
  check "Complex64" complex64Checks

end NumLean.Tests.ScalarRoundingEval
