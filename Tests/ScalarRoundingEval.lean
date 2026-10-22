module

public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Float32.Algebra
public import NumLean.Data.Scalars.Real.Algebra
public meta import NumLean.Data.Scalars.Complex64.Algebra
public meta import NumLean.Data.Scalars.Float32.Algebra
public meta import NumLean.Data.Scalars.Real.Algebra

@[expose] public section

namespace NumLean.Tests.ScalarRoundingEval

/-- info: 2.000000 -/
#guard_msgs in
#eval ROps.floor (R := Float) (2.75 : Float)

/-- info: -2.000000 -/
#guard_msgs in
#eval ROps.ceil (R := Float) (-2.75 : Float)

/-- info: -3.000000 -/
#guard_msgs in
#eval ROps.round (R := Float) (-2.5 : Float)

/-- info: 2.000000 -/
#guard_msgs in
#eval ROps.floor (R := Float32) (2.75 : Float32)

/-- info: -2.000000 -/
#guard_msgs in
#eval ROps.ceil (R := Float32) (-2.75 : Float32)

/-- info: -3.000000 -/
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
  -- Halves round away from zero.
  ROps.round (R := Float) (-2.5 : Float) == -3 &&
  -- NaN and `±∞` pass through.
  (ROps.floor (R := Float) (0.0 / 0.0)).isNaN &&
  (ROps.ceil (R := Float) (0.0 / 0.0)).isNaN &&
  (ROps.round (R := Float) (0.0 / 0.0)).isNaN &&
  ROps.floor (R := Float) (1.0 / 0.0) == 1.0 / 0.0 &&
  ROps.ceil (R := Float) (-1.0 / 0.0) == -1.0 / 0.0 &&
  -- The sign of a zero result is kept: `ceil (-0.3) = -0`.
  (ROps.ceil (R := Float) (-0.3)).toBits == 0x8000000000000000 &&
  ROps.floorInt (R := Float) (-2.5) == -3 &&
  ROps.floorInt (R := Float) (0.0 / 0.0) == 0 &&
  (ROps.cellIndex (R := Float) 2.75 10).val == 2 &&
  (ROps.cellIndex (R := Float) (-1.5) 10).val == 0 &&
  (ROps.cellIndex (R := Float) (0.0 / 0.0) 10).val == 0 &&
  (ROps.cellIndex (R := Float) (-1.0 / 0.0) 10).val == 0 &&
  (ROps.cellIndex (R := Float) (1.0 / 0.0) 10).val == 10 &&
  (ROps.cellIndex (R := Float) 1e300 5).val == 5 &&
  ROps.minSubnormal (R := Float) > 0 && ROps.minSubnormal (R := Float) / 2 == 0

def float32Checks : Bool :=
  ROps.floor (R := Float32) (2.75 : Float32) == 2 &&
  ROps.ceil (R := Float32) (2.75 : Float32) == 3 &&
  ROps.round (R := Float32) (2.75 : Float32) == 3 &&
  ROps.floor (R := Float32) (-2.75 : Float32) == -3 &&
  ROps.ceil (R := Float32) (-2.75 : Float32) == -2 &&
  ROps.round (R := Float32) (-2.75 : Float32) == -3 &&
  -- Halves round away from zero.
  ROps.round (R := Float32) (-2.5 : Float32) == -3 &&
  -- NaN and `±∞` pass through.
  (ROps.floor (R := Float32) (0.0 / 0.0)).isNaN &&
  (ROps.ceil (R := Float32) (0.0 / 0.0)).isNaN &&
  (ROps.round (R := Float32) (0.0 / 0.0)).isNaN &&
  ROps.floor (R := Float32) (1.0 / 0.0) == 1.0 / 0.0 &&
  ROps.ceil (R := Float32) (-1.0 / 0.0) == -1.0 / 0.0 &&
  -- The sign of a zero result is kept: `ceil (-0.3) = -0`.
  (ROps.ceil (R := Float32) (-0.3)).toBits == 0x80000000 &&
  -- No saturation at `2³¹` (`3e9` is representable in binary32).
  ROps.floor (R := Float32) (3e9 : Float32) == 3e9 &&
  ROps.floorInt (R := Float32) (3e9 : Float32) == 3000000000 &&
  (ROps.cellIndex (R := Float32) 2.75 10).val == 2 &&
  ROps.minSubnormal (R := Float32) > 0 && ROps.minSubnormal (R := Float32) / 2 == 0

def complex64Checks : Bool :=
  let z := RCOps.make (R := Float) (K := Complex64) 1.5 (-2.25)
  RCOps.re (R := Float) (K := Complex64) z == 1.5 &&
    RCOps.im (R := Float) (K := Complex64) z == -2.25

#guard floatChecks
#guard float32Checks
#guard complex64Checks

example (x : ℝ) : toReal (ROps.floor x) ≤ toReal x :=
  by rw [LawfulROps.toReal_floor]; exact Int.floor_le x

example (x : ℝ) : toReal x < toReal (ROps.floor x) + 1 :=
  by rw [LawfulROps.toReal_floor]; exact Int.lt_floor_add_one x

example (x : ℝ) : toReal (ROps.floor x) = ⌊toReal x⌋ :=
  LawfulROps.toReal_floor x

example (x : ℝ) : toReal (ROps.round x) = realRound (toReal x) :=
  LawfulROps.toReal_round x

example : ROps.round (-5 / 2 : ℝ) = -3 := by
  show ((realRound (-5 / 2) : ℤ) : ℝ) = -3
  rw [realRound_of_neg (by norm_num)]
  norm_num

-- Mathlib's `round` rounds halves up, while `ROps.round` at `ℝ` rounds them away from zero.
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
