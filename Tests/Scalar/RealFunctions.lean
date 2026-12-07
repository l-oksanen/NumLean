/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Util

@[expose] public section

namespace NumLean.Tests.RealFunctions

open NumLean

-- compile-time checks at `ℝ`
noncomputable example (x : ℝ) : ROps.tan x = Real.tan x := rfl
noncomputable example (x : ℝ) : ROps.sinh x = Real.sinh x := rfl
noncomputable example (x : ℝ) : ROps.cosh x = Real.cosh x := rfl
noncomputable example (x : ℝ) : ROps.tanh x = Real.tanh x := rfl
noncomputable example (x : ℝ) : ROps.asinh x = Real.arsinh x := rfl
noncomputable example (x : ℝ) : ROps.acosh x = Real.arcosh x := rfl
noncomputable example (x : ℝ) : ROps.atanh x = Real.artanh x := rfl
noncomputable example (x : ℝ) : ROps.exp2 x = (2 : ℝ) ^ x := rfl
noncomputable example (x : ℝ) : ROps.log2 x = Real.logb 2 x := rfl
noncomputable example (x : ℝ) : ROps.log10 x = Real.logb 10 x := rfl
noncomputable example (x : ℝ) : ROps.cbrt x = realCbrt x := rfl
example (x : ℝ) : ROps.cbrt x ^ 3 = x := pow_three_realCbrt x
noncomputable example (x : ℝ) : ROps.abs x = |x| := rfl
noncomputable example (x y : ℝ) : ROps.max x y = max x y := rfl
noncomputable example (x y : ℝ) : ROps.min x y = min x y := rfl
example (x : ℝ) : ROps.isNaN x = false := rfl
example (x : ℝ) : ROps.IsFinite x := rfl
example (x : ℝ) : ROps.isInf x = false := rfl

open NumLean.Tests.Util

/-- Generic checks at a float type, tolerance `tol`. -/
def runAt {R : Type} [ROps R] [ToString R] (tag : String) (tol : R) : IO Unit := do
  let close (a b : R) : Bool := ROps.abs (a - b) < tol
  let c (name : String) (ok : Bool) := check s!"{tag} {name}" ok
  let one : R := 1
  let e := ROps.exp one
  c "tan (pi/4)" <| close (ROps.tan (ROps.pi / 4 : R)) 1
  c "sinh 0" <| ROps.sinh (0 : R) == 0
  c "cosh 0" <| ROps.cosh (0 : R) == 1
  c "tanh 0" <| ROps.tanh (0 : R) == 0
  c "sinh 1" <| close (ROps.sinh one) ((e - 1 / e) / 2)
  c "cosh 1" <| close (ROps.cosh one) ((e + 1 / e) / 2)
  c "tanh 1" <| close (ROps.tanh one) ((e - 1 / e) / (e + 1 / e))
  c "asinh (sinh 1)" <| close (ROps.asinh (ROps.sinh one)) 1
  c "acosh (cosh 1)" <| close (ROps.acosh (ROps.cosh one)) 1
  c "atanh (tanh 0.5)" <| close (ROps.atanh (ROps.tanh (1 / 2 : R))) (1 / 2)
  c "exp2 10" <| ROps.exp2 (10 : R) == 1024
  c "log2 1024" <| ROps.log2 (1024 : R) == 10
  c "log10 1000" <| ROps.log10 (1000 : R) == 3
  c "cbrt (-8)" <| ROps.cbrt (-8 : R) == -2
  -- glibc's `cbrt` is not correctly rounded: `cbrt 27` is not exactly `3`
  c "cbrt 27" <| close (ROps.cbrt (27 : R)) 3
  c "abs (-3)" <| ROps.abs (-3 : R) == 3
  c "abs 3" <| ROps.abs (3 : R) == 3
  c "max" <| ROps.max (1 : R) 2 == 2 && ROps.max (2 : R) 1 == 2
  c "min" <| ROps.min (1 : R) 2 == 1 && ROps.min (2 : R) 1 == 1
  let nan : R := 0 / 0
  let inf : R := 1 / 0
  c "isNaN (0/0)" <| ROps.isNaN nan
  c "isNaN 1" <| !ROps.isNaN one
  c "isInf (1/0)" <| ROps.isInf inf && ROps.isInf (-inf)
  c "isInf 1" <| !ROps.isInf one
  c "isFinite 1" <| ROps.isFinite one
  c "isFinite inf/nan" <| !ROps.isFinite inf && !ROps.isFinite nan
  -- NaN-propagating `max`/`min` (IEEE 754-2019 `maximum`/`minimum`), in both argument orders
  c "max NaN 1" <| ROps.isNaN (ROps.max nan one)
  c "max 1 NaN" <| ROps.isNaN (ROps.max one nan)
  c "min NaN 1" <| ROps.isNaN (ROps.min nan one)
  c "min 1 NaN" <| ROps.isNaN (ROps.min one nan)
  c "max inf" <| ROps.max inf one == inf && ROps.min (-inf) one == -inf

def run : IO Unit := do
  runAt (R := Float) "Float" 1e-12
  runAt (R := Float32) "Float32" 1e-5

end NumLean.Tests.RealFunctions
