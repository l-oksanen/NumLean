module

public import NumLean
public meta import NumLean.Data.Scalars.Float32.Algebra
public meta import NumLean.Data.Scalars.Complex64.Algebra
public meta import NumLean.Data.Scalars.Complex32.Algebra
public meta import NumLean.Data.Scalars.Real.Algebra

@[expose] public section

namespace NumLean.Tests.MachinePrec

open NumLean

-- exact models have zero machine precision
example : (RCOps.machinePrec (R := ℝ) (K := ℝ)) = 0 := rfl
example : (RCOps.machinePrec (R := ℝ) (K := ℂ)) = 0 := rfl

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw <| IO.userError s!"MachinePrec eval failed: {name}"

def run : IO Unit := do
  let e64 : Float := RCOps.machinePrec (R := Float) (K := Float)
  check "Float = 2^-52" (e64 == 2.220446049250313e-16 && 1.0 + e64 != 1.0 && 1.0 + e64 / 2 == 1.0)
  let e32 : Float32 := RCOps.machinePrec (R := Float32) (K := Float32)
  check "Float32 = 2^-23" (e32 == 1.1920929e-7 && 1.0 + e32 != 1.0 && 1.0 + e32 / 2 == 1.0)
  check "Complex64 inherits Float"
    (RCOps.machinePrec (R := Float) (K := Complex64) == e64)
  check "Complex32 inherits Float32"
    (RCOps.machinePrec (R := Float32) (K := Complex32) == e32)
  check "nonneg" (0 ≤ e64 && 0 ≤ e32)

end NumLean.Tests.MachinePrec
