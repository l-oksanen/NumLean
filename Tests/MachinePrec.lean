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
example : (ROps.machinePrec (R := ℝ)) = 0 := rfl

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw <| IO.userError s!"MachinePrec eval failed: {name}"

def run : IO Unit := do
  let e64 : Float := ROps.machinePrec (R := Float)
  check "Float = 2^-52" (e64 == 2.220446049250313e-16 && 1.0 + e64 != 1.0 && 1.0 + e64 / 2 == 1.0)
  let e32 : Float32 := ROps.machinePrec (R := Float32)
  check "Float32 = 2^-23" (e32 == 1.1920929e-7 && 1.0 + e32 != 1.0 && 1.0 + e32 / 2 == 1.0)
  check "nonneg" (0 ≤ e64 && 0 ≤ e32)

end NumLean.Tests.MachinePrec
