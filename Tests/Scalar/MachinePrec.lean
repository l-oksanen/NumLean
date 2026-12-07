/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Complex64
public meta import NumLean.Scalar.Complex32
public meta import NumLean.Scalar.Real
public import Tests.Util
public meta import Tests.Util

@[expose] public section

namespace NumLean.Tests.MachinePrec

open NumLean

-- exact models have zero machine precision
example : (ROps.machinePrec (R := ℝ)) = 0 := rfl

open NumLean.Tests.Util

def run : IO Unit := do
  let e64 : Float := ROps.machinePrec (R := Float)
  check "Float = 2^-52" (e64 == 2.220446049250313e-16 && 1.0 + e64 != 1.0 && 1.0 + e64 / 2 == 1.0)
  let e32 : Float32 := ROps.machinePrec (R := Float32)
  check "Float32 = 2^-23" (e32 == 1.1920929e-7 && 1.0 + e32 != 1.0 && 1.0 + e32 / 2 == 1.0)
  check "nonneg" (0 ≤ e64 && 0 ≤ e32)

end NumLean.Tests.MachinePrec
