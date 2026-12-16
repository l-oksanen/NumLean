/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# The host scalar of the models

The host's `KernelOps` is built from `HasHostScalar`, which has a default (`none`): built where the instance of the scalar is not in scope,
it runs the interpreter, without an error. Code generic in a model launches on the backend of the model (`RealModelOps.toKernelOps`), so
the check that matters is that this backend has the certificate of the scalar at `Float32` and `Float64` (`precOps`). The parent
`HasHostScalar` of the models, which no launch reads, is checked too, at elaboration and in the compiled code (`run`, the group
`Scalar.HostScalar.run`).
-/

@[expose] public section

namespace NumLean.Tests.Scalar.HostScalar

open NumLean.KernelLang

/-- The host scalar of the parent `HasHostScalar` of the model. -/
@[noinline] def precG (R : Type) {Rs : Type} [RealModelOps R Rs] : Option HostPrec :=
  (HasHostScalar.hostScalar : Option (HostScalar R Rs)).map (·.prec)

/-- The host scalar of the backend that generic code launches with. -/
@[noinline] def precOps (R : Type) {Rs : Type} [RealModelOps R Rs] : Option HostPrec :=
  let ops : KernelOps R := inferInstance
  ops.hostScalar.map (·.prec)

example : (inferInstance : RealModelOps Float64 (Buffer Float64)).toHasHostScalar.hostScalar = some hostScalar64 := rfl

example : (inferInstance : RealModelOps Float32 (Buffer Float32)).toHasHostScalar.hostScalar = some hostScalar32 := rfl

-- the parent of the model is the instance of the scalar
example : (inferInstance : RealModelOps Float64 (Buffer Float64)).toHasHostScalar = instHasHostScalarFloat64 := by
  with_reducible_and_instances rfl

example : (inferInstance : RealModelOps Float32 (Buffer Float32)).toHasHostScalar = instHasHostScalarFloat32 := by
  with_reducible_and_instances rfl

/-- The compiled code of the models carries the certificates. -/
def run : IO Unit := do
  unless precG Float64 == some .f64 && precG Float32 == some .f32 do
    throw <| IO.userError "host scalar: a model of Float32 or Float64 has no certificate, or the wrong one"
  unless precOps Float64 == some .f64 && precOps Float32 == some .f32 do
    throw <| IO.userError "host scalar: the `KernelOps` of generic code has no certificate, or the wrong one"
  IO.println "host scalar: the models of Float32 and Float64 carry their certificates"

end NumLean.Tests.Scalar.HostScalar
