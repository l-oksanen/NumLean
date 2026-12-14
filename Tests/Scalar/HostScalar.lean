/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# The host scalar of the models

`HasHostScalar` has a default (`none`), so a model declared where the instance of its scalar is not in scope gets `none`
without an error, and every launch of generic code at that scalar runs the interpreter. The checks here are that the
parent `HasHostScalar` of the models, reached through `RealModelOps` as generic code reaches it, is the certificate of
the scalar at `Float32` and `Float64`, at elaboration and in the compiled code (`run`, the group `Scalar.HostScalar.run`),
and that the host's `KernelOps` of generic code hands it on.
-/

@[expose] public section

namespace NumLean.Tests.Scalar.HostScalar

open NumLean.KernelLang

/-- The host scalar as generic code sees it: through the model. -/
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
