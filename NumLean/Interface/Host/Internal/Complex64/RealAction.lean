/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.Complex64
public import NumLean.Tensor.Internal.RealAction

/-! # The real action on `Complex64` tensors

The generic real action of `Tensor/Internal/RealAction.lean` (`Tensor.Internal.realScal`, `realAxpy`,
`realInner`) at `Buffer Complex64`, under names of its own: `Complex64.realScal`, `realAxpy` and `realInner`. The
instances that use them, `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64` and `instInnerRealComplex64`
(default priority, chosen over the low-priority generic ones, to which they are definitionally equal), are declared
in `Tensor/Algebra/Ops.lean`.

**The code that runs** for `realScal` and `realAxpy`, and for the two instances, in every module that imports
`Kernel/Host/CsimpSwaps.lean` (every program that imports `NumLean`) is the dispatch `Complex64.realScalCode`,
`realAxpyCode` (`Kernel/Host/Complex/RealAction.lean`): NumLean's loop for few elements, the compiled kernels on the
flat storage otherwise, attached by `@[csimp]` with the proved equalities; no bit of a result depends on it.
`realInner` runs NumLean's four-lane loop (`Tensor.Internal.realInnerLoop`). Nothing here is trusted. -/

@[expose] public section

namespace NumLean
namespace Complex64

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- `Tensor.Internal.realScal` at `Buffer Complex64`. Its code is `realScalCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
def realScal (a : Float64) (x : Tensor X I) : Tensor X I :=
  Tensor.Internal.realScal a x

/-- `Tensor.Internal.realAxpy` at `Buffer Complex64`. Its code is `realAxpyCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
def realAxpy (a : Float64) (x y : Tensor X I) : Tensor X I :=
  Tensor.Internal.realAxpy a x y

/-- `Tensor.Internal.realInner` at `Buffer Complex64`: NumLean's four-lane loop. -/
def realInner (x y : Tensor X I) : Float64 :=
  Tensor.Internal.realInner x y

end Complex64

end NumLean
