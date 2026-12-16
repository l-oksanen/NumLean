/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Machine.Util
public meta import Tests.Kernel.Machine.Util
public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Notation
public import NumLean.Kernel.IR.ElemKernel
public meta import NumLean.Kernel.Notation
public meta import NumLean.Kernel.IR.ElemKernel

/-!
# The analyses of the integers end: polynomials of bounded size

`Kernel.bound` and `Kernel.boundAt` (`NumLean/Kernel/Machine/Bound.lean`) and `Kernel.boundsWhen`
(`Machine/InBounds.lean`) bound integers by polynomials, and a product doubles the degree of a polynomial and
squares its number of terms. `@[jit_precompile]` computes `Kernel.bound` when a module is compiled, so an analysis
that does not end is a build that does not end. Both analyses form a product only of polynomials of bounded size
and keep only results of bounded size (`Bound.Poly.small`, `Bound.ibinS`, `InBounds.ibin`); beyond that they know
nothing of the integer and answer `none`. Each kernel here is answered in well under a second:

* `growingK` (from the adversarial tests of NumLeanNativeFalse, `integers/analysis-ends`): a loop that multiplies a
  variable by something that depends on it. The search for an invariant of the loop squared the bound at each of
  its rounds (degree `2 ^ 8` in three atoms): `Kernel.bound` did not come back;
* `squareK`: thirty squarings in a row, a polynomial of degree `2 ^ 30` without a loop, in both analyses.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineEnds

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Tests.KernelLang.MachineUtil

/-- A loop that multiplies a variable by something that depends on it (NumLeanNativeFalse,
`integers/analysis-ends`). -/
def growingK : ElemKernel .real := kernel% [x, t : int] =>
  let mut v0 := 0 - len(t)
  let mut v3 := gid < 3
  for _c in [0 : 2] do
    let mut v4 := min(max(v0, -100), 9)
    v0 := (select(v3, gid, v4) * (len(x) - v0) + v4) % 100
  return x[v0]

#guard growingK.toKernel.bound.isNone
#guard (growingK.toKernel.boundAt (R := Float32) ()
  (rbuf 8, ({ size := 8, get := fun _ => 0 } : BufView Float32 .int), ()) [8] [8] [none, some ⟨0, 5⟩]).isNone
#guard (growingK.toKernel.boundsWhen).isNone
#guard (growingK.toKernel.boundsWhen (lz := true)).isNone

/-- Thirty squarings of a non-negative integer. -/
def squareK : ElemKernel .real := kernel% [x, t : int] =>
  let mut a := len(x) + len(t) + gid
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  a := a * a
  return x[a % len(x)]

#guard squareK.toKernel.bound.isNone
#guard (squareK.toKernel.boundsWhen).isNone
#guard (squareK.toKernel.boundsWhen (lz := true)).isNone

end NumLean.Tests.KernelLang.MachineEnds
