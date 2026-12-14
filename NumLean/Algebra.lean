/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Algebra.Bridge.Field
public import NumLean.Algebra.Bridge.Group
public import NumLean.Algebra.Bridge.Normed
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Algebra.Equiv
public import NumLean.Algebra.Field
public import NumLean.Algebra.Group
public import NumLean.Algebra.Pi
public import NumLean.Algebra.Prod
public import NumLean.Algebra.Module
public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Algebra.Ring
public import NumLean.Algebra.VMul

/-!
# Algebra: operation classes

The operation classes `XOps` of groups, rings, fields, modules, norms and matrix products
(`Group.lean`, `Ring.lean`, `Field.lean`, `Module.lean`, `Normed.lean`, `VMul.lean`): they carry the
data and the laws that hold for every instance, floats included. The `Lawful…Ops` classes in the same
files carry the laws that floats violate (exact arithmetic). `Equiv.lean` transports group operations
along an `Equiv`.

The connections to Mathlib's structures (`AddCommGroup`, `Ring`, `Field`, `Module`, `NormedField`, …)
are in `Bridge/`; the instances for products are in `Prod.lean`, the norm on pi types in `Pi.lean`. The lemmas on the normed
classes are in `NormedLemmas.lean`.
-/

@[expose] public section
