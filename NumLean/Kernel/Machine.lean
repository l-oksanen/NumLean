/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.BoundLemmas
public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.Machine.CallsPreLemmas
public import NumLean.Kernel.Machine.GuardedLoads
public import NumLean.Kernel.Machine.GuardedLoadsLemmas
public import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Machine.InBoundsDecidable
public import NumLean.Kernel.Machine.InBoundsLemmas
public import NumLean.Kernel.Machine.Int
public import NumLean.Kernel.Machine.IntLemmas
public import NumLean.Kernel.Machine.IntRange
public import NumLean.Kernel.Machine.IntRangeLemmas
public import NumLean.Kernel.Machine.Internal.AbsEnv
public import NumLean.Kernel.Machine.Internal.BoundExpr
public import NumLean.Kernel.Machine.Internal.BoundProg
public import NumLean.Kernel.Machine.Internal.BoundStmt
public import NumLean.Kernel.Machine.Internal.BoundValues
public import NumLean.Kernel.Machine.Internal.CallsPre
public import NumLean.Kernel.Machine.Internal.InBoundsExpr
public import NumLean.Kernel.Machine.Internal.InBoundsLocals
public import NumLean.Kernel.Machine.Internal.InBoundsProg
public import NumLean.Kernel.Machine.Internal.InBoundsStmt
public import NumLean.Kernel.Machine.Internal.InBoundsValues
public import NumLean.Kernel.Machine.Internal.Locals
public import NumLean.Kernel.Machine.Internal.SPoly
public import NumLean.Kernel.Machine.Locals
public import NumLean.Kernel.Machine.Poly
public import NumLean.Kernel.Machine.PolyLemmas

/-!
# Machine: a kernel on machine integers

The integers of the kernel language are the mathematical integers; a backend computes with integers of 32 or 64
bits and wants to drop the bounds tests of the loads and the stores. This folder finds, **once per kernel**,
conditions on the numbers of a launch (the number of groups, the sizes of the buffers, the parameters, …) under
which that is sound, so that a launch evaluates a few polynomials before it runs compiled code.

## What the host asks, in order

`Host.Plan.of k` (`Kernel/Host/Test.lean`) runs the analyses of this folder once per kernel, and
`Host.Plan.test` evaluates their results at a launch:

1. Does the kernel call a primitive with a precondition? `Kernel.hasPre` (`CallsPre`). If it does, the C runs
   only when the caller proves the launch obligation `Kernel.CallsPre`. If it does not, the obligation holds for
   every launch: `Kernel.Lemmas.callsPre_of_hasPre`. The two analyses below are sound under that obligation.
2. Do the integers of the launch fit 32 or 64 bits? The polynomial `Kernel.bound` at the numbers of the launch
   (`Kernel.atoms`), which is `Kernel.launchWidth` (`Bound`). Then the launch issues on machine integers of that
   width the stores of the semantics: `Kernel.Lemmas.storesW_eq_stores_of_launchWidth`.
3. May the code without bounds tests run? The conditions `Kernel.boundsWhen k true` at the numbers of the
   launch, which is `Kernel.launchInBounds … (lz := true)` (`InBounds`). Then every load that is performed and
   every store is inside its buffer: `Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds`,
   `Kernel.Lemmas.storesInBounds_of_launchInBounds`, `Kernel.Lemmas.outStores_of_storesInBounds`.

`Host.Lemmas.test_sound` (`Kernel/Host/TestLemmas.lean`) assembles the three: what a verdict of the test means.

## The files

The interface, what a backend calls:

* `Int`: the semantics on integers that wrap. `IntW` (`i32`, `i64`), `Expr.evalW`, `Kernel.evalGroupW`,
  `Kernel.storesW`.
* `Bound`: the bound of every integer a kernel forms, a polynomial in the numbers of a launch. `Kernel.bound`,
  `Kernel.atoms`, `Kernel.width`, `Kernel.launchWidth`; soundness in `BoundLemmas`. `Kernel.boundAt`,
  `Kernel.widthAt`, `Kernel.launchWidthAt` (with `Kernel.launchAt`) are a second analysis, of one launch with
  its numbers in the place of the symbols; the test of the host does not use it, and in NumLean only tests call
  it.
* `InBounds`: the conditions under which every load and every store is inside its buffer. `Kernel.boundsWhen`,
  `Kernel.inBounds`, `Kernel.launchInBounds`; soundness in `InBoundsLemmas`.
* `CallsPre`: the launch obligation of the calls of primitives with preconditions. `Kernel.CallsPre`,
  `Kernel.hasPre`, `Kernel.preLoads`; `CallsPreLemmas`.

Behind it:

* `Poly`: polynomials in the numbers of a launch (`Bound.Atom`, `Bound.Poly`, `InBounds.SPoly`); nothing of the
  kernel language.
* `Locals`: the locals a statement assigns (`Stmt.assigned`) and the `int` value at a position (`Env.intAt`).
* `GuardedLoads`: the loads that are performed when `select`, `&&` and `||` are evaluated lazily
  (`Expr.GLoads`, `Stmt.GLoads`).
* `InBoundsDecidable`: the in-bounds propositions of one launch, decided by running the semantics; for tests
  and for a caller that gives these proofs itself.
* `IntRange`: buffers of integers with the exact range of their elements, found by one pass
  (`AnyBuf.ofInt32Ranged`, `AnyBuf.ofInt64Ranged`), so that `Kernel.launchWidth` is not asked with the range of
  the storage type.
* `Internal/`: the proofs of the soundness theorems.

`CallsPre`, `Locals` and `GuardedLoads` are predicates and functions on the IR that the analyses need; they say
nothing about machine integers.
-/
