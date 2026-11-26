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
bits and wants to drop the bounds tests. The semantics on machine integers (`Int`: `IntW`, `Expr.evalW`,
`Kernel.storesW`), polynomials in the numbers of a launch (`Poly`), the bound of every integer a kernel forms,
found once per kernel (`Bound`: `Kernel.bound`, `Kernel.width`; `BoundLemmas`: on integers that hold the bound
the machine issues the stores of the semantics), and the conditions on the numbers of a launch under which every
load and every store is inside its buffer (`InBounds`: `Kernel.boundsWhen`, `Kernel.inBounds`, with their
soundness in `InBoundsLemmas`; `InBoundsDecidable`: the in-bounds facts of one launch, decided by running it);
the launch obligation of the calls of primitives with preconditions (`CallsPre`: `Kernel.CallsPre`,
`Kernel.hasPre`, `Kernel.preLoads`); and index buffers with the exact range of their elements, found by one pass
(`IntRange`: `AnyBuf.ofInt32Ranged`, `AnyBuf.ofInt64Ranged`).
-/
