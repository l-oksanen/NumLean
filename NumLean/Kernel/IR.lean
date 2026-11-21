module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Basic
public import NumLean.Kernel.IR.Builtin
public import NumLean.Kernel.IR.BuiltinLemmas
public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.ElemKernelLemmas
public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.Index
public import NumLean.Kernel.IR.IndexLemmas
public import NumLean.Kernel.IR.Internal.Axes
public import NumLean.Kernel.IR.Internal.AxesLoads
public import NumLean.Kernel.IR.Internal.ElemKernel
public import NumLean.Kernel.IR.Internal.Eval
public import NumLean.Kernel.IR.Internal.Inst
public import NumLean.Kernel.IR.Internal.Interval
public import NumLean.Kernel.IR.Internal.Loads
public import NumLean.Kernel.IR.Internal.SigMap
public import NumLean.Kernel.IR.Internal.SigMapLemmas
public import NumLean.Kernel.IR.Internal.SigMapLoadsLemmas
public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.IR.Internal.SubstAt
public import NumLean.Kernel.IR.Internal.SubstAtLemmas
public import NumLean.Kernel.IR.Internal.SubstAtLoadsLemmas
public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.IR.Internal.SubstLoadsLemmas
public import NumLean.Kernel.IR.Internal.WP
public import NumLean.Kernel.IR.Interval
public import NumLean.Kernel.IR.IntervalLemmas
public import NumLean.Kernel.IR.KFun
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.IR.Matrix
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Steps
public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.IR.WP
public import NumLean.Kernel.IR.WPLemmas

/-!
# IR: the kernel language and its semantics

The typed tree of a kernel (`Ty`, `Var`, `Expr`, `Stmt`, `Body`, `Sig`, `ElemKernel`: intrinsically typed, de Bruijn)
and its meaning in every model (`Expr.eval`, `Stmt.eval`, `Stmt.writes`, for `[ROps R]` and NumLean's small
tensors), the terms the vector, matrix and multi-index notation is made of (`Matrix`, `Index`, `Axes`),
the program of a work item with its
work-group (`Prog`, `Kernel`, with `derive_steps`), primitives and kernel functions (`KFun`), intervals of integers (`Interval`), and Hoare triples about statements
for `vcgen` (`WP`). Namespace `NumLean.KernelLang`.
-/
