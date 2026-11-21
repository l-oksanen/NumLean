module

public import NumLean.Kernel.IR
public import NumLean.Kernel.Lib
public import NumLean.Kernel.MapExpr
public import NumLean.Kernel.Notation
public import NumLean.Kernel.Ops
public import NumLean.Kernel.Run
public import NumLean.Kernel.Scatter

/-!
# Kernel: expressions and programs that a backend runs as one kernel

* `Kernel/MapExpr/`: the expression of an element-wise map (`MapExpr`, `ComplexMapExpr`), found from a lambda by
  the tactic `compile_map`; `Tensor.map` and the classes of `Interface/TensorKernel.lean` take it. It is below
  `Tensor/` in the import order.
* `Kernel/IR/`, `Kernel/Notation/`, `Kernel/Run/`, `Kernel/Lib/`: the kernel language (namespace `NumLean.KernelLang`): a typed
  tree per kernel with a meaning in every model, written with `kernel%`. The plan of the port from NumLeanKernel
  is `ai/notes/kernel_port_plan.md`.
-/
