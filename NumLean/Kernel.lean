module

public import NumLean.Kernel.Codegen
public import NumLean.Kernel.Complex
public import NumLean.Kernel.Host
public import NumLean.Kernel.IR
public import NumLean.Kernel.Lib
public import NumLean.Kernel.Machine
public import NumLean.Kernel.Notation
public import NumLean.Kernel.OfFn
public import NumLean.Kernel.OfFn.Compile
public import NumLean.Kernel.OfFn.Internal.Host
public import NumLean.Kernel.OfFn.Internal.Lookup
public import NumLean.Kernel.OfFn.Internal.Meta
public import NumLean.Kernel.OfFn.Internal.Rules
public import NumLean.Kernel.OfFnLemmas
public import NumLean.Kernel.Ops
public import NumLean.Kernel.Ring
public import NumLean.Kernel.Run
public import NumLean.Kernel.Scatter
public import NumLean.Kernel.Tuning
public import NumLean.Kernel.DeviceTune

/-!
# Kernel: expressions and programs that a backend runs as one kernel

The kernel language (namespace `NumLean.KernelLang`): a typed tree per kernel with a meaning in every model,
written with `kernel%`, its analyses, its code generator, and the operations of the tensor classes written in it.
It is above `Tensor/` and `Interface/` in the import order. The design and the open items are in
`ai/notes/kernel_port_plan.md`. (The tree of an element-wise map, `MapExpr`, which the classes of `Interface/`
take, is in `Interface/MapExpr/`; its kernel, `MapExpr.elemKernel`, is in `Kernel/Lib/Map.lean`.)

* `Kernel/IR/`: the tree of a kernel (`Ty`, `Expr`, `Stmt`, `Sig`, `ElemKernel`, `Prog`, `Kernel`) and its
  semantics, kernel functions and primitives (`KFun`), Hoare triples for `vcgen` (`WP`);
* `Kernel/Notation/`: `kernel%` and `kernel_fn`;
* `Kernel/Run/`: a kernel on tensors: the inputs of a launch, the reference `Kernel.evalTensor`, the proposition
  `Kernel.Independent`, the class `KernelOps` (the two launches of a backend) with `Kernel.run`, store kernels
  and updates in place, and NumLean's layouts as integers of a launch (`Run/Layout.lean`: offsets, strides,
  normalised axes, the row-major test `Layout.plain`);
* `Kernel/Lib/`: functions to call from kernels (`Prim`, `LinAlg`, `UInt`, `IVec`) and kernels with their proofs,
  by family (updates, gathers and scatters, the reductions of `Lib/Reduce/`, the matrix products of `Lib/Gemm/`,
  the kernel of an element-wise map): the table is in `Kernel/Lib.lean`;
* `Kernel/Scatter/`: writes through index maps: relations with their transpose and access patterns (for
  NumLeanAD);
* `Kernel/Ops/`: the operations of `TensorRingOps` on tensors read through layouts of any rank, each a launch
  (or a few) of a kernel of `Lib/`, with its equality with NumLean's operation over the reals; the ordered
  scatter-add of `TensorScatterAddOps` with its axis plan (`Ops/ScatterAdd/Plan.lean`);
* `Kernel/Ring/`: `tensorRingOpsOfKernels`, the `TensorRingOps` of a real scalar from `Ops/`, with
  `LawfulRoundingTensorRingOps` for a scalar where adding a zero is exact (the IEEE floats);
* `Kernel/Complex/`: complex scalars as `real[2]`: the complex kernels and operations, and two structures
  `TensorRingOps` (`Complex/TensorRingOps.lean`): `Cx.tensorRingOps` (exact order, every law of
  `LawfulTensorRingOps`) and `Cx.tensorRingOpsLanes` (the reductions and products in parallel, the rounding law);
* `Kernel/Machine/`: the semantics on machine integers, the bound of the integers of a kernel
  (`Kernel.bound`, `Kernel.width`) and the conditions under which the loads and stores of a launch are in bounds
  (`Kernel.boundsWhen`), found once per kernel, with their soundness;
* `Kernel/OfFn.lean`, `Kernel/OfFn/`: `Tensor.ofFnK`, a per-element kernel translated from the body of a lambda by
  the tactic `compile_ofFn` (`OfFn/Compile.lean`);
* `Kernel/Codegen/`: the code generator: the arguments of a launch (`Kernel.launchSig`), a small C tree, the
  lowering, the dialects (GNU C for the host, OpenCL C) and the printer (`Kernel.toHostC`, `Kernel.toOpenCL`);
* `Kernel/Host/`: `@[kernel_extern]`: a kernel compiled to C inside the C of its module, launches of the compiled
  code that are logically the reference semantics (the trusted statement is `Host.Compiled.trustedCall`), and the
  kernels of the library compiled at `Float32` and `Float64`.
-/
