module

public import NumLean.Kernel.Host.ComplexRing
public import NumLean.Kernel.Host.Dispatch

/-!
# `TensorRingOps` of a complex scalar on the host, by size: the loops for small operands, the compiled kernels for large ones

A launch of a compiled kernel has a fixed cost (the test of the launch, the numbers of the layouts, the call),
and NumLean's loops have none; a compiled kernel is faster per entry for the methods where the C compiler has
something to vectorise. So the structure for a program chooses per call, by the dispatch of the host
(`Host/Dispatch.lean`) **by the size of the call only** (`Host.Choice.ofSizeTable`): a call whose size is below the
floor of its method in the tuning table of the scalar runs the loops, a call from that size on runs the compiled
kernel. The size of a call is the number of entries of its shape: `shape.numel` for the methods over one shape,
`rows.numel * cols.numel` for `tensorGemv`, `tensorGemvNew` and `tensorGer`, `bs.numel * is.numel * js.numel *
ks.numel` for `tensorGemm` and `tensorGemmNew`. A matrix product also needs `gemmCols` columns for the compiled
kernel, and a matrix-vector product `gemvRows` rows.

* `Host.Cx.tensorRingOpsAuto32 : TensorRingOps (Buffer Complex32) Complex32` and
  `Host.Cx.tensorRingOpsAuto64 : TensorRingOps (Buffer Complex64) Complex64`: NumLean's generic loops below the
  floors of the tables `c32` and `c64` of the tuning of this run (`Host.Tuning.current`: by default the cutoffs
  measured on the host, `Host.Tuning.complexCutoffs32`, or those of a tuning file; `numleanTune host` measures
  them), `Host.Cx.tensorRingOps32` and `Host.Cx.tensorRingOps64` from them on, in a compiled program and under
  the interpreter of Lean (`#eval`) alike: the interpreter calls the compiled code of the library
  (`precompileLibrary` in `lakefile.lean`).

**The choice changes no bit**: both branches compute the `Vector` specification of the method (the compiled
kernels are lawful, `Host.Cx.Lemmas.lawfulTensorRingOps`), so the two structures are NumLean's generic instance
(`Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic`, `tensorRingOpsAuto64_eq_generic`, in
`Host/ComplexAutoLemmas.lean`), whatever the cutoffs.

They are definitions, not instances: the instances of the two scalars are `instTensorRingOpsBufferComplex32`
and `instTensorRingOpsBufferComplex64` (`Interface/Host/ComplexTensorAlgebra.lean`, the generic instance under
two names), and **these structures are the code that runs for them** in every module that imports
`Kernel/Host/Code.lean` (the `@[csimp]` theorems there). There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Cx

open NumLean.Tensor

/-- **The tensor algebra interface of `Complex32` on `Buffer Complex32`, by size**: NumLean's generic loops below
the floors of the table `c32` of the tuning of this run, the compiled kernels `Host.Cx.tensorRingOps32` from
them on. The same bits as either (`Host.Cx.Lemmas.tensorRingOpsAuto32_eq_generic`). Not an instance: the code
that runs for the instance `instTensorRingOpsBufferComplex32` (`Kernel/Host/Code.lean`). -/
@[instance_reducible, inline] def tensorRingOpsAuto32 : TensorRingOps (Buffer Complex32) Complex32 :=
  tensorRingOpsDispatch (Choice.ofSizeTable Tuning.current.c32) instTensorRingOpsOfArrayType tensorRingOps32

/-- **The tensor algebra interface of `Complex64` on `Buffer Complex64`, by size**: NumLean's generic loops below
the floors of the table `c64` of the tuning of this run, the compiled kernels `Host.Cx.tensorRingOps64` from
them on. The same bits as either (`Host.Cx.Lemmas.tensorRingOpsAuto64_eq_generic`). Not an instance: the code
that runs for the instance `instTensorRingOpsBufferComplex64` (`Kernel/Host/Code.lean`). -/
@[instance_reducible, inline] def tensorRingOpsAuto64 : TensorRingOps (Buffer Complex64) Complex64 :=
  tensorRingOpsDispatch (Choice.ofSizeTable Tuning.current.c64) instTensorRingOpsOfArrayType tensorRingOps64

end NumLean.KernelLang.Host.Cx
