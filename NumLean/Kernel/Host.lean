module

public import NumLean.Kernel.Host.Args
public import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.AutoLemmas
public import NumLean.Kernel.Host.AxpySelf
public import NumLean.Kernel.Host.AxpySelfLemmas
public import NumLean.Kernel.Host.Code
public import NumLean.Kernel.Host.Codes
public import NumLean.Kernel.Host.Compiled
public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Complex.Auto
public import NumLean.Kernel.Host.Complex.AutoLemmas
public import NumLean.Kernel.Host.Complex.Ops
public import NumLean.Kernel.Host.Complex.OpsLemmas
public import NumLean.Kernel.Host.Complex.Ring
public import NumLean.Kernel.Host.Complex.RingLemmas
public import NumLean.Kernel.Host.Complex.ScatterAdd
public import NumLean.Kernel.Host.Complex.ScatterAddLemmas
public import NumLean.Kernel.Host.ComplexMap
public import NumLean.Kernel.Host.ComplexMapLemmas
public import NumLean.Kernel.Host.Copy
public import NumLean.Kernel.Host.CopyAuto
public import NumLean.Kernel.Host.CopyAutoLemmas
public import NumLean.Kernel.Host.CopyLemmas
public import NumLean.Kernel.Host.Direct
public import NumLean.Kernel.Host.DirectLemmas
public import NumLean.Kernel.Host.Dispatch
public import NumLean.Kernel.Host.DispatchLemmas
public import NumLean.Kernel.Host.Family
public import NumLean.Kernel.Host.FamilyLemmas
public import NumLean.Kernel.Host.Fresh
public import NumLean.Kernel.Host.FreshLemmas
public import NumLean.Kernel.Host.Front
public import NumLean.Kernel.Host.FrontLemmas
public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Host.GemmFastLemmas
public import NumLean.Kernel.Host.GemvMat
public import NumLean.Kernel.Host.GemvMatLemmas
public import NumLean.Kernel.Host.GerRows
public import NumLean.Kernel.Host.GerRowsLemmas
public import NumLean.Kernel.Host.Internal.ComplexScatterAdd
public import NumLean.Kernel.Host.Internal.Dispatch
public import NumLean.Kernel.Host.Internal.GemmFast
public import NumLean.Kernel.Host.Internal.Test
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Host.Lib.Complex
public import NumLean.Kernel.Host.Lib.ComplexStrip
public import NumLean.Kernel.Host.Lib.Direct
public import NumLean.Kernel.Host.Lib.Gemm
public import NumLean.Kernel.Host.Lib.GemmTile
public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Host.Lib.GerRows
public import NumLean.Kernel.Host.Lib.RealAction
public import NumLean.Kernel.Host.Lib.ReduceChunk
public import NumLean.Kernel.Host.Lib.ScatterRed
public import NumLean.Kernel.Host.Lib.Update
public import NumLean.Kernel.Host.Map
public import NumLean.Kernel.Host.Par
public import NumLean.Kernel.Host.MapCode
public import NumLean.Kernel.Host.MapLemmas
public import NumLean.Kernel.Host.MapMax
public import NumLean.Kernel.Host.MapMaxLemmas
public import NumLean.Kernel.Host.Model
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.RealAction
public import NumLean.Kernel.Host.RealActionLemmas
public import NumLean.Kernel.Host.ReduceFast
public import NumLean.Kernel.Host.ReduceFastLemmas
public import NumLean.Kernel.Host.Registry
public import NumLean.Kernel.Host.RegistryLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Host.RingLemmas
public import NumLean.Kernel.Host.ScatterAdd
public import NumLean.Kernel.Host.ScatterAddLemmas
public import NumLean.Kernel.Host.Test
public import NumLean.Kernel.Host.TestLemmas
public import NumLean.Kernel.Host.TestText
public import NumLean.Kernel.Host.Text
public import NumLean.Kernel.Host.Tuning
public import NumLean.Kernel.Host.Tuning.Built

/-!
# Host: kernels compiled to C on the host, and the instances of the float scalars

**The backend.** `@[kernel_extern]` (`Attr`) compiles a kernel constant, or the members of a family of kernels,
into the C that Lean generates for the module: the text of the inline `extern` (`Text`, around `Kernel.toHostC` of
`Kernel/Codegen/`), the arguments read from a launch (`Args`), the test that decides whether the C may run, with
which integers and without bounds tests (`Test`, `TestText`), and the launches of a compiled kernel, each logically
the reference semantics (`Compiled`: `Host.Compiled`, with the trusted statement `Host.Compiled.store`; `Family`:
`Host.Code`, `Host.Family`; `Fresh`: the launch into a fresh output that the launch stores entirely, on memory
that is not initialised; `Front`: store kernels, store kernels with a prelude, per-element kernels).

**The kernels and their code.** `Lib/`: the `@[kernel_extern]` tags of the kernels of the library; `Codes`: the
structures of compiled code that the operations take; `Lib`: their values at `Float32` and `Float64`.

**The compiled operations**, each equal to its operation of `Kernel/Ops/` (`…Lemmas`): `Ops` (updates, scatters,
gathers, through layouts), `ReduceFast` (the reductions in the order of the host), `GemvMat` (the matrix-vector
product), `GerRows` (the rank-one update), `AxpySelf`, `GemmFast` (the matrix product by tiles), `Direct` (the
launches on the operands of one axis, a class with its instances in `Lib/Direct`), `Copy` (`copySlice`),
`ScatterAdd` (the ordered scatter-add), `RealAction` (the real action on `Complex64`), `Map` (element-wise maps
through layouts, with NumLean's loop below a floor; the compiled code of `Tensor.map` at a call site, `MapCode`,
found in the registry `Registry`), `Complex/Ops`. The layout helpers they read (`Layout.leafStride`,
`rowStride`, `colStride`, the walk `Layout.plain`, `Layout.isRowMajor`) are in `Kernel/Run/Layout.lean`.

**The structures of the classes.** `Ring` (`Host.tensorRingOps`, real), `Complex/Ring` (complex), `CopyAuto`
(`TensorType`), `ScatterAdd`, `Complex/ScatterAdd`; **the dispatch** between NumLean's loops and the compiled
kernels: `Tuning` (the tuning table; `Tuning/Built`: the table of the build, `Host.Tuning.current`), `Dispatch` (`Host.Choice`,
`tensorRingOpsDispatch`), `Auto` (the real dispatch, which **is** the instance of `Float32` and `Float64`),
`Complex/Auto`; **the code of the other float instances**: `Code` (every `@[csimp]` swap); `Model` (the scalar
models of the float scalars).
-/
