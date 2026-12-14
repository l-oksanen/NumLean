/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.C
public import NumLean.Kernel.Codegen.Dialect
public import NumLean.Kernel.Codegen.LibCall
public import NumLean.Kernel.Codegen.Lower
public import NumLean.Kernel.Codegen.Range
public import NumLean.Kernel.Codegen.Print
public import NumLean.Kernel.Codegen.Share
public import NumLean.Kernel.Codegen.Sig

/-!
# Codegen: a kernel as C text

The code generator of the kernel language, for every backend. It only builds strings; a backend compiles and
calls them.

## The pipeline

1. A `Kernel` (`IR/Prog.lean`). An `ElemKernel` or a `StoreKernel` is printed as its `toKernel`.
2. `Sig`: `Kernel.launchSig k` is the argument list of the generated code as data (`LaunchSig`): the buffers,
   their sizes, the extents, the parameters and the flag `all_in`, with their names and C types.
3. `Lower`: the kernel as a C tree. `Kernel.lowerHost` is the sequential schedule of the host (loops over the
   groups and over the work items of a group), `Kernel.lowerHostRange` (`Range`) the same for a range of groups, and
   `Kernel.lowerDevice` the code of one work item for a device (from `Kernel.lowerSpmd`; one or two kernels).
   Expressions and statements are lowered once for all of them (`Codegen.expr`, `Codegen.stmt`). `Share`: within
   one statement, `C.share` gives a subexpression that occurs more than once a temporary.
4. `C`: the result, a `C.Fn`: a small tree of C types, expressions and statements that is pure data.
5. `Print` with a dialect of `Dialect`: `C.Fn.print` writes the tree as text in `Dialect.hostC` (GNU C, for the
   inline `extern` of a Lean function) or `Dialect.openCL` (OpenCL C), at a precision (`Prec`) and an integer
   width (`IntW`).

## The entry points (`Codegen/Print.lean`)

| entry | text | lowering | who calls it |
|---|---|---|---|
| `Kernel.toHostC` | the body of the host function, a block `{ … }` | `Kernel.lowerHost` | `Host.externText` (`Host/Extern/Text.lean`), the text of `@[kernel_extern]` |
| `Kernel.toHostCRange` | the same for the groups of a range | `Kernel.lowerHostRange` | `Host.bodyText` (`Host/Extern/Text.lean`), the body of a parallel launch |
| `Kernel.toHostCFn` | the host function with its head, `static void kmain(…)` | `Kernel.lowerHost` | the tests |
| `Kernel.toOpenCL` | the whole OpenCL C source | `Kernel.lowerDevice` | a device backend, outside this repository, and the tests |

`Kernel.codegenIssues` (`Codegen/Lower.lean`) lists what a kernel uses that the generated code does not compute
as the semantics does; it is empty for a kernel that can be compiled.

There are no theorems: that the text computes the semantics is tested, not proved (`Tests/Kernel/Codegen/`
compiles the host text and compares it with the interpreter bit for bit). What the generated code computes, and
what is trusted, is in the module docstring of `Codegen/Lower.lean` and in `docs/TRUSTED.md`.
-/
