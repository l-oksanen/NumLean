module

public import NumLean.Kernel.Codegen.C
public import NumLean.Kernel.Codegen.Dialect
public import NumLean.Kernel.Codegen.Lower
public import NumLean.Kernel.Codegen.Print
public import NumLean.Kernel.Codegen.Share
public import NumLean.Kernel.Codegen.Sig

/-!
# Codegen: a kernel as C text

The code generator of the kernel language, for every backend. The arguments of the generated code of a launch,
as data (`Sig`: `Kernel.launchSig`); a small C tree that is pure data (`C`); the lowering of a kernel to it, once
sequential for the host and once as the code of one work item (`Lower`: `Kernel.lowerHost`, `Kernel.lowerSpmd`),
with common subexpressions shared (`Share`); the dialects of C that the printer writes (`Dialect`: OpenCL C, and
GNU C for the inline `extern` of a Lean function); and the printer with the entry points (`Print`:
`Kernel.toOpenCL`, `Kernel.toHostCFn`, `Kernel.toHostC`). There are no theorems: the generated text is compared
with the interpreter by `Tests/Kernel/Codegen/`.
-/
