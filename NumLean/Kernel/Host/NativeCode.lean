module

public import NumLean.Kernel.Host.Internal.NativeCode

/-!
# Whether the code that runs is compiled

A kernel compiled by `@[kernel_extern]` is C inside the C that Lean generates for its module: it exists in a
compiled program and **not under the interpreter of Lean** (`#eval`, `#guard`, the elaborator), where a call of
it fails with "could not find native implementation of external declaration". So a structure that is to be an
instance of the library must not call a compiled kernel there.

* `Host.nativeCode : Bool`: `true` in a compiled program, `false` under the interpreter. Read once, when the
  module is initialised; a use of it is the load of a byte.

Two things use it. The constant `X.cpu` that `@[kernel_extern (wide := …)]` declares (whether the CPU has the
target of the second build; a question to the C compiler's run time, so C too) is `Host.nativeCode && …`, so
that the constants that hold compiled kernels (`X.compiled64`, `Host.tiles64`, …) can be evaluated under the
interpreter. And the dispatches that are the code of the instances of the library choose NumLean's generic loops
when it is `false`.

Logically `Host.nativeCode` is an opaque `Bool`: nothing can be proved about its value, so a definition that
branches on it has to be correct for both. The dispatches that use it (`Host.Choice.whenNative` in
`Host/Auto.lean`, `Host.Cx.Cutoffs.whenNative` in `Host/ComplexAuto.lean`) are lawful for every decision. Its
run-time body is in `Host/Internal/NativeCode.lean` (one `@[implemented_by]`). There are no theorems.

Consequence for a user: **under `#eval` the tensor algebra of the float and complex scalars always runs NumLean's
generic loops**, and a compiled program runs the compiled kernels above the thresholds. On the real float scalars
the two differ in the last bits of a result (both satisfy the rounding laws); on the complex scalars they are
equal.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **Whether the compiled code of the host kernels is what runs**: `true` in a compiled program, `false` under
the interpreter of Lean, where a compiled kernel cannot be called. An opaque `Bool` for the logic. -/
@[noinline] def nativeCode : Bool := Internal.nativeCodeFn ()

end NumLean.KernelLang.Host
