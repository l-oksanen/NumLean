module

public import Init.System.IO

/-!
# Whether the code that runs is compiled: the run-time body

The run-time body of `Host.nativeCode` (`Host/NativeCode.lean`).

A cell `Host.Internal.nativeCodeRef` starts as `false` (an `initialize`, which runs wherever this module is
loaded) and is set to `true` by a `builtin_initialize`, which runs only in the initialisation of the compiled code
of this module: never when the interpreter of Lean loads the module (`#eval`, the elaborator). The cell is
written nowhere else, so from the end of the initialisation of this module on its value does not change.
`Host.Internal.nativeCodeFn` reads it.

This module imports nothing of the library, and every module that gives `@[kernel_extern]` imports it (through
`Host/Attr.lean`). Where its compiled code is initialised, the compiled code of the kernels is present when the
package is compiled as a whole: an executable (every module is compiled), or the whole library compiled into
shared libraries. A build that compiles this module and interprets the modules of the kernels (a library with
`precompileModules` that imports this module and not the kernels) is not served: there `Host.nativeCode` may be
`true` while a kernel cannot be called.
-/

public section

namespace NumLean.KernelLang.Host.Internal

/-- The cell behind `Host.nativeCode`: `false` from this initialisation on, `true` after the initialisation of
the compiled code of this module. -/
initialize nativeCodeRef : IO.Ref Bool ← IO.mkRef false

builtin_initialize nativeCodeRef.set true

/-- Run-time body of `Host.Internal.nativeCodeFn`, attached with `@[implemented_by]`: the contents of the cell
`Host.Internal.nativeCodeRef`. The logical definition is an opaque constant of type `Unit → Bool`, about which
nothing can be proved. Sound under the assumption that the cell has one value at every read: it is written by the
two initialisers of this module only, which run before any code that can call this function, so every read gives
the same `Bool`. -/
unsafe def nativeCodeImpl (_ : Unit) : Bool := unsafeBaseIO nativeCodeRef.get

/-- **Whether the compiled code of the host kernels is what runs**: `true` in a compiled program, `false` under
the interpreter of Lean. Logically an opaque `Bool` (see `Host.Internal.nativeCodeImpl`). -/
@[implemented_by nativeCodeImpl]
opaque nativeCodeFn : Unit → Bool

end NumLean.KernelLang.Host.Internal
