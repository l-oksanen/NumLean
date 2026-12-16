/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Buffers
public import NumLean.Scalar.Float32.Storage

/-!
The helpers of the tests of `Kernel/Machine/`: a buffer view of reals of a given size (`rbuf`), and a tensor of
zeros at `Float32` (`zeros`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineUtil

open NumLean NumLean.Tensor NumLean.KernelLang

/-- A buffer of `n` reals (all zero): what the analyses read of a buffer is its size. -/
def rbuf (n : Nat) : BufView Float32 .real := { size := n, get := fun _ => 0 }

/-- A tensor of `n` zeros. -/
def zeros (n : Nat) : Float32^[n] := Tensor.ofFn fun _ => 0

end NumLean.Tests.KernelLang.MachineUtil
