/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProtoUse.Extern
public import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels
public import Benchmarks.Kernel.Host.LaunchProtoUse.Registered

/-!
# A package that uses the prototype of the kernel launch

`docs/design/kernel-launch.md`. Three launches of code generic in the scalar (`Kernels`), their entries compiled with
a module (`Registered`), and the same kernels by `@[kernel_extern]` (`Extern`).
-/
