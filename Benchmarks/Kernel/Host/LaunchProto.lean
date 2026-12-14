/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProto.Launch
public import Benchmarks.Kernel.Host.LaunchProto.Precompile
public import Benchmarks.Kernel.Host.LaunchProto.Text

/-!
# The prototype of the kernel launch

`docs/design/kernel-launch.md`. The entry of a kernel (`Text`), the launch through it (`Launch`), the attribute that
compiles it with a module (`Precompile`).
-/
