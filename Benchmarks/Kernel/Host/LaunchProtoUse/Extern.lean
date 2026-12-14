/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels
public meta import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr

/-!
# The kernels of the prototype by `@[kernel_extern]`

The kernels of `LaunchProtoUse/Kernels.lean` compiled as today: what the launches of the prototype are compared with.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean NumLean.KernelLang

/-- The kernel of `bz`. -/
@[kernel_extern] def bzK : ElemKernel .real := bz.ofFnK_1

/-- The kernel of `valueLaunch 2`. -/
@[kernel_extern] def valueK2 : ElemKernel .real := pointValue 2 cellBound

end NumLean.Benchmarks.Host.LaunchProto
