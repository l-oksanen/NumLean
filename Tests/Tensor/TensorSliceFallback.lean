/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Notation
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float64.Storage
public import NumLean.Kernel.Host.Model

@[expose] public section

open NumLean

namespace Tests.TensorSliceFallback

/-! The slice notation `x[a:b, i]&` reads the shape of the index type of `x` with `indexShape?`,
which understands `Unit`, `Fin n` and `×` only. For any other index type the notation takes a
fallback that only reports an error: whatever the fallback does, no such slice elaborates today.
The error texts are pinned here; making these slices work is a feature, not a refactoring. -/

variable (w : Tensor Float (FinHTuple h(3, 4))) (z : Tensor Float Unit)

/--
error: failed to synthesize
  TensorIndexType (FinHTuple (h(3, 4))) h(3, 4).numel

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#check w[1:2, 0]&

/--
error: failed to synthesize
  TensorIndexType Unit 1

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#check z[[]]&

end Tests.TensorSliceFallback
