/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.AdjointSpace.Basic
public import NumLean.Mathlib.AdjointSpace.Adjoint
public import NumLean.Mathlib.AdjointSpace.Calculus

/-!
# Adjoint spaces

`AdjointSpace 𝕜 E`, a generalization of `InnerProductSpace 𝕜 E` that does not require `‖x‖^2 = ⟪x,x⟫`
(`AdjointSpace/Basic.lean`), the adjoint of a linear map (`Adjoint.lean`), the calculus results stated for
adjoint spaces (`Calculus.lean`).
-/

@[expose] public section
