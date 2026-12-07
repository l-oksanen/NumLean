/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! `ToString` and `Repr` of `Complex32` and `Complex64`: `(re, im)` and `⟨re, im⟩`. -/

@[expose] public section

namespace NumLean.Tests.ComplexRepr

open NumLean

#guard toString (⟨1.5, -2.0⟩ : Complex32) == "(1.500000, -2.000000)"
#guard toString (⟨1.5, -2.0⟩ : Complex64) == "(1.500000, -2.000000)"

/-- info: ⟨1.500000, -2.000000⟩ -/
#guard_msgs in #eval (⟨1.5, -2.0⟩ : Complex32)

/-- info: ⟨1.500000, -2.000000⟩ -/
#guard_msgs in #eval (⟨1.5, -2.0⟩ : Complex64)

end NumLean.Tests.ComplexRepr
