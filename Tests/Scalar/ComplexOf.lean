/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
`ComplexOf` fixes the complex scalar from the real one: a function generic in `R` only is used
without naming `C`.
-/

namespace NumLean.Tests.ComplexOf

open NumLean

def ofRe {R C : Type} [ROps R] [ComplexOf R C] [RCOps R C] (x : R) : C := RCOps.make x 0

#guard (ofRe (2 : Float)).re == 2
#guard (ofRe (2 : Float32)).re == 2

noncomputable example : ℂ := ofRe (2 : ℝ)
example : Complex64 := ofRe (2 : Float)
example : Complex32 := ofRe (2 : Float32)

example : (default : Complex64) = 0 := rfl
example : (default : Complex32) = 0 := rfl

end NumLean.Tests.ComplexOf
