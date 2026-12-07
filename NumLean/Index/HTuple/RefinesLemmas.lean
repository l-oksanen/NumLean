/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.Refines

/-!
# Lemmas of `Index/HTuple/Refines.lean`

The theorems about the definitions and instances of `Index/HTuple/Refines.lean` that they do not need
themselves.
-/

@[expose] public section

namespace NumLean

namespace HTuple

namespace Profile

theorem Lemmas.not_strictlyRefines_self (p : Profile) : p.StrictlyRefines p → False := by
  induction p with
  | unit =>
      intro h
      cases h
  | leaf =>
      intro h
      cases h
  | prod p₁ p₂ ih₁ ih₂ =>
      intro h
      cases h with
      | prodLeft h₁ _ => exact ih₁ h₁
      | prodRight _ h₂ => exact ih₂ h₂

end Profile

end HTuple

end NumLean
