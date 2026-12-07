/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Index.OrderLemmas
public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Index.Internal.RowMajor

@[expose] public section

namespace NumLean

namespace Tests

namespace OrderInstances

example : LinearOrder (LexOrder (Nat × Nat)) := inferInstance
example : LinearOrder (ColexOrder (Nat × Nat)) := inferInstance
example : Preorder (ElementwiseOrder (Nat × Nat)) := inferInstance

example : LinearOrder (LexOrder (HTuple Nat (.prod .leaf .leaf))) := inferInstance
example : LinearOrder (ColexOrder (HTuple Nat (.prod .leaf .leaf))) := inferInstance
example : LE (ElementwiseOrder (HTuple Nat (.prod .leaf .leaf))) := inferInstance
example : LT (ElementwiseOrder (HTuple Nat (.prod .leaf .leaf))) := inferInstance

/-!
NumLean installs no order on `α × β`: `<` and `≤` are Mathlib's.
-/

example : (inferInstance : LT (ℕ × ℕ)) = (Prod.instPreorder : Preorder (ℕ × ℕ)).toLT := rfl
example : (inferInstance : LE (ℕ × ℕ)) = Prod.instLE_mathlib := rfl
/-- info: Prod.instPreorder.toLT -/
#guard_msgs in #synth LT (ℕ × ℕ)
/-- info: Prod.instLE_mathlib -/
#guard_msgs in #synth LE (ℕ × ℕ)

end OrderInstances

end Tests

end NumLean
