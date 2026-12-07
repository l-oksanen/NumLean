/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-! Tests of `NumLean/Tensor/HasFlatReprLemmas.lean`: the flat vector of a tensor of scalars is read
without unfolding the instance (SciLean's `ofVector_toVector_fin2`, gap N32). -/

@[expose] public section

namespace NumLean.Tests.HasFlatReprLemmas

open NumLean

example (w : ℝ^[2]) :
    (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) w) : ℝ^[2 * 1]) = w := by
  simp

example (w : Float64^[3]) :
    (Tensor.ofVector (HasFlatRepr.toVector (Buffer Float64) w) : Float64^[3]) = w :=
  Tensor.Lemmas.ofVector_toVector_tensor w

example (w : Float64^[3]) (k : Nat) (hk : k < 3) :
    (HasFlatRepr.toVector (Buffer Float64) w)[k] = w[k] := by
  rw [HasFlatRepr.getElem_toVector_tensor, Tensor.Lemmas.getElem_toArray_fin]
  rfl

end NumLean.Tests.HasFlatReprLemmas
